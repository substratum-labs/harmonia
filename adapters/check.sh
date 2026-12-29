#!/usr/bin/env bash
# Usage: bash adapters/check.sh BUILT_CHECKOUT [--mathlib-only | CONSUMER.lean]
# Use a trusted, fully materialized Lake workspace with the pins below.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
ref=$(cd "${1:?expected a built Lake checkout}" && pwd -P)
packages=$ref/.lake/packages
toolchain=leanprover/lean4:v4.36.0-rc2
fail() { echo "$*" >&2; exit 1; }
[[ $(cat "$ref/lean-toolchain") == "$toolchain" ]] || fail "Unexpected toolchain"
elan toolchain list | grep -Fqx "$toolchain" || fail "Install $toolchain first"
export ELAN_TOOLCHAIN=$toolchain
unset LEAN_PATH LEAN_SRC_PATH
check_pin() {
  [[ $(git -C "$packages/$1" rev-parse HEAD) == "$2" ]] || fail "Unexpected $1 revision"
  [[ -f "$packages/$1/.lake/build/lib/lean/$3.olean" ]] || fail "Build $1 first"
}
check_pin mathlib 69552756cd8a2d2d48763cf7279fd814d6a1224d Mathlib/Logic/Relation
paths=$(cd "$ref" && lake env printenv LEAN_PATH)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mkdir -p "$work"/Harmonia/CS/{Dynamics,Execution,Information}
sources=(Harmonia/CS/{Dynamics/TransitionSystem,Execution/Finite,Dynamics/Invariant,Information/Basic} Harmonia/CS/Respects Harmonia/CS/Probability)
for src in "${sources[@]}"; do cp "$here/../$src.lean" "$work/$src.lean"; done
cp "$here"/mathlib/*.lean "$work/"
if [[ -n ${2:-} && $2 != --mathlib-only ]]; then cp -- "$2" "$work/Consumer.lean"; fi
cd "$work"
# Include only known dependency build directories, never the workspace library.
export LEAN_PATH=$PWD
add_package() {
  local dir="$packages/$1/.lake/build/lib/lean"
  [[ ":$paths:" == *":$dir:"* ]] || fail "Missing Lake path for $1"
  LEAN_PATH="$LEAN_PATH:$dir"
}
for pkg in Cli batteries Qq aesop proofwidgets importGraph LeanSearchClient plausible mathlib; do
  add_package "$pkg"
done
lean --version
echo "Mathlib only: $LEAN_PATH"
for src in "${sources[@]}" HarmoniaMathlib HarmoniaProbability; do
  lean -o "$src.olean" "$src.lean"
done
lake --allow-empty env lean MathlibTests.lean
lake --allow-empty env lean ProbabilityTests.lean
if [[ ${2:-} == --mathlib-only ]]; then exit 0; fi
check_pin cslib ee99dd30bd1a9f466c25a51b39a5cb0bfe4d2342 Cslib/Foundations/Semantics/LTS/Basic
add_package cslib
echo "Adding CSLib only"
for module in Data/List/IsChainFromTo Semantics/LTS/Execution Data/Nat/Segment \
    Data/OmegaSequence/{Defs,Init,Flatten} Semantics/LTS/OmegaExecution; do
  src=Cslib/Foundations/$module
  [[ -f "$packages/cslib/.lake/build/lib/lean/$src.olean" ]] && continue
  # Lean uses the first Cslib root for every submodule, including prebuilt imports.
  [[ -d Cslib ]] || cp -R "$packages/cslib/.lake/build/lib/lean/Cslib" .
  mkdir -p "$(dirname "$src")"
  cp "$packages/cslib/$src.lean" "$src.lean"
  lean -o "$src.olean" "$src.lean"
done
cp "$here"/cslib/*.lean .
lean -o HarmoniaCslib.olean HarmoniaCslib.lean
lake --allow-empty env lean CslibTests.lean
if [[ -f Consumer.lean ]]; then echo "Checking Consumer.lean"; lake --allow-empty env lean Consumer.lean; fi
