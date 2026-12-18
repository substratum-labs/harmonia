# Optional Lean adapters

Run `bash adapters/check.sh /path/to/built-checkout` from the repository root.
Use `--mathlib-only` as the second argument to skip the CSLib phase and its pin check.
Alternatively append a trusted Lean consumer file to check it against both modules.
The checkout must be a trusted, already built Lake workspace with its manifest,
cached configuration and standard package directories intact. Install
`leanprover/lean4:v4.36.0-rc2` in Elan beforehand. The script checks the
selected Git revisions and requires their compiled modules.
It assumes the artifacts correspond to the sources at those revisions.

The script reads the dependency search path with `lake env printenv LEAN_PATH`.
It builds the required Core files and adapters with `lean -o` in a fresh
temporary directory, then runs theorem tests with `lake --allow-empty env lean`.
No package update or project configuration change is needed. The temporary
directory is removed on exit.

* `import HarmoniaMathlib` provides `Harmonia.Mathlib.reachable_iff_closure`
  and `map_closure`. This phase excludes both CSLib and its frontier package.
* `import HarmoniaCslib` provides `Harmonia.Cslib.asLTS`, ordered execution
  correspondence and invariant transfer. A label fixes both request and
  response, so uniqueness for each label still allows multiple responses.
  This phase adds only CSLib to the preceding dependency path.

The adapters have independent imports. Neither is part of the main package.
