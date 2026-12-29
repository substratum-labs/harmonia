# Optional Lean adapters

Run `bash adapters/check.sh /path/to/built-checkout` from the repository root.
Use `--mathlib-only` as the second argument to skip the CSLib phase and its pin check.
Alternatively append a trusted Lean consumer file to check it against both modules.
The checkout must be a trusted, already built Lake workspace with its manifest,
cached configuration and standard package directories intact. Install
`leanprover/lean4:v4.36.0-rc2` in Elan beforehand. The script checks the
selected Git revisions and requires compiled Mathlib dependencies and, for
the full check, CSLib through `LTS.Basic`.
It assumes the artifacts correspond to the sources at those revisions.

The script reads the dependency search path with `lake env printenv LEAN_PATH`.
It builds the required Harmonia files and adapters with `lean -o` in a fresh
temporary directory, then runs theorem tests with `lake --allow-empty env lean`.
If modules needed for `LTS.OmegaExecution` are missing, it copies the compiled
`Cslib` directory there and builds only the missing modules in dependency order.
No package update or project configuration change is needed. The temporary
directory is removed on exit.

* `import HarmoniaMathlib` provides `Harmonia.Mathlib.reachable_iff_closure`
  and `map_closure`. Theorems `sameView_iff_ker` and `respects_iff_factorsThrough`
  identify equal views and decisions constant on their fibers. With
  `[Nonempty D]`, `respects_iff_exists_rule` gives a total rule on views,
  including those never observed. This phase excludes CSLib and its frontier package.
* `import HarmoniaCslib` provides `Harmonia.Cslib.asLTS`, ordered execution
  correspondence and invariant transfer. A label fixes both request and
  response, so uniqueness for each label still allows multiple responses.
  `omegaExecution_iff_steps` checks every step of an infinite execution.
  For `i ≤ j`, `execution_of_omegaExecution` preserves the labels in `[i, j)`
  in order. Reachability from time zero separately requires `T.init (s 0)`.
  This phase adds only CSLib to the preceding dependency path.

The adapters have independent imports. Neither is part of the main package.
The tests print axiom dependencies. The kernel and fiber equivalences are
axiom-free. The total-rule theorem inherits `Classical.choice` from Mathlib's
`Function.factorsThrough_iff`, and CSLib's `OmegaExecution` itself depends on it.

## Probability on bit tapes

The Mathlib phase also builds `HarmoniaProbability`. Given a probability
measure on infinite bit tapes, `Law.ofMeasure` uses its null events.
`almostSureProgress_iff_ae` keeps the scheduler outside the almost-everywhere
quantifier. The countable intersection theorem needs a countable index type.
This adapter does not assume independent draws or prove a termination bound.
