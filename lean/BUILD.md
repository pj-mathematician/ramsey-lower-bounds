# Rebuilding the Lean theorems

**v1.1.0 additions.** The new root imports `RoundSixtyFourFile15`, `RoundSixtyTwoBound`, `RoundSixtyFile` and `Opus.Label.G816` under `SqPack.T13`. Their transitive local imports and all thirteen additional data inputs are bundled; only relative `include_str` paths have been relocated. The replacement axiom lists are under `../checks/<s>-<t>/v1.1/`. The row-four bounds at 17 and 18 and the uniform theorem use `native_decide`; the numerical bounds at (4,15) and (8,16) use standard axioms only. The following module counts, axiom totals and standalone full-build receipt describe **v1.0.1**, not a fresh standalone v1.1 build.

This folder is a Lake project with the Lean 4 sources of the 50 cell theorems and of the general families described in `../NOTE.md`. The modules under `SqPack/T13/` are copied from the project's Lean library (`SqPack`), together with every module of that library they import (650 files in v1.0.1; this release has 717 Lean files under `SqPack/`, excluding the root `SqPack.lean`). Nothing outside Mathlib and the Lean core is needed.

## Pinned versions

- Lean toolchain: `leanprover/lean4:v4.36.0` (`lean-toolchain`)
- Mathlib: tag `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lake-manifest.json`, which also pins plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq, batteries and Cli)

## Build

```
cd lean
lake exe cache get      # download the compiled Mathlib (recommended)
lake build              # builds SqPack.lean, which imports every theorem module
```

The build prints the axiom report of each cell theorem (`#print axioms` is in the source). Expect warnings from Mathlib's style linters, among them one for every use of `native_decide`; they are not errors. The build is long: the finite checks of the large cells take minutes each.

To build one cell only, name its module, for example `lake build SqPack.T13.Opus.R4Kernel` (R(4,11); its old R(4,15) statement is not the replacement). The theorem of each cell and its module are listed in `../results.tsv`; `../checks/<s>-<t>/statement.lean` is also available for 46 historical cells, including the four whose witnesses were replaced. The four without that historical file are (10,19) through (10,22). For the four replacements use `../checks/<s>-<t>/v1.1/statement.lean`.

## Where things are

| Module | Contents |
|---|---|
| `SqPack/T13/RamseyBounds.lean` | `classicalRamseyNumber`, `ForcesClique`, `lower_of_witness` |
| `SqPack/T13/Opus/R4.lean`, `R4Kernel.lean` | the 21-label chain, R(4,t) ≥ 21t − 125 (`ramsey_4_linear`) and the cells R(4,11), R(4,13), R(4,14), R(4,15) |
| `SqPack/T13/Opus/W16/Main.lean`, `W19/Main.lean`, `R4Fam.lean`, `R4Walk.lean` | R(4,t) ≥ 21t − 122 (t ≥ 16) and ≥ 21t − 119 (t ≥ 19), cells R(4,16)..R(4,22) |
| `SqPack/T13/RoundSixtyFourFile15.lean`, `RoundSixtyTwoBound.lean`, `RoundSixtyFile.lean` | Imports for the current (4,15), (4,17), (4,18) statements, respectively; the modules above also contain historical bounds. |
| `SqPack/T13/RoundFourteenLedger.lean` | cells R(4,23), R(4,24) |
| `SqPack/T13/Opus/BlockLift.lean`, `BlockKernel.lean`, `ColourLift.lean`, `Pat7.lean`, `Pat8.lean` | the 21-label lift of an ordered base |
| `SqPack/T13/Opus/Chain10.lean`, `Front10.lean` | R(10,t) ≥ 273t − 2687 and R(10,t) ≥ 273t − 2666 (`ramsey_front`) |
| `SqPack/T13/PartialChain.lean`, `Opus/X1016` .. `Opus/X1022` | bases with exceptional points; cells R(10,16), R(10,19)..R(10,22) |
| `SqPack/T13/Voltage.lean`, `VoltageClique.lean`, `Opus/SixKernel.lean`, `Opus/Double.lean` | the six-fold ordered lift and its double |
| `SqPack/T13/Opus/K614.lean` | the circulant cell R(6,14) |

## Changes against the project's library

The copied files are byte-identical to the library, except:

1. `include_str` paths point to `data/` in this folder rather than a path outside the repository (5 graph6 base files used by the R(10,16) and R(10,19)..R(10,22) modules).
2. The modules `Opus/X1016` .. `Opus/X1022` come from the release folders of those cells (`pending-source/`), placed at the module path they import themselves under.
3. Two `#eval` commands that replay SAT certificates of an unrelated result (`SqPack/T13/RoundFourLRAT.lean`, `SqPack/T13/HalfFibreCertificate.lean`) are commented out, because they read about 170 MB of certificate files that are not part of this repository. `#eval` creates no declaration, so no theorem changes. `PartialChain.lean` imports `HalfFibreCertificate.lean` only for the definition `bitEdge`.
4. One documentation comment in `RoundSixtyFourFile15.lean` was reworded in v1.1.1. No declaration changed.
5. `SqPack.lean` (the library root) and `lakefile.toml` are new.

## Coverage of the original per-cell logs (v1.0.1, 2026-12-27)

- 35 cell theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- 10 cell theorems also use `native_decide` (rows 9, R(10,14), R(10,15), R(7,23)): their finite checks are trusted to the Lean compiler.
- 5 cell theorems (R(10,16), R(10,19)..R(10,22)) passed a private build only (`../checks/<cell>/pending-source/private-Bound.log`); no second per-cell build log is bundled for those five.

## Historical December 27 build (before the v1.1 replacements)

The version of this folder committed for the earlier release was built with `lake build` on 2026-12-27 (Lean v4.36.0, Mathlib v4.36.0 with its compiled cache, Linux x86_64, a shared 192-CPU machine): `Build completed successfully (7720 jobs)`, exit code 0, about two hours of wall time in total. The axiom report of every theorem that has a `#print axioms` line is in [`BUILD_AXIOMS.txt`](BUILD_AXIOMS.txt). For the 50 cell theorems it shows: 35 depend only on `propext`, `Classical.choice`, `Quot.sound`; 15 also on `native_decide` axioms (rows 9, R(7,23), R(10,14), R(10,15), and the five cells R(10,16), R(10,19)..R(10,22)); none on `sorryAx`. `Front10.ramsey_front` and `Chain10.ramsey_linear` use `native_decide`; `R4Kernel.ramsey_4_linear`, `W16.ramsey_4_ge` and `W19.ramsey_4_ge` use only the three standard axioms. This is a full-project build of v1.0.1, not another per-cell run or a standalone build of v1.1.1.
