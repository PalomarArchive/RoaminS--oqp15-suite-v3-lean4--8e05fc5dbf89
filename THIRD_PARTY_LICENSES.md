# Third-Party Licenses & Provenance Attributions

This formalization (`OQP15V3`, Open Quantum Problem 15 Suite v3) is released under the **Apache License, Version 2.0**, and incorporates verbatim definitions and adapted helper modules from the following open-source repositories, whose original copyright notices and license terms are preserved in the corresponding source files:

1. **Google DeepMind — `formal-conjectures` (Apache-2.0)**
   - Source: `https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OpenQuantumProblems/15.lean`
   - Used for: Verbatim definitions `IsDensityMatrix`, `partialTranspose`, `IsPPT`, `IsSeparable`, `IsAbsolutelySeparable`, and `IsAbsolutelyPPT` in `Challenge.lean` and `OQP15V3/VerbatimDefs.lean`.

2. **Mathlib Community — `mathlib4` (Apache-2.0)**
   - Pinned revision: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (Lean `v4.36.0`, declared in `lake-manifest.json`).

3. **Wentao Li — `fc-palomar-proofs` / `PALOMAR-2026-12-08-000017` (Apache-2.0)**
   - Source: `https://github.com/VictorLiwentao/fc-palomar-proofs/tree/abdf6f9fd14f158fdee42d91129a158da6b0f23a/FCPalomar/OQP15GurvitsBarnum`
   - Used for: Ported to Lean 4.36.0 `module` syntax under `OQP15V3/GB/` (`GB/LICENSE` retained verbatim), supplying the closed Gurvits–Barnum purity ball and the Frobenius block-positivity bound (`GB/Purity.lean` retains the separate Apache-2.0 notice of the Formal Conjectures Authors and Wentao Li). Five upstream `OQP15V3/GB/` files (`Basic.lean`, `BlockBound.lean`, `Choi.lean`, `Closed.lean`, `Witness.lean`) retain their upstream `set_option linter.unusedSectionVars false`.

4. **Antony Lewis — `cmbant/ppt-gme-three-qubit` (MIT License)**
   - Source: `https://github.com/cmbant/ppt-gme-three-qubit` (`lean/`, commit `256839d8edb9d5acd10131a3b71460b9986c3f87`)
   - Copyright (c) 2026 Antony Lewis
   - Used for: Upstream MIT-licensed Lean 4 Gurvits–Barnum and block-positivity modules carried via `fc-palomar-proofs` into `OQP15V3/GB/`. Full MIT license headers are preserved in the twelve MIT-derived files.

5. **Romain Kocupyr — `RoaminS/oqp15-separability-spectrum-lean4` (Suite v1, Apache-2.0) & `RoaminS/oqp15-universal-bounds-lean4` (Suite v2, Apache-2.0)**
   - Suite v1 commit: `adb9eb35b73ed97aa45f2158b6495ff09cd5baf9` (Palomar Registry `PALOMAR-2026-12-19-000121` v1; strictly disjoint 14-theorem suite).
   - Suite v2 (`oqp15-universal-bounds-lean4`, commit `dfef9d4`, strictly disjoint 10-theorem suite).
   - Used for: 104 helper modules adapted into `OQP15V3/` with imports redirected to `OQP15V3` (including `GB/*`, `Frobenius`, `Design`, `Compactness`, `BPDuality`, `UniformBand`, `Blocks`, `Extremal`, `Wick`, `RankTwoBase`, `PPTSufficiency`, `ThreeBudget`, and the `Minor*`/`Spill*`/`Normal*`/`Joint*`/`PPT*` block-decomposition and residual libraries).
   - Fresh Suite v3 modules (`OQP15V3/`): 22 new proof modules (`PurityBand1600x`, `SpillSharp158`, `NeutralLines`, `TwoLargest2x3`, `Holes146Cert`, `TwoLargestFold`, `TwoLargestAllDims`, `TwoEnds`, `TwoDipAllDims`, `Single149Cert`, `SingleNegHelpers`, `SingleNegAllDims`, `Wick4`, `CondPurityAllDims`, `CondPuritySquare`, `ConeDuality`, `BellWeyl3x3`, `BellAffine3x3`, `BellRadii3x3`, `BellSharp3x3`, `CyclicWitness`, `CyclicObstruction`, totaling 34,867 lines) plus `OQP15V3/NonVacuity.lean` (369 lines).
