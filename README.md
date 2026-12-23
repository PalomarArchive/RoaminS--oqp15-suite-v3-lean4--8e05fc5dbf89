# Open Quantum Problem 15 — Suite v3: Universal Purity Collar (1,600x), Single-Negative-Eigenvalue Exclusion, Conditional Purity, Sharp 3x3 Bell Radii, and Strictly-PPT Obstructions in Lean 4

Machine-checked **Lean 4 (`v4.36.0`, Mathlib `fc4f59e5`)** formalization certifying **10 matrix-level comparator theorems** (`T1–T10`, namespace `OpenQuantumProblem15`) over the six verbatim definitions (`IsDensityMatrix`, `partialTranspose`, `IsPPT`, `IsSeparable`, `IsAbsolutelySeparable`, `IsAbsolutelyPPT`) of `google-deepmind/formal-conjectures` (`FormalConjectures/OpenQuantumProblems/15.lean`).

This repository is a strictly disjoint **Suite v3** companion to:
- **Suite v1:** [`RoaminS/oqp15-separability-spectrum-lean4`](https://github.com/RoaminS/oqp15-separability-spectrum-lean4) (14 theorems, commit `adb9eb35`, Palomar Registry [`PALOMAR-2026-12-19-000121` v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000121&version=1));
- **Suite v2:** [`RoaminS/oqp15-universal-bounds-lean4`](https://github.com/RoaminS/oqp15-universal-bounds-lean4) (10 theorems, commit `2158497`, Palomar Registry [`PALOMAR-2026-12-22-000028` v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-22-000028&version=1)).

Zero declaration overlap exists across Suites v1, v2, and v3 (`14 + 10 + 10 = 34` distinct comparator-checked statements). **The general Open Quantum Problem 15 conjecture (`IsAbsolutelyPPT ↔ IsAbsolutelySeparable` for arbitrary spectra in `N, M ≥ 3`) remains open.** Mathematical novelty beyond the cited literature is unknown and not claimed where not established by the literature account.

- **License:** Apache-2.0 (`LICENSE`; upstream Apache-2.0 and MIT notices preserved in `THIRD_PARTY_LICENSES.md` and `OQP15V3/GB/LICENSE`)
- **Toolchain:** `leanprover/lean4:v4.36.0` (100 % Lean 4.36 `module` P1 system, 131 `.lean` files, 47,419 lines total; 130 non-`Challenge` modules with `0` `sorry`, `0` `native_decide`, `0` proof warnings, axioms strictly `[propext, Classical.choice, Quot.sound]`).
- **Audit result:** `lake_build_rc = 0`, `audit_check_rc = 0`, `comparator_rc = 0` (`audit/lean_audit_result.json`, cold build `884.56 s`, `warm_cache_hit = false`, `136/136` root Lean/config files byte-identical to audited tarball `ca649e4b...`).
- **Non-vacuity:** 10 separately compiled and axiom-checked concrete witnesses in `OQP15V3/NonVacuity.lean` (`audit/nonvacuity_job_result.json`, `0` warnings, standard axioms only) exercising every theorem T1–T10.
- **Internal review & Trusted Computing Base:** See [`TRUST.md`](TRUST.md) (including the Colab `bwrap` sandbox reserve pending isolated Palomar Registry CI replay, and disclosure that the internal review in `docs/REVIEW_MATRIX_v3.md` was conducted by two separate read-only automated AI reviewer sessions directed by the human author, with no external human peer review).

---

## Certified Statements (10/10 Comparator-Checked Declarations)

All 10 declarations live in namespace `OpenQuantumProblem15` (`Challenge.lean` / `Solution.lean` / `comparator.json`) over 21 mirrored definitions (`OQP15V3/VerbatimDefs.lean`):

| # | Declaration (`OpenQuantumProblem15.*`) | Exact Formalized Statement & Scope |
|---:|---|---|
| 1 | `purity_beyond_gurvits_barnum_1600x` | **All `2 ≤ N`, `2 ≤ M` (`n = min N M`, `D = NM`):** Every APPT density matrix `ρ` (`IsDensityMatrix ρ` and `IsAbsolutelyPPT ρ`) on $\mathbb{C}^N \otimes \mathbb{C}^M$ with $\operatorname{Re}\operatorname{Tr}(\rho^2) \le \frac{1}{D-1} + \frac{1}{25 n^2 (D-1)^2}$ satisfies `IsAbsolutelySeparable ρ` (strengthening the Gurvits–Barnum threshold $\frac{1}{D-1}$ under the added APPT hypothesis and our Suite v2 constant $\frac{1}{40000}$ by a factor of $1\,600$). |
| 2 | `bp_two_largest_eig_sum_all_dims` | **All `2 ≤ N`, `2 ≤ M` (universal upper bound):** Every unit-trace product-positive operator `W` (`IsProductPositive W`, `Re Tr W = 1`) and every rank-2 orthogonal projector `P` (`P.IsHermitian`, `P * P = P`, `P.trace = 2`) satisfy $\operatorname{Re}\operatorname{Tr}(W P) \le (1 + \sqrt{2})/2$. *(Comparator checks this universal upper bound; any sharpness discussion is separate from the current Comparator selection.)* |
| 3 | `two_dip_appt_as_all_dims` | **All `2 ≤ N`, `2 ≤ M`:** Every normalized APPT diagonal density matrix whose spectrum has `NM - 2` equal top weights `u > 0` and two lower weights `0 ≤ w₁, w₂ ≤ u` satisfies `IsAbsolutelySeparable`. |
| 4 | `single_neg_bp_spectral_bound_all_dims` | **All `2 ≤ N`, `2 ≤ M`:** For every unit-trace product-positive `W` with at most one negative eigenvalue `-n_neg` (`0 ≤ n_neg`, unit `z`, `(W + n_neg |z⟩⟨z|).PosSemidef`, and `n_neg = 0 ∨ W z = -n_neg z`), every rank-2 orthogonal projector `P`, and every `t ∈ [√2 - 1, 1]`, $(1 - t^2)\operatorname{Re}\operatorname{Tr}(W P) + (2t + t^2 - 1)\,n_{\mathrm{neg}} \le 1$. |
| 5 | `single_neg_bp_nonneg_on_appt_all_dims` | **All `2 ≤ N`, `2 ≤ M` (arbitrary Schmidt rank):** Every product-positive `W` satisfying `∃ n_neg z, 0 ≤ n_neg ∧ (W + n_neg |z⟩⟨z|).PosSemidef` satisfies `0 ≤ Re Tr(W ρ)` for every APPT density matrix `ρ`. |
| 6 | `conditional_purity_all_dims` | **All `2 ≤ N`, `2 ≤ M`:** For any unit vector `ψ` whose maximal squared product overlap is at most `p` (`0 ≤ p < 1`) and any Hermitian `Z` with `Z ψ = 0` that is nonnegative on all product vectors orthogonal to `ψ`, $(1 - p^2)\operatorname{Re}\operatorname{Tr}(Z^2) \le 12 (\operatorname{Re}\operatorname{Tr} Z)^2$. |
| 7 | `conditional_purity_max_entangled_square` | **All square `d ≥ 3` (strengthened upper bound):** For any Hermitian `Z` annihilating the maximally entangled vector `Ω_d = maxEntVec d` and nonnegative on product vectors orthogonal to `Ω_d`, $\operatorname{Re}\operatorname{Tr}(Z^2) \le \bigl(\frac{d+1}{d-1} + \frac{d}{(d-1)^2}\bigr)(\operatorname{Re}\operatorname{Tr} Z)^2$ (evaluating to `11/4` at `d = 3`). *(Comparator checks this strengthened upper bound only and does not assert optimality.)* |
| 8 | `bell_basis_separable_radii_3x3` | **Uniform `3 × 3` Weyl–Heisenberg Bell-basis lower-bound guarantees:** For every eligible Bell-diagonal APPT density matrix `K = bellDiagOp3 p` with minimum weight `p_min ≥ 0`, every Hermitian `E` with $\operatorname{Re}\operatorname{Tr}(E^2) \le (p_{\min}/3)^2$ yields `IsSeparableCone (K + E)`, and every traceless Hermitian `E` (`E.trace = 0`) with $\operatorname{Re}\operatorname{Tr}(E^2) \le p_{\min}^2 / 8$ yields `IsSeparable (K + E)`. *(Uniform class-wide lower bounds; sharpness is established specifically at `bellSharpState3` by T9.)* |
| 9 | `bell_basis_radii_sharp_3x3` | **Sharpness of both `3 × 3` Bell-basis radii at `bellSharpState3`:** `bellSharpState3 = (I + 2 |B_{0,0}⟩⟨B_{0,0}|)/11` is an APPT density matrix (`p_min = 1/11`), yet for every `1/33 < r < 1/11` there exists a Hermitian `E` (`Re Tr(E²) = r²`) with `bellSharpState3 + E` PSD and outside `IsSeparableCone`, and for every `1/(11√8) < r < 1/11` there exists a traceless Hermitian `E` (`Re Tr(E²) = r²`) making `bellSharpState3 + E` an entangled density matrix. *(Existential statement in `Challenge.lean`; concrete witness constructions live inside `OQP15V3/BellSharp3x3.lean`.)* |
| 10 | `cyclic_strict_ppt_obstruction_all_dims` | **All square `d ≥ 3`:** The explicit rational matrix `ρ_d = cyclicObstructionState d` is a strictly PPT (`ρ_d.PosDef` and `(partialTranspose ρ_d).PosDef`) entangled density matrix detected by the Tanahashi–Tomiyama cyclic witness `cyclicTanahashiWitness d`; every product-positive witness `V` detecting `ρ_d` is invertible and strictly negative definite on a `d(d-1)/2`-dimensional subspace; and every proper local compression `(P_A ⊗ P_B) ρ_d (P_A ⊗ P_B)` (`Re Tr P_A < d ∨ Re Tr P_B < d`) lies in `IsSeparableCone`. |

---

## Signature-vs-Construction Transparency

- Internal proof devices inside `OQP15V3/*.lean` (such as the 246 rational rectangles in `Holes146Cert.lean`, 51 tangent leaves in `Single149Cert.lean`, finite complex designs in `Design.lean` / `Wick4.lean`, explicit witness `Bell3.witnessW` in `BellSharp3x3.lean`, and fifth-root phase sums in `CyclicObstruction.lean`) are **proof methods**, not hypotheses or properties of the existential/universal statements in `Challenge.lean`.
- The general Open Quantum Problem 15 conjecture remains open; no resolution is claimed.

---

## Local Verification & Reproduction

### 1. Lean 4.36.0 Build & Comparator Check
```bash
lake build Challenge Solution
# Requires the Palomar comparator CLI installed in your environment:
lake comparator --config comparator.json
```
To also build the separately audited concrete witnesses:
```bash
lake build OQP15V3.NonVacuity
```
See `audit/lean_audit_result.json` (`0 / 0 / 0`, `884.56 s`, cold cache) and `audit/nonvacuity_job_result.json` (`10/10` witnesses).

### 2. Supplementary Outside-Lean Checks (Python)
From the repository root (requires Python 3 and NumPy):
```bash
python3 -IB deliverable/verify_matrix_cert_v3.py
```
This script performs **supplementary checks covering the ten declarations**: it checks declaration names and the `21/21` O9 mirrored definitions against `Challenge.lean`, verifies `zero_overlap_v1_v2: true`, evaluates selected formulas and numerical witnesses, and tests **`14/14`** programmed adversarial mutations. These outside-Lean checks do not establish the universally quantified theorems; formal proof verification is performed by **Lean 4 and Comparator** (Section 1 above).

---

## Repository Layout

- `Challenge.lean`, `Solution.lean`, `OQP15V3.lean`, `OQP15V3/**/*.lean` — Lean 4.36.0 `module` P1 formalization (`OQP15V3/NonVacuity.lean` holds 10 concrete witnesses; `OQP15V3/GB/` carries upstream Gurvits–Barnum modules with `GB/LICENSE`).
- `comparator.json`, `formalization.yaml`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` — Palomar-ready build and audit configuration.
- `TRUST.md`, `THIRD_PARTY_LICENSES.md`, `LICENSE` — Trusted Computing Base, reserves, and Apache-2.0 / MIT attribution records.
- `audit/` — cold audit JSON (`lean_audit_result.json`), NonVacuity audit JSON (`nonvacuity_job_result.json`), `final_gate.json`, `SHA256_baseline.txt`, and `TARGET_CONTRACT.json`.
- `deliverable/` — standalone Python exact/numerical verifier and 14-mutation adversarial suite (`verify_matrix_cert_v3.py`).
- `docs/` — mathematical proof overview (`PROOF_MATRIX_v3.md`), internal dual AI read-only adversarial review (`REVIEW_MATRIX_v3.md`), and verification report (`ASTRA_REPORT_v3.md`).
- `CITATION.cff`, `.zenodo.json`, `codemeta.json`, `paper/HAL_TEI.xml`, `paper/PUBLISH_MANIFEST.json` — archival and citation metadata.
