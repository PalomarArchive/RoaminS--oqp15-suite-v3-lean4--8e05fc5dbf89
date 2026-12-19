# ASTRA Report — Mission `29_OQP15_MATRIX_CERT_V3` (`OQP15V3`, Lean `v4.36.0`)

## 1. Executive Certification Summary

All **10/10 sealed matrix-level theorems** (`T1`–`T10`, strictly disjoint from Suite v1 @ `adb9eb35` and Suite v2 `oqp15-universal-bounds-lean4`) over the six verbatim `FormalConjectures/OpenQuantumProblems/15.lean` definitions have been unconditionally certified in Lean `v4.36.0` on a **full cold cache** (`force_clean_cache: true`) with **`0 / 0 / 0`** (`lake_build_rc = 0`, `audit_check_rc = 0`, `comparator_rc = 0`, `bad_axioms = {}`, `forbidden_hits = []`, **zero proof warnings**), alongside **10/10 compiled concrete non-vacuity witnesses** in `OQP15V3/NonVacuity.lean` (also 0 warnings, standard axioms only).

- **Canonical Cold Audit:** `colab_logs/lean_audit_result.json` (`colab_logs/20261217-232521_lean_build`, `warm_cache_hit = false`, `884.56 s`, `workspace_bundle.tar.gz` SHA-256 `ca649e4b320a0121b1518667a377777e8210829871ac2516e6066fe784d789f4`, 100 % byte-identical to local `lean_project/`).
- **Non-Vacuity Audit:** `colab_logs/20261217-230454_lean_build/job_result.json` (all 10 witnesses `OpenQuantumProblem15.NonVacuity.witness_T1..witness_T10` verified `[propext, Classical.choice, Quot.sound]`, `comparator_rc = 0`).
- **Sealed Files (`logs/SHA256_baseline.txt`):** 4/4 intact (`TARGET_CONTRACT.json`, `Challenge.lean`, `OQP15V3/VerbatimDefs.lean`, `comparator.json`).
- **Standalone Python Verifier (`deliverable/verify_matrix_cert_v3.py`):** `ok: true`, `10/10` theorem checks, `21/21` O9 verbatim definitions, `zero_overlap_v1_v2: true`, `14/14` adversarial mutations rejected.
- **Process-Isolation Reserve:** Colab containers lack `bwrap`, so `lake comparator` ran with `--inadvisably-no-sandbox` (`Lean default kernel accepts the solution. Your solution is okay!`). Full `con-ron` + `nanoda` + `bwrap` sandboxed replay is left to Palomar Registry CI.
- **Double Independent Read-Only Adversarial Review:** Completed in `work_notes/REVIEW_MATRIX_v3.md` (two independent read-only reviewers covering cryptographic/kernel integrity, mathematical fidelity, Palomar hygiene, and the 3 Hostile Maintainer questions of `SKILL_CREDIBILITY_RIGOR.md §3`); all non-Lean defects caught during review were resolved and re-verified, bringing the gate to **`ACCEPTÉ ≠ GO`** (zero git push, zero PR, zero external publication performed).

---

## 2. Scientific Scope, Honesty & Palomar Signature-vs-Construction Hygiene

1. **General Open Quantum Problem 15 Remains OPEN:** This formalization establishes ten universal matrix-level theorems advancing purity balls, block-positive spectral bounds, single-negative-eigenvalue exclusion, conditional purity, `3 × 3` Bell-basis radii, and strictly-PPT obstructions. It does **not** prove or claim general resolution of `IsAbsolutelyPPT ↔ IsAbsolutelySeparable` in dimensions `N, M ≥ 3`.
2. **Signature-vs-Construction Hygiene (`codex:gpt-6.2-sol` / Palomar):**
   - No internal proof construction in `Solution.lean` or `OQP15V3/*.lean` is attributed to existential signatures in `Challenge.lean`.
   - Specifically, in **T9 (`bell_basis_radii_sharp_3x3`)**, the sealed statement in `Challenge.lean` asserts purely existential perturbations `∃ E, ...` outside the radii `1/33` and `1/(11 √8)` around `bellSharpState3 = (I + 2 |B_{0,0}⟩⟨B_{0,0}|) / 11`. The explicit operators `W = P_φ^Γ` (`φ = (|01⟩ - |10⟩)/√2`, defined as `Bell3.witnessW`) and `V = W - I/9` (constructed inline in `bell_basis_radii_sharp_3x3_proof`) are concrete internal proof witnesses inside `OQP15V3/BellSharp3x3.lean` and are **not** required by the `Challenge.lean` signature.
   - Similarly, the 246 rational rectangles (`Holes146Cert.lean`, T2), 51 rational tangent leaves (`Single149Cert.lean`, T4), finite complex designs (`Design.lean`, `Wick4.lean`, T1/T6/T7), and 5th-root Fourier averaging (`CyclicObstruction.lean`, T10) are internal proof methods inside `OQP15V3/`, while `Challenge.lean` states pure universal matrix theorems.

---

## 3. Ready-to-Use Palomar `formalization.yaml` Provenance Notes

```yaml
# Draft provenance metadata for future Palomar Registry submission (NOT submitted yet)
lean_version: "4.36.0"
scope:
  axioms: [] # Uses Lean 4's three standard axioms exclusively: [propext, Classical.choice, Quot.sound]
  permitted_axioms:
    - propext
    - Classical.choice
    - Quot.sound
ai_assistance:
  models:
    - "Google Gemini 4 Neon (xhigh) in Antigravity"
    - "OpenAI GPT-6.3 Astra (high) in Codex"
related_formalizations:
  - name: "google-deepmind/formal-conjectures (FormalConjectures/OpenQuantumProblems/15.lean)"
    relationship: adapts
    notes: "Verbatim six core definitions (IsDensityMatrix, partialTranspose, IsPPT, IsSeparable, IsAbsolutelySeparable, IsAbsolutelyPPT)."
  - name: "RoaminS/oqp15-separability-spectrum-lean4 (Suite v1, commit adb9eb35b73ed97aa45f2158b6495ff09cd5baf9)"
    relationship: adapts
    notes: "Strictly disjoint 14-theorem Suite v1; foundational block/duality/compactness infrastructure adapted."
  - name: "RoaminS/oqp15-universal-bounds-lean4 (Suite v2)"
    relationship: adapts
    notes: "Strictly disjoint 10-theorem Suite v2; 104 helper modules (including OQP15V2/GB, design, blocks, and residual libraries) adapted with redirected imports."
  - name: "VictorLiwentao/fc-palomar-proofs (PALOMAR-2026-12-08-000017) & cmbant/ppt-gme-three-qubit"
    relationship: adapts
    notes: "Gurvits-Barnum purity ball and Frobenius block-positivity modules ported to Lean 4.36.0 module syntax under OQP15V3/GB/."
literature_references:
  - citation: "L. Gurvits and H. Barnum, Largest separable balls around the maximally mixed bipartite quantum state, Phys. Rev. A 66, 062311 (2002)"
    relationship: adapts
  - citation: "R. Hildebrand, Positive partial transpose from spectra, Phys. Rev. A 76, 052325 (2007)"
    relationship: adapts
  - citation: "Z. Song and L. Chen, On the extreme points of sets of absolutely separable and PPT states, Phys. Rev. A 112, 022409 (2025), arXiv:2409.14347"
    relationship: adapts
  - citation: "Z. Song and L. Chen, Spectral characterizations of entanglement witnesses, J. Math. Phys. 67, 072204 (2026), arXiv:2508.11308"
    relationship: adapts
  - citation: "K. Tanahashi and J. Tomiyama, Indecomposable positive maps in matrix algebras, Canad. Math. Bull. 31(3), 308-317 (1988)"
    relationship: adapts
```
