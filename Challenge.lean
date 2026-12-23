module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem15

/-! ## Verbatim Definitions from `google-deepmind/formal-conjectures` (`OpenQuantumProblems/15.lean`) -/

variable {n m : Type*} [Fintype n] [Fintype m]

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The transpose $\rho^\Gamma$ on the second factor, defined by
$(X \otimes Y)^\Gamma = X \otimes Y^\intercal$ on simple tensors and extended linearly. -/
def partialTranspose (ρ : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun i j => ρ (i.1, j.2) (j.1, i.2)

/-- A state has a positive transpose on the second factor (is PPT) if $\rho^\Gamma \succeq 0$. -/
def IsPPT (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  (partialTranspose ρ).PosSemidef

/-- A state on $\mathbb{C}^n \otimes \mathbb{C}^m$ is separable if it is a convex combination
$\sum_i p_i\, \alpha_i \otimes \beta_i$ of products of density matrices. By Carathéodory's theorem,
finite sums suffice. -/
def IsSeparable (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (α : Fin r → Matrix n n ℂ) (β : Fin r → Matrix m m ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsDensityMatrix (α i)) ∧
      (∀ i, IsDensityMatrix (β i)) ∧ ρ = ∑ i, p i • (α i ⊗ₖ β i)

variable [DecidableEq n] [DecidableEq m]

/-- A state $\rho$ is absolutely separable (separable from spectrum) if $U \rho U^\dagger$ is
separable for every unitary $U$. -/
def IsAbsolutelySeparable (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (n × m) ℂ, IsSeparable (U * ρ * star U)

/-- A state $\rho$ is absolutely PPT (PPT from spectrum) if $U \rho U^\dagger$ is PPT for every
unitary $U$. -/
def IsAbsolutelyPPT (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (n × m) ℂ, IsPPT (U * ρ * star U)

/-! ## Shared Comparator Helper Definitions (Rule O9 — mirrored identically in `OQP15V3.VerbatimDefs`) -/

/-- A Hermitian matrix `W` on `ℂ^N ⊗ ℂ^M` is block-positive (product-positive) if
`⟨a ⊗ b | W | a ⊗ b⟩ ≥ 0` for all local vectors `a, b`. -/
def IsProductPositive {N M : ℕ} (W : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) : Prop :=
  W.IsHermitian ∧ ∀ (a : Fin N → ℂ) (b : Fin M → ℂ),
    0 ≤ (star (fun p : Fin N × Fin M => a p.1 * b p.2) ⬝ᵥ
          W.mulVec (fun p => a p.1 * b p.2)).re

/-- Unnormalized separable cone: finite nonnegative linear combinations of product density matrices. -/
def IsSeparableCone {n m : Type*} [Fintype n] [Fintype m]
    (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (α : Fin r → Matrix n n ℂ) (β : Fin r → Matrix m m ℂ),
    (∀ i, 0 ≤ p i) ∧ (∀ i, IsDensityMatrix (α i)) ∧
      (∀ i, IsDensityMatrix (β i)) ∧ ρ = ∑ i, p i • (α i ⊗ₖ β i)

/-- Swap (flip) operator `F` on `ℂ^d ⊗ ℂ^d`, mapping `|a, b⟩ ↦ |b, a⟩`. -/
noncomputable def flipOp (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun i j => if i.1 = j.2 ∧ i.2 = j.1 then 1 else 0

/-- Standard maximally entangled unit vector `Ω_d = d^{-1/2} ∑_i |i, i⟩` on `ℂ^d ⊗ ℂ^d`. -/
noncomputable def maxEntVec (d : ℕ) : Fin d × Fin d → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) else 0

/-- Primitive cube root of unity `ω_3 = -1/2 + (√3 / 2) i`. -/
noncomputable def omega3 : ℂ :=
  ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

/-- Standard `3 × 3` Weyl–Heisenberg Bell basis vector `|B_{a,b}⟩ = 3^{-1/2} ∑_k ω_3^{a k} |k, k + b mod 3⟩`. -/
noncomputable def weylBellVec3 (a b : Fin 3) : Fin 3 × Fin 3 → ℂ :=
  fun p =>
    if p.2.val = (p.1.val + b.val) % 3 then
      ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * omega3 ^ (a.val * p.1.val)
    else 0

/-- Rank-1 orthogonal projector `|B_{a,b}⟩⟨B_{a,b}|` onto the `(a, b)` Weyl–Heisenberg Bell vector. -/
noncomputable def weylBellProj3 (a b : Fin 3) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.vecMulVec (weylBellVec3 a b) (star (weylBellVec3 a b))

/-- Bell-diagonal Hermitian operator `∑_{a,b} p(a,b) |B_{a,b}⟩⟨B_{a,b}|` on `ℂ^3 ⊗ ℂ^3`. -/
noncomputable def bellDiagOp3 (p : Fin 3 × Fin 3 → ℝ) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ∑ a : Fin 3, ∑ b : Fin 3, (p (a, b) : ℂ) • weylBellProj3 a b

/-- Sharpness witness state `K = (I + 2 |B_{0,0}⟩⟨B_{0,0}|) / 11` on `ℂ^3 ⊗ ℂ^3` (APPT, `p_min = 1/11`). -/
noncomputable def bellSharpState3 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  ((1 / 11 : ℝ) : ℂ) • (1 + (2 : ℂ) • weylBellProj3 0 0)

/-- Diagonal projector `I_D` onto diagonal pairs `(i, i)` in `ℂ^d ⊗ ℂ^d`. -/
noncomputable def cyclicDiagProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun i j => if i = j ∧ i.1 = i.2 then 1 else 0

/-- Diagonal projector `I_C` onto cyclic pairs `(i, (i+1) mod d)` in `ℂ^d ⊗ ℂ^d`. -/
noncomputable def cyclicShiftProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun i j => if i = j ∧ i.2.val = (i.1.val + 1) % d then 1 else 0

/-- Diagonal projector `I_B` onto complementary off-diagonal pairs in `ℂ^d ⊗ ℂ^d`. -/
noncomputable def cyclicOtherProj (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun i j => if i = j ∧ i.1 ≠ i.2 ∧ i.2.val ≠ (i.1.val + 1) % d then 1 else 0

/-- Tanahashi–Tomiyama cyclic entanglement witness `T_d = (d - 1) I_D + I_C - F` on `ℂ^d ⊗ ℂ^d`. -/
noncomputable def cyclicTanahashiWitness (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (((d : ℝ) - 1 : ℝ) : ℂ) • cyclicDiagProj d + cyclicShiftProj d - flipOp d

/-- Unnormalized explicit rational strictly-PPT entangled matrix `S_d = R_d + d^{-40 d} Y_d`
on `ℂ^d ⊗ ℂ^d`, with closed-form fifth-root phase sum `R_d` (weight `5^{d-1}` on
diagonal axes and each unordered `{ij, ji}` pair block, plus `I_B`). -/
noncomputable def cyclicObstructionUnnorm (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  let R_d : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    Matrix.of (fun (i j : Fin d × Fin d) =>
      if i = j ∨ (i.1 = j.2 ∧ i.2 = j.1) then (((5 : ℝ) ^ (d - 1) : ℝ) : ℂ) else 0) +
    cyclicOtherProj d
  let eta : ℝ := 1 / (100 * (d : ℝ) ^ 3)
  let alpha : ℝ := 1 / (2 * ((d : ℝ) - 1 + eta))
  let Y_d : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    flipOp d + ((1 / 2 : ℝ) : ℂ) • cyclicShiftProj d + (2 : ℂ) • cyclicOtherProj d +
    (alpha : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
  R_d + (((((d : ℝ) ^ (40 * d))⁻¹ : ℝ) : ℂ)) • Y_d

/-- Normalized explicit strictly-PPT entangled state `ρ_d = (Tr S_d)⁻¹ S_d` on `ℂ^d ⊗ ℂ^d`. -/
noncomputable def cyclicObstructionState (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (cyclicObstructionUnnorm d).trace⁻¹ • cyclicObstructionUnnorm d

/-! ## Flagship Matrix-Level Theorems (OQP 15 v40–v158 Suite v3 · 10 Sealed Comparator Targets) -/

/-- 1. Universal 1,600x Wider APPT Purity Collar Beyond Gurvits–Barnum:
for all `2 ≤ N`, `2 ≤ M` with `n = min N M` and `D = N * M`, every APPT density matrix `ρ` on
`ℂ^N ⊗ ℂ^M` satisfying `Tr(ρ²) ≤ 1/(D - 1) + 1/(25 n² (D - 1)²)` is absolutely separable
(strengthening our Suite v2 constant `1/40000` by a factor of `1600`). -/
theorem purity_beyond_gurvits_barnum_1600x
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hρ : IsDensityMatrix ρ) (hAPPT : IsAbsolutelyPPT ρ)
    (hpur : (ρ * ρ).trace.re ≤
      1 / ((N : ℝ) * M - 1) +
      1 / (25 * (((min N M : ℕ) : ℝ) ^ 2) * ((N : ℝ) * M - 1) ^ 2)) :
    IsAbsolutelySeparable ρ := by
  sorry

/-- 2. Universal Upper Bound on the Sum of the Two Largest Eigenvalues of Any Block-Positive
Operator: for all `2 ≤ N`, `2 ≤ M`, every unit-trace product-positive operator `W` on
`ℂ^N ⊗ ℂ^M`, and every rank-2 orthogonal projector `P`, we have `Re Tr(W P) ≤ (1 + √2) / 2`.
(Comparator checks this universal upper bound; any sharpness argument is separate from the
current Comparator selection.) -/
theorem bp_two_largest_eig_sum_all_dims
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (W : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hW : IsProductPositive W) (hWtr : W.trace.re = 1)
    (P : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hPherm : P.IsHermitian) (hPidem : P * P = P) (hPtr : P.trace = 2) :
    (W * P).trace.re ≤ (1 + Real.sqrt 2) / 2 := by
  sorry

/-- 3. Universal Two-Dip Absolute Separability in All Bipartite Dimensions:
for all `2 ≤ N`, `2 ≤ M`, every APPT diagonal density matrix whose spectrum consists of `NM - 2`
equal top weights `u > 0` and two lower weights `0 ≤ w₁, w₂ ≤ u` is absolutely separable. -/
theorem two_dip_appt_as_all_dims
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (u : ℝ) (hu : 0 < u)
    (w : Fin N × Fin M → ℝ)
    (hw : ∃ (i₁ i₂ : Fin N × Fin M), i₁ ≠ i₂ ∧
      0 ≤ w i₁ ∧ w i₁ ≤ u ∧ 0 ≤ w i₂ ∧ w i₂ ≤ u ∧
      ∀ i : Fin N × Fin M, i ≠ i₁ → i ≠ i₂ → w i = u)
    (hAPPT : IsAbsolutelyPPT
      (((∑ i : Fin N × Fin M, w i : ℝ)⁻¹ : ℂ) •
        Matrix.diagonal (fun i : Fin N × Fin M => (w i : ℂ)))) :
    IsAbsolutelySeparable
      (((∑ i : Fin N × Fin M, w i : ℝ)⁻¹ : ℂ) •
        Matrix.diagonal (fun i : Fin N × Fin M => (w i : ℂ))) := by
  sorry

/-- 4. Universal Spectral Coupling Bound for Block-Positive Operators With At Most One Negative
Eigenvalue: for all `2 ≤ N`, `2 ≤ M`, every unit-trace product-positive `W` with at
most one negative eigenvalue `-n` (eigenpair `W z = -n z`, `W + n |z⟩⟨z| ⪰ 0`, or `n = 0` when
`W ⪰ 0`), every rank-2 orthogonal projector `P`, and every `t ∈ [√2 - 1, 1]`, we have
`(1 - t²) Re Tr(W P) + (2 t + t² - 1) n ≤ 1`. -/
theorem single_neg_bp_spectral_bound_all_dims
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (W : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hW : IsProductPositive W) (hWtr : W.trace.re = 1)
    (n_neg : ℝ) (hn0 : 0 ≤ n_neg)
    (z : Fin N × Fin M → ℂ) (hz : (star z ⬝ᵥ z).re = 1)
    (hWshift : (W + (n_neg : ℂ) • Matrix.vecMulVec z (star z)).PosSemidef)
    (hWeig : n_neg = 0 ∨ W.mulVec z = (-(n_neg : ℂ)) • z)
    (P : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hPherm : P.IsHermitian) (hPidem : P * P = P) (hPtr : P.trace = 2)
    (t : ℝ) (htlo : Real.sqrt 2 - 1 ≤ t) (hthi : t ≤ 1) :
    (1 - t ^ 2) * (W * P).trace.re + (2 * t + t ^ 2 - 1) * n_neg ≤ 1 := by
  sorry

/-- 5. Universal Exclusion of All Single-Negative-Eigenvalue Entanglement Witnesses on APPT States
in All Dimensions and Arbitrary Schmidt Rank: for all `2 ≤ N`, `2 ≤ M`, every
product-positive `W` on `ℂ^N ⊗ ℂ^M` with at most one strictly negative eigenvalue satisfies
`0 ≤ Re Tr(W ρ)` for every APPT density matrix `ρ`. -/
theorem single_neg_bp_nonneg_on_appt_all_dims
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (W : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) (hW : IsProductPositive W)
    (hOneNeg : ∃ (n_neg : ℝ) (z : Fin N × Fin M → ℂ),
      0 ≤ n_neg ∧ (W + (n_neg : ℂ) • Matrix.vecMulVec z (star z)).PosSemidef)
    (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hρ : IsDensityMatrix ρ) (hAPPT : IsAbsolutelyPPT ρ) :
    0 ≤ (W * ρ).trace.re := by
  sorry

/-- 6. Universal Conditional Purity Inequality in All Rectangular Dimensions (developed for this
project): for all `2 ≤ N`, `2 ≤ M`, any unit vector `ψ` whose maximal product overlap squared is
at most `p < 1`, and any Hermitian `Z` with `Z ψ = 0` that is nonnegative on all product vectors
orthogonal to `ψ`, we have `(1 - p²) Re Tr(Z²) ≤ 12 (Re Tr Z)²`. -/
theorem conditional_purity_all_dims
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (psi : Fin N × Fin M → ℂ) (hpsi : (star psi ⬝ᵥ psi).re = 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hschmidt : ∀ (a : Fin N → ℂ) (b : Fin M → ℂ),
      (star a ⬝ᵥ a).re = 1 → (star b ⬝ᵥ b).re = 1 →
      Complex.normSq (star (fun q : Fin N × Fin M => a q.1 * b q.2) ⬝ᵥ psi) ≤ p)
    (Z : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hZherm : Z.IsHermitian) (hZpsi : Z.mulVec psi = 0)
    (hZcond : ∀ (a : Fin N → ℂ) (b : Fin M → ℂ),
      (star (fun q : Fin N × Fin M => a q.1 * b q.2) ⬝ᵥ psi) = 0 →
      0 ≤ (star (fun q : Fin N × Fin M => a q.1 * b q.2) ⬝ᵥ
            Z.mulVec (fun q => a q.1 * b q.2)).re) :
    (1 - p ^ 2) * (Z * Z).trace.re ≤ 12 * (Z.trace.re) ^ 2 := by
  sorry

/-- 7. Strengthened Conditional Purity Upper Bound for the Maximally Entangled Vector in All
Square Dimensions `d ≥ 3` (developed for this project, evaluating to `11/4` at `d = 3`; Comparator
checks this upper bound only and does not assert optimality): for any Hermitian `Z` annihilating
`Ω_d` and nonnegative on product vectors orthogonal to `Ω_d`,
`Re Tr(Z²) ≤ ((d + 1)/(d - 1) + d/(d - 1)²) (Re Tr Z)²`. -/
theorem conditional_purity_max_entangled_square
    (d : ℕ) (hd : 3 ≤ d)
    (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hZherm : Z.IsHermitian) (hZpsi : Z.mulVec (maxEntVec d) = 0)
    (hZcond : ∀ (a b : Fin d → ℂ),
      (star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ maxEntVec d) = 0 →
      0 ≤ (star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ
            Z.mulVec (fun q => a q.1 * b q.2)).re) :
    (Z * Z).trace.re ≤
      (((d : ℝ) + 1) / ((d : ℝ) - 1) + (d : ℝ) / ((d : ℝ) - 1) ^ 2) * (Z.trace.re) ^ 2 := by
  sorry

/-- 8. Uniform Frobenius Separability Lower-Bound Radii Around Standard Weyl–Heisenberg Bell-Basis
APPT States in `3 × 3`: for every eligible Bell-diagonal APPT density matrix `K = bellDiagOp3 p`
with minimum weight `p_min ≥ 0`, the Hermitian Frobenius ball of radius `p_min / 3` lies in the
separable cone, and the traceless Hermitian Frobenius ball of radius `p_min / √8` consists of
separable states. (Uniform class-wide lower-bound guarantees; sharpness is established specifically
at `bellSharpState3` by `bell_basis_radii_sharp_3x3`.) -/
theorem bell_basis_separable_radii_3x3
    (p : Fin 3 × Fin 3 → ℝ) (p_min : ℝ)
    (hpmin0 : 0 ≤ p_min) (hpmin : ∀ i, p_min ≤ p i)
    (hK : IsDensityMatrix (bellDiagOp3 p)) (hAPPT : IsAbsolutelyPPT (bellDiagOp3 p)) :
    (∀ E : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      E.IsHermitian → (E * E).trace.re ≤ (p_min / 3) ^ 2 →
      IsSeparableCone (bellDiagOp3 p + E)) ∧
    (∀ E : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      E.IsHermitian → E.trace = 0 → (E * E).trace.re ≤ p_min ^ 2 / 8 →
      IsSeparable (bellDiagOp3 p + E)) := by
  sorry

/-- 9. Sharpness of Both Bell-Basis Radii `p_min / 3` and `p_min / √8` at `bellSharpState3` in
`3 × 3`: the Bell-diagonal state `bellSharpState3 = (I + 2 |B_{0,0}⟩⟨B_{0,0}|) / 11` is APPT
(`p_min = 1/11`), yet for every radius `1/33 < r < 1/11` there exists a Hermitian perturbation of
Frobenius norm `r` leaving the separable cone while remaining positive semidefinite, and for every
`1/(11√8) < r < 1/11` there exists a traceless Hermitian perturbation of Frobenius norm `r`
producing an entangled density matrix. -/
theorem bell_basis_radii_sharp_3x3 :
    IsDensityMatrix bellSharpState3 ∧
    IsAbsolutelyPPT bellSharpState3 ∧
    (∀ r : ℝ, (1 / 33 : ℝ) < r → r < (1 / 11 : ℝ) →
      ∃ E : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
        E.IsHermitian ∧ (E * E).trace.re = r ^ 2 ∧
        (bellSharpState3 + E).PosSemidef ∧ ¬ IsSeparableCone (bellSharpState3 + E)) ∧
    (∀ r : ℝ, (1 / (11 * Real.sqrt 8) : ℝ) < r → r < (1 / 11 : ℝ) →
      ∃ E : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
        E.IsHermitian ∧ E.trace = 0 ∧ (E * E).trace.re = r ^ 2 ∧
        IsDensityMatrix (bellSharpState3 + E) ∧ ¬ IsSeparable (bellSharpState3 + E)) := by
  sorry

/-- 10. Universal Quadratic Strictly-PPT Entanglement Obstruction in All Square Dimensions `d ≥ 3`:
the explicit rational state `ρ_d = cyclicObstructionState d` on `ℂ^d ⊗ ℂ^d` is
strictly PPT (`ρ_d ≻ 0` and `ρ_d^Γ ≻ 0`), entangled (detected by `cyclicTanahashiWitness d`),
every product-positive witness `V` detecting `ρ_d` is invertible and strictly negative definite on
a `d(d-1)/2`-dimensional subspace, and every proper local compression `(P_A ⊗ P_B) ρ_d (P_A ⊗ P_B)`
(`Tr P_A < d` or `Tr P_B < d`) lies in the separable cone. -/
theorem cyclic_strict_ppt_obstruction_all_dims
    (d : ℕ) (hd : 3 ≤ d) :
    let rho := cyclicObstructionState d
    IsDensityMatrix rho ∧
    rho.PosDef ∧
    (partialTranspose rho).PosDef ∧
    IsProductPositive (cyclicTanahashiWitness d) ∧
    (cyclicTanahashiWitness d * rho).trace.re < 0 ∧
    ¬ IsSeparable rho ∧
    (∀ V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      IsProductPositive V → (V * rho).trace.re < 0 →
      (∀ v : Fin d × Fin d → ℂ, v ≠ 0 → V.mulVec v ≠ 0) ∧
      ∃ f : Fin (d * (d - 1) / 2) → (Fin d × Fin d → ℂ),
        LinearIndependent ℂ f ∧
        ∀ c : Fin (d * (d - 1) / 2) → ℂ, c ≠ 0 →
          (star (∑ i, c i • f i) ⬝ᵥ V.mulVec (∑ i, c i • f i)).re < 0) ∧
    (∀ (P_A P_B : Matrix (Fin d) (Fin d) ℂ),
      P_A.IsHermitian → P_A * P_A = P_A →
      P_B.IsHermitian → P_B * P_B = P_B →
      (P_A.trace.re < (d : ℝ) ∨ P_B.trace.re < (d : ℝ)) →
      IsSeparableCone ((P_A ⊗ₖ P_B) * rho * (P_A ⊗ₖ P_B))) := by
  sorry

end OpenQuantumProblem15
end
