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

/-! ## Shared Comparator Helper Definitions (Rule O9 — verbatim mirror of `Challenge.lean`) -/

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
(PROOF_v143 §2) on `ℂ^d ⊗ ℂ^d`, with closed-form fifth-root phase sum `R_d` (weight `5^{d-1}` on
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

end OpenQuantumProblem15
end
