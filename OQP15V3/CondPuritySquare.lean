module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Wick4
public import OQP15V3.ConeDuality

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix

namespace OpenQuantumProblem15.CondPuritySquare

/-! # Theorem 7: Strengthened Conditional Purity Upper Bound for the Maximally Entangled Vector (`d ≥ 3`)

Implements the strengthened square-dimension conditional purity upper bound (from internal project
working notes, not bundled in this repository) via our exact finite degree-(4,4) Wick design
`OQP15V3.Wick4` (zero `MeasureTheory`). Comparator checks the upper bound only and does not assert
optimality. -/

/-- Exact degree-(3, 3) Wick pairing over the 6 permutations of `Fin 3`. -/
theorem wick3 {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ i₁ i₂ j₀ j₁ j₂ : ι) :
    Wick4.expect (fun s : Wick4.Sample ι =>
      Wick4.vec s i₀ * Wick4.vec s i₁ * Wick4.vec s i₂ *
      star (Wick4.vec s j₀) * star (Wick4.vec s j₁) * star (Wick4.vec s j₂)) =
    (if i₀ = j₀ ∧ i₁ = j₁ ∧ i₂ = j₂ then 1 else 0) +
    (if i₀ = j₀ ∧ i₁ = j₂ ∧ i₂ = j₁ then 1 else 0) +
    (if i₀ = j₁ ∧ i₁ = j₀ ∧ i₂ = j₂ then 1 else 0) +
    (if i₀ = j₁ ∧ i₁ = j₂ ∧ i₂ = j₀ then 1 else 0) +
    (if i₀ = j₂ ∧ i₁ = j₀ ∧ i₂ = j₁ then 1 else 0) +
    (if i₀ = j₂ ∧ i₁ = j₁ ∧ i₂ = j₀ then 1 else 0) := by
  let p : Fin 3 → ι := fun t => match t with | 0 => i₀ | 1 => i₁ | 2 => i₂
  let q : Fin 3 → ι := fun t => match t with | 0 => j₀ | 1 => j₁ | 2 => j₂
  have hL : (fun s : Wick4.Sample ι =>
      Wick4.vec s i₀ * Wick4.vec s i₁ * Wick4.vec s i₂ *
      star (Wick4.vec s j₀) * star (Wick4.vec s j₁) * star (Wick4.vec s j₂)) =
      (fun s => (∏ t : Fin 3, Wick4.vec s (p t)) * (∏ t : Fin 3, star (Wick4.vec s (q t)))) := by
    funext s
    simp only [Fin.prod_univ_three, p, q]
    ring
  rw [hL, Wick4.expect_wick (by omega)]
  let σ0 : Equiv.Perm (Fin 3) := 1
  let σ1 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let σ2 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ3 : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
  let σ4 : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
  let σ5 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {σ0, σ1, σ2, σ3, σ4, σ5} := by decide
  rw [huniv]
  have hnd : ([σ0, σ1, σ2, σ3, σ4, σ5] : List (Equiv.Perm (Fin 3))).Nodup := by decide
  have hsum : ∑ σ ∈ ({σ0, σ1, σ2, σ3, σ4, σ5} : Finset (Equiv.Perm (Fin 3))),
      (∏ t : Fin 3, (if p t = q (σ t) then (1 : ℂ) else 0)) =
      (∏ t : Fin 3, (if p t = q (σ0 t) then (1 : ℂ) else 0)) +
      (∏ t : Fin 3, (if p t = q (σ1 t) then (1 : ℂ) else 0)) +
      (∏ t : Fin 3, (if p t = q (σ2 t) then (1 : ℂ) else 0)) +
      (∏ t : Fin 3, (if p t = q (σ3 t) then (1 : ℂ) else 0)) +
      (∏ t : Fin 3, (if p t = q (σ4 t) then (1 : ℂ) else 0)) +
      (∏ t : Fin 3, (if p t = q (σ5 t) then (1 : ℂ) else 0)) := by
    have h0 : σ0 ∉ ({σ1, σ2, σ3, σ4, σ5} : Finset (Equiv.Perm (Fin 3))) := by decide
    have h1 : σ1 ∉ ({σ2, σ3, σ4, σ5} : Finset (Equiv.Perm (Fin 3))) := by decide
    have h2 : σ2 ∉ ({σ3, σ4, σ5} : Finset (Equiv.Perm (Fin 3))) := by decide
    have h3 : σ3 ∉ ({σ4, σ5} : Finset (Equiv.Perm (Fin 3))) := by decide
    have h4 : σ4 ∉ ({σ5} : Finset (Equiv.Perm (Fin 3))) := by decide
    rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
      Finset.sum_insert h4, Finset.sum_singleton]
    ring
  rw [hsum]
  have hval : ∀ (a b c : Fin 3) (σ : Equiv.Perm (Fin 3)),
      σ 0 = a → σ 1 = b → σ 2 = c →
      (∏ t : Fin 3, (if p t = q (σ t) then (1 : ℂ) else 0)) =
        if p 0 = q a ∧ p 1 = q b ∧ p 2 = q c then 1 else 0 := by
    intro a b c σ h0 h1 h2
    rw [Fin.prod_univ_three, h0, h1, h2]
    split_ifs <;> simp_all
  rw [hval 0 1 2 σ0 (by decide) (by decide) (by decide),
      hval 0 2 1 σ1 (by decide) (by decide) (by decide),
      hval 1 0 2 σ2 (by decide) (by decide) (by decide),
      hval 2 0 1 σ3 (by decide) (by decide) (by decide),
      hval 1 2 0 σ4 (by decide) (by decide) (by decide),
      hval 2 1 0 σ5 (by decide) (by decide) (by decide)]
  dsimp [p, q]
  ring

/-- For any positive semidefinite matrix `A`, `0 ≤ Re ((Tr A)^2 - Tr(A^2))`. -/
theorem e2_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    0 ≤ (A.trace ^ 2 - (A * A).trace).re := by
  let U : Matrix n n ℂ := hA.isHermitian.eigenvectorUnitary
  let ev : n → ℝ := hA.isHermitian.eigenvalues
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hspec : A = U * diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hA.isHermitian.spectral_theorem
  have htr1 : A.trace = ∑ i : n, (ev i : ℂ) := by
    rw [hspec, Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul, Matrix.trace_diagonal]
  have htr2 : (A * A).trace = ∑ i : n, ((ev i : ℂ) ^ 2) := by
    have hdiag2 : diagonal (fun i => (ev i : ℂ)) * diagonal (fun i => (ev i : ℂ)) =
        diagonal (fun i => (ev i : ℂ) ^ 2) := by
      rw [diagonal_mul_diagonal]; congr 1; ext i; ring
    have hA2 : A * A = U * diagonal (fun i => (ev i : ℂ) ^ 2) * Uᴴ := by
      rw [hspec]
      calc U * diagonal (fun i => (ev i : ℂ)) * Uᴴ * (U * diagonal (fun i => (ev i : ℂ)) * Uᴴ)
          = U * diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) * diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
            simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i => (ev i : ℂ)) * diagonal (fun i => (ev i : ℂ))) * Uᴴ := by
            rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * diagonal (fun i => (ev i : ℂ) ^ 2) * Uᴴ := by rw [hdiag2]
    rw [hA2, Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul, Matrix.trace_diagonal]
  rw [htr1, htr2]
  have hre : ((∑ i : n, (ev i : ℂ)) ^ 2 - ∑ i : n, (ev i : ℂ) ^ 2).re =
      (∑ i : n, ev i) ^ 2 - ∑ i : n, ev i ^ 2 := by
    simp only [← Complex.ofReal_sum, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_re]
  rw [hre]
  have hev : ∀ i, 0 ≤ ev i := fun i => hA.eigenvalues_nonneg i
  have hsq : (∑ i : n, ev i) ^ 2 = ∑ i : n, ∑ j : n, ev i * ev j := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  have hdiag : ∑ i : n, ev i ^ 2 = ∑ i : n, ∑ j : n, (if i = j then ev i * ev j else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsq, hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte, sub_zero]
    exact mul_nonneg (hev i) (hev j)

/-- Pure linear-algebraic lemma: if Hermitian `M` is nonnegative on `v^⊥`, then
`0 ≤ Re (‖v‖^2 ((Tr M)^2 - Tr(M^2)) - 2 (Tr M) ⟨v, M v⟩ + 2 ⟨v, M^2 v⟩)`. -/
theorem e2_perp_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hMh : M.IsHermitian)
    (v : Fin d → ℂ)
    (hperp : ∀ b : Fin d → ℂ, star v ⬝ᵥ b = 0 → 0 ≤ (star b ⬝ᵥ M.mulVec b).re) :
    0 ≤ ((star v ⬝ᵥ v) * (M.trace ^ 2 - (M * M).trace) -
      2 * M.trace * (star v ⬝ᵥ M.mulVec v) + 2 * (star v ⬝ᵥ (M * M).mulVec v)).re := by
  by_cases hv : v = 0
  · subst hv; simp
  have hnv_pos : 0 < (star v ⬝ᵥ v).re := by
    have hsum : (star v ⬝ᵥ v).re = ∑ i : Fin d, ‖v i‖ ^ 2 := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsum]
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin d, v i0 ≠ 0 := by
      by_contra h; push Not at h; exact hv (funext h)
    refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i0, Finset.mem_univ _, ?_⟩
    exact sq_pos_of_pos (norm_pos_iff.mpr hi0)
  have hnv_eq : star v ⬝ᵥ v = ((star v ⬝ᵥ v).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def,
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im, Finset.sum_const_zero]
  let nv : ℝ := (star v ⬝ᵥ v).re
  have hnv_ne : (nv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnv_pos.ne'
  let P : Matrix (Fin d) (Fin d) ℂ := (nv : ℂ)⁻¹ • vecMulVec v (star v)
  let Q : Matrix (Fin d) (Fin d) ℂ := 1 - P
  have hPh : P.IsHermitian := by
    ext i j
    simp only [P, conjTranspose_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
      Pi.star_apply, star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
      starRingEnd_self_apply]
    ring
  have hQh : Q.IsHermitian := (Matrix.isHermitian_one).sub hPh
  have hP2 : P * P = P := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Pi.star_apply]
    have hfact : ∑ k : Fin d, (nv : ℂ)⁻¹ * (v i * star (v k)) * ((nv : ℂ)⁻¹ * (v k * star (v j))) =
        (nv : ℂ)⁻¹ * (nv : ℂ)⁻¹ * (v i * star (v j)) * (star v ⬝ᵥ v) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by simp only [Pi.star_apply]; ring
    rw [hfact, hnv_eq]
    change (nv : ℂ)⁻¹ * (nv : ℂ)⁻¹ * (v i * star (v j)) * (nv : ℂ) = (nv : ℂ)⁻¹ * (v i * star (v j))
    field_simp [hnv_ne]
  have hQ2 : Q * Q = Q := by
    change (1 - P) * (1 - P) = 1 - P
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2]
    abel
  have hQperp (x : Fin d → ℂ) : star v ⬝ᵥ Q.mulVec x = 0 := by
    have hPx : P.mulVec x = ((nv : ℂ)⁻¹ * (star v ⬝ᵥ x)) • v := by
      funext i
      simp only [P, mulVec, dotProduct, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
        Pi.smul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    change star v ⬝ᵥ (1 - P).mulVec x = 0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPx, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      hnv_eq]
    change star v ⬝ᵥ x - (nv : ℂ)⁻¹ * (star v ⬝ᵥ x) * (nv : ℂ) = 0
    field_simp [hnv_ne]
    ring
  have hA_psd : (Q * M * Q).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQh.eq, hMh.eq,
        Matrix.mul_assoc]
    · intro x
      have hquad : star x ⬝ᵥ (Q * M * Q).mulVec x =
          star (Q.mulVec x) ⬝ᵥ M.mulVec (Q.mulVec x) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
        congr 1
        rw [star_mulVec, hQh.eq]
      rw [hquad]
      have hreal : (star (Q.mulVec x) ⬝ᵥ M.mulVec (Q.mulVec x)).im = 0 := by
        set w := Q.mulVec x
        have hconj : (starRingEnd ℂ) (star w ⬝ᵥ M.mulVec w) = star w ⬝ᵥ M.mulVec w := by
          simp only [dotProduct, mulVec, map_sum, map_mul, Pi.star_apply, Complex.star_def,
            starRingEnd_self_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have h := congrFun (congrFun hMh.eq i) j
          simp only [conjTranspose_apply, Complex.star_def] at h
          rw [← h]; ring
        have him := congrArg Complex.im hconj
        simp only [Complex.conj_im] at him
        linarith
      exact Complex.nonneg_iff.mpr ⟨hperp (Q.mulVec x) (hQperp x), hreal.symm⟩
  have he2 := e2_nonneg_of_posSemidef hA_psd
  -- Compute traces of `A = Q * M * Q` and `A * A`.
  have htr_PM (B : Matrix (Fin d) (Fin d) ℂ) :
      (P * B).trace = (nv : ℂ)⁻¹ * (star v ⬝ᵥ B.mulVec v) := by
    simp only [P, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have htr_PMPM : (P * M * P * M).trace = (nv : ℂ)⁻¹ ^ 2 * (star v ⬝ᵥ M.mulVec v) ^ 2 := by
    have hPMP : P * M * P = ((nv : ℂ)⁻¹ * (star v ⬝ᵥ M.mulVec v)) • P := by
      ext i j
      simp only [P, Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
        dotProduct, mulVec, Pi.star_apply]
      have hsum :
          ∑ k : Fin d, (∑ l : Fin d, (nv : ℂ)⁻¹ * (v i * star (v l)) * M l k) *
            ((nv : ℂ)⁻¹ * (v k * star (v j))) =
          (nv : ℂ)⁻¹ * (∑ l : Fin d, star (v l) * ∑ k : Fin d, M l k * v k) *
            ((nv : ℂ)⁻¹ * (v i * star (v j))) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
      exact hsum
    rw [hPMP, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr_PM M]
    ring
  have htrA : (Q * M * Q).trace = M.trace - (nv : ℂ)⁻¹ * (star v ⬝ᵥ M.mulVec v) := by
    rw [Matrix.trace_mul_cycle, hQ2]
    change ((1 - P) * M).trace = _
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htr_PM M]
  have htrA2 : (Q * M * Q * (Q * M * Q)).trace =
      (M * M).trace - 2 * (nv : ℂ)⁻¹ * (star v ⬝ᵥ (M * M).mulVec v) +
        (nv : ℂ)⁻¹ ^ 2 * (star v ⬝ᵥ M.mulVec v) ^ 2 := by
    have hrew : (Q * M * Q * (Q * M * Q)).trace = (Q * M * Q * M).trace := by
      calc (Q * M * Q * (Q * M * Q)).trace
          = ((Q * M * Q * Q * M) * Q).trace := by simp only [Matrix.mul_assoc]
        _ = (Q * (Q * M * Q * Q * M)).trace := Matrix.trace_mul_comm _ _
        _ = ((Q * Q) * M * (Q * Q) * M).trace := by simp only [Matrix.mul_assoc]
        _ = (Q * M * Q * M).trace := by rw [hQ2]
    rw [hrew]
    have hexp : Q * M * Q * M = M * M - P * (M * M) - M * P * M + P * M * P * M := by
      change (1 - P) * M * (1 - P) * M = _
      noncomm_ring
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, htr_PM (M * M), htr_PMPM]
    have hMPM : (M * P * M).trace = (P * (M * M)).trace := by
      calc (M * P * M).trace = (M * (P * M)).trace := by rw [Matrix.mul_assoc]
        _ = ((P * M) * M).trace := Matrix.trace_mul_comm _ _
        _ = (P * (M * M)).trace := by rw [Matrix.mul_assoc]
    rw [hMPM, htr_PM (M * M)]
    ring
  have hscale :
      ((nv : ℂ) * ((Q * M * Q).trace ^ 2 - (Q * M * Q * (Q * M * Q)).trace)) =
      (star v ⬝ᵥ v) * (M.trace ^ 2 - (M * M).trace) -
        2 * M.trace * (star v ⬝ᵥ M.mulVec v) + 2 * (star v ⬝ᵥ (M * M).mulVec v) := by
    rw [htrA, htrA2, hnv_eq]
    change (nv : ℂ) * _ = (nv : ℂ) * _ - _ + _
    field_simp [hnv_ne]
    ring
  rw [← hscale, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg hnv_pos.le he2

/-- Marginal trace over the second factor `Tr_B Z`. -/
noncomputable def ptrB {d : ℕ} (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun i j => ∑ b : Fin d, Z (i, b) (j, b)

/-- Marginal trace over the first factor `Tr_A Z`. -/
noncomputable def ptrA {d : ℕ} (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun i j => ∑ a : Fin d, Z (a, i) (a, j)

/-- Row/column sums along diagonal pairs vanish when `Z *ᵥ maxEntVec d = 0`. -/
theorem sum_diag_eq_zero_of_mulVec_maxEnt {d : ℕ} (hd : 0 < d)
    {Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hZh : Z.IsHermitian) (hZpsi : Z.mulVec (maxEntVec d) = 0) :
    (∀ p : Fin d × Fin d, ∑ k : Fin d, Z p (k, k) = 0) ∧
    (∀ q : Fin d × Fin d, ∑ k : Fin d, Z (k, k) q = 0) := by
  have hsqrt_ne : ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) ≠ 0 := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hsq_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
    exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hsq_pos.ne')
  have hright : ∀ p : Fin d × Fin d, ∑ k : Fin d, Z p (k, k) = 0 := by
    intro p
    have h0 := congrFun hZpsi p
    simp only [mulVec, dotProduct, maxEntVec, Fintype.sum_prod_type, Pi.zero_apply] at h0
    have hrew : ∑ a : Fin d, ∑ b : Fin d, Z p (a, b) * (if a = b then ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) else 0) =
        (∑ k : Fin d, Z p (k, k)) * ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hrew] at h0
    exact (mul_eq_zero.mp h0).resolve_right hsqrt_ne
  refine ⟨hright, fun q => ?_⟩
  have h1 := congrArg star (hright q)
  simp only [star_sum, star_zero] at h1
  convert h1 using 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have := congrFun (congrFun hZh.eq (k, k)) q
  simpa [conjTranspose_apply] using this.symm

/-- Side-A quadratic compression `M(a)_{pq} = ∑_{k,l} a_k^* a_l Z_{(k,p),(l,q)}`. -/
private def compA {d : ℕ} (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (a : Fin d → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun p q => ∑ k : Fin d, ∑ l : Fin d, star (a k) * a l * Z (k, p) (l, q)

private theorem compA_trace {d : ℕ} (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (a : Fin d → ℂ) :
    (compA Z a).trace = ∑ k : Fin d, ∑ l : Fin d, star (a k) * a l * ptrB Z k l := by
  simp only [compA, ptrB, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]

private theorem trace_ptrB {d : ℕ} (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (ptrB Z).trace = Z.trace := by
  simp only [ptrB, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]

private theorem wick_T1 {d : ℕ} (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Wick4.expect (fun s =>
      (star (star (Wick4.vec s)) ⬝ᵥ star (Wick4.vec s)) * (compA Z (Wick4.vec s)).trace ^ 2) =
      ((d : ℂ) + 2) * (Z.trace ^ 2 + (ptrB Z * ptrB Z).trace) := by
  have htrX : (ptrB Z).trace = Z.trace := trace_ptrB Z
  have hrew (s : Wick4.Sample (Fin d)) :
      (star (star (Wick4.vec s)) ⬝ᵥ star (Wick4.vec s)) * (compA Z (Wick4.vec s)).trace ^ 2 =
      ∑ m : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
        (ptrB Z k1 l1 * ptrB Z k2 l2) *
        (Wick4.vec s m * Wick4.vec s l1 * Wick4.vec s l2 *
          star (Wick4.vec s m) * star (Wick4.vec s k1) * star (Wick4.vec s k2)) := by
    rw [compA_trace, sq, dotProduct]
    simp only [Pi.star_apply, star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l1 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l2 _ => by ring
  simp_rw [hrew, Wick4.expect_sum, Wick4.expect_mul_left, wick3]
  simp_rw [mul_add, Finset.sum_add_distrib]
  simp only [true_and]
  have hs1 : ∑ _m : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
      ptrB Z k1 l1 * ptrB Z k2 l2 * (if l1 = k1 ∧ l2 = k2 then 1 else 0) =
      (d : ℂ) * Z.trace ^ 2 := by
    have h1 : ∀ k1 : Fin d,
        ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
          ptrB Z k1 l1 * ptrB Z k2 l2 * (if l1 = k1 ∧ l2 = k2 then 1 else 0) =
        ptrB Z k1 k1 * (ptrB Z).trace := fun k1 => by
      rw [Finset.sum_eq_single k1]
      · simp only [true_and, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k2 _ => ?_
        rw [Finset.sum_eq_single k2]
        · simp
        · intro l2 _ hl2; simp [hl2]
        · intro h; exact absurd (Finset.mem_univ k2) h
      · intro l1 _ hl1
        refine Finset.sum_eq_zero fun k2 _ => Finset.sum_eq_zero fun l2 _ => by simp [hl1]
      · intro h; exact absurd (Finset.mem_univ k1) h
    simp_rw [h1, ← Finset.sum_mul]
    change (∑ _m : Fin d, (ptrB Z).trace) * (ptrB Z).trace = _
    simp [htrX, sq]; ring
  have hs2 : ∑ _m : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
      ptrB Z k1 l1 * ptrB Z k2 l2 * (if l1 = k2 ∧ l2 = k1 then 1 else 0) =
      (d : ℂ) * (ptrB Z * ptrB Z).trace := by
    have h1 : ∀ k1 : Fin d,
        ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
          ptrB Z k1 l1 * ptrB Z k2 l2 * (if l1 = k2 ∧ l2 = k1 then 1 else 0) =
        ∑ l1 : Fin d, ptrB Z k1 l1 * ptrB Z l1 k1 := fun k1 => by
      refine Finset.sum_congr rfl fun l1 _ => ?_
      rw [Finset.sum_eq_single l1]
      · rw [Finset.sum_eq_single k1]
        · simp
        · intro l2 _ hl2; simp [hl2]
        · intro h; exact absurd (Finset.mem_univ k1) h
      · intro k2 _ hk2
        refine Finset.sum_eq_zero fun l2 _ => by simp [Ne.symm hk2]
      · intro h; exact absurd (Finset.mem_univ l1) h
    simp_rw [h1]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hs3 : ∑ m : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
      ptrB Z k1 l1 * ptrB Z k2 l2 * (if m = k1 ∧ l1 = m ∧ l2 = k2 then 1 else 0) = Z.trace ^ 2 := by
    have h1 : ∀ m : Fin d,
        ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
          ptrB Z k1 l1 * ptrB Z k2 l2 * (if m = k1 ∧ l1 = m ∧ l2 = k2 then 1 else 0) =
        ptrB Z m m * (ptrB Z).trace := fun m => by
      rw [Finset.sum_eq_single m]
      · rw [Finset.sum_eq_single m]
        · simp only [true_and, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k2 _ => ?_
          rw [Finset.sum_eq_single k2]
          · simp
          · intro l2 _ hl2; simp [hl2]
          · intro h; exact absurd (Finset.mem_univ k2) h
        · intro l1 _ hl1
          refine Finset.sum_eq_zero fun k2 _ => Finset.sum_eq_zero fun l2 _ => by simp [hl1]
        · intro h; exact absurd (Finset.mem_univ m) h
      · intro k1 _ hk1
        refine Finset.sum_eq_zero fun l1 _ => Finset.sum_eq_zero fun k2 _ =>
          Finset.sum_eq_zero fun l2 _ => by simp [Ne.symm hk1]
      · intro h; exact absurd (Finset.mem_univ m) h
    simp_rw [h1, ← Finset.sum_mul]
    change (ptrB Z).trace * (ptrB Z).trace = _
    rw [htrX, sq]
  have hs4 : ∑ m : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
      ptrB Z k1 l1 * ptrB Z k2 l2 * (if m = k1 ∧ l1 = k2 ∧ l2 = m then 1 else 0) =
      (ptrB Z * ptrB Z).trace := by
    have h1 : ∀ m : Fin d,
        ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
          ptrB Z k1 l1 * ptrB Z k2 l2 * (if m = k1 ∧ l1 = k2 ∧ l2 = m then 1 else 0) =
        ∑ l1 : Fin d, ptrB Z m l1 * ptrB Z l1 m := fun m => by
      rw [Finset.sum_eq_single m]
      · refine Finset.sum_congr rfl fun l1 _ => ?_
        rw [Finset.sum_eq_single l1]
        · rw [Finset.sum_eq_single m]
          · simp
          · intro l2 _ hl2; simp [hl2]
          · intro h; exact absurd (Finset.mem_univ m) h
        · intro k2 _ hk2; refine Finset.sum_eq_zero fun l2 _ => by simp [Ne.symm hk2]
        · intro h; exact absurd (Finset.mem_univ l1) h
      · intro k1 _ hk1
        refine Finset.sum_eq_zero fun l1 _ => Finset.sum_eq_zero fun k2 _ =>
          Finset.sum_eq_zero fun l2 _ => by simp [Ne.symm hk1]
      · intro h; exact absurd (Finset.mem_univ m) h
    simp_rw [h1]
    rfl
  have hs5 : ∑ m : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
      ptrB Z k1 l1 * ptrB Z k2 l2 * (if m = k2 ∧ l1 = m ∧ l2 = k1 then 1 else 0) =
      (ptrB Z * ptrB Z).trace := by
    have h1 : ∀ m : Fin d,
        ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
          ptrB Z k1 l1 * ptrB Z k2 l2 * (if m = k2 ∧ l1 = m ∧ l2 = k1 then 1 else 0) =
        ∑ k1 : Fin d, ptrB Z k1 m * ptrB Z m k1 := fun m => by
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.sum_eq_single m]
      · rw [Finset.sum_eq_single m]
        · rw [Finset.sum_eq_single k1]
          · simp
          · intro l2 _ hl2; simp [hl2]
          · intro h; exact absurd (Finset.mem_univ k1) h
        · intro k2 _ hk2; refine Finset.sum_eq_zero fun l2 _ => by simp [Ne.symm hk2]
        · intro h; exact absurd (Finset.mem_univ m) h
      · intro l1 _ hl1
        refine Finset.sum_eq_zero fun k2 _ => Finset.sum_eq_zero fun l2 _ => by simp [hl1]
      · intro h; exact absurd (Finset.mem_univ m) h
    simp_rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
  have hs6 : ∑ m : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
      ptrB Z k1 l1 * ptrB Z k2 l2 * (if m = k2 ∧ l1 = k1 ∧ l2 = m then 1 else 0) =
      Z.trace ^ 2 := by
    have h1 : ∀ m : Fin d,
        ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
          ptrB Z k1 l1 * ptrB Z k2 l2 * (if m = k2 ∧ l1 = k1 ∧ l2 = m then 1 else 0) =
        (ptrB Z).trace * ptrB Z m m := fun m => by
      simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.sum_eq_single k1]
      · rw [Finset.sum_eq_single m]
        · rw [Finset.sum_eq_single m]
          · simp
          · intro l2 _ hl2; simp [hl2]
          · intro h; exact absurd (Finset.mem_univ m) h
        · intro k2 _ hk2; refine Finset.sum_eq_zero fun l2 _ => by simp [Ne.symm hk2]
        · intro h; exact absurd (Finset.mem_univ m) h
      · intro l1 _ hl1
        refine Finset.sum_eq_zero fun k2 _ => Finset.sum_eq_zero fun l2 _ => by simp [hl1]
      · intro h; exact absurd (Finset.mem_univ k1) h
    simp_rw [h1, ← Finset.mul_sum]
    change (ptrB Z).trace * (ptrB Z).trace = _
    rw [htrX, sq]
  rw [hs1, hs2, hs3, hs4, hs5, hs6]
  ring

private theorem wick_T2 {d : ℕ} (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Wick4.expect (fun s =>
      (star (star (Wick4.vec s)) ⬝ᵥ star (Wick4.vec s)) *
        (compA Z (Wick4.vec s) * compA Z (Wick4.vec s)).trace) =
      ((d : ℂ) + 2) * ((ptrA Z * ptrA Z).trace + (Z * Z).trace) := by
  have hrew (s : Wick4.Sample (Fin d)) :
      (star (star (Wick4.vec s)) ⬝ᵥ star (Wick4.vec s)) *
        (compA Z (Wick4.vec s) * compA Z (Wick4.vec s)).trace =
      ∑ m : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
        (Z (k1, p) (l1, q) * Z (k2, q) (l2, p)) *
        (Wick4.vec s m * Wick4.vec s l1 * Wick4.vec s l2 *
          star (Wick4.vec s m) * star (Wick4.vec s k1) * star (Wick4.vec s k2)) := by
    simp only [compA, dotProduct, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Pi.star_apply,
      star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l1 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l2 _ => by ring
  simp_rw [hrew, Wick4.expect_sum, Wick4.expect_mul_left, wick3]
  simp_rw [mul_add, Finset.sum_add_distrib]
  simp only [true_and]
  have hY2_inner :
      ∑ p : Fin d, ∑ q : Fin d, ∑ k1 : Fin d, ∑ k2 : Fin d,
        Z (k1, p) (k1, q) * Z (k2, q) (k2, p) = (ptrA Z * ptrA Z).trace := by
    simp only [ptrA, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k1 _ => (Finset.mul_sum _ _ _).symm
  have hZ2_inner :
      ∑ p : Fin d, ∑ q : Fin d, ∑ k1 : Fin d, ∑ k2 : Fin d,
        Z (k1, p) (k2, q) * Z (k2, q) (k1, p) = (Z * Z).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    have hsw : ∀ k1 : Fin d,
        (∑ p : Fin d, ∑ q : Fin d, ∑ k2 : Fin d, Z (k1, p) (k2, q) * Z (k2, q) (k1, p)) =
        ∑ p : Fin d, ∑ k2 : Fin d, ∑ q : Fin d, Z (k1, p) (k2, q) * Z (k2, q) (k1, p) :=
      fun k1 => Finset.sum_congr rfl fun p _ => Finset.sum_comm
    calc ∑ p : Fin d, ∑ q : Fin d, ∑ k1 : Fin d, ∑ k2 : Fin d,
            Z (k1, p) (k2, q) * Z (k2, q) (k1, p)
        = ∑ p : Fin d, ∑ k1 : Fin d, ∑ q : Fin d, ∑ k2 : Fin d,
            Z (k1, p) (k2, q) * Z (k2, q) (k1, p) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ k1 : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ k2 : Fin d,
            Z (k1, p) (k2, q) * Z (k2, q) (k1, p) := Finset.sum_comm
      _ = ∑ k1 : Fin d, ∑ p : Fin d, ∑ k2 : Fin d, ∑ q : Fin d,
            Z (k1, p) (k2, q) * Z (k2, q) (k1, p) :=
          Finset.sum_congr rfl fun k1 _ => hsw k1
  have hs1 : ∑ _m : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d,
      ∑ k2 : Fin d, ∑ l2 : Fin d,
      Z (k1, p) (l1, q) * Z (k2, q) (l2, p) *
        (if l1 = k1 ∧ l2 = k2 then 1 else 0) = (d : ℂ) * (ptrA Z * ptrA Z).trace := by
    have h1 : ∀ p q k1 : Fin d,
        ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
          Z (k1, p) (l1, q) * Z (k2, q) (l2, p) *
            (if l1 = k1 ∧ l2 = k2 then 1 else 0) =
        ∑ k2 : Fin d, Z (k1, p) (k1, q) * Z (k2, q) (k2, p) := fun p q k1 => by
      rw [Finset.sum_eq_single k1]
      · refine Finset.sum_congr rfl fun k2 _ => ?_
        rw [Finset.sum_eq_single k2]
        · simp
        · intro l2 _ hl2; simp [hl2]
        · intro h; exact absurd (Finset.mem_univ k2) h
      · intro l1 _ hl1; refine Finset.sum_eq_zero fun k2 _ => Finset.sum_eq_zero fun l2 _ => by simp [hl1]
      · intro h; exact absurd (Finset.mem_univ k1) h
    simp_rw [h1, hY2_inner]; simp
  have hs2 : ∑ _m : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d,
      ∑ k2 : Fin d, ∑ l2 : Fin d,
      Z (k1, p) (l1, q) * Z (k2, q) (l2, p) *
        (if l1 = k2 ∧ l2 = k1 then 1 else 0) = (d : ℂ) * (Z * Z).trace := by
    have h1 : ∀ p q k1 : Fin d,
        ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
          Z (k1, p) (l1, q) * Z (k2, q) (l2, p) *
            (if l1 = k2 ∧ l2 = k1 then 1 else 0) =
        ∑ k2 : Fin d, Z (k1, p) (k2, q) * Z (k2, q) (k1, p) := fun p q k1 => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k2 _ => ?_
      rw [Finset.sum_eq_single k2]
      · rw [Finset.sum_eq_single k1]
        · simp
        · intro l2 _ hl2; simp [hl2]
        · intro h; exact absurd (Finset.mem_univ k1) h
      · intro l1 _ hl1; refine Finset.sum_eq_zero fun l2 _ => by simp [hl1]
      · intro h; exact absurd (Finset.mem_univ k2) h
    simp_rw [h1, hZ2_inner]; simp
  have hs3 : ∑ m : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d,
      ∑ k2 : Fin d, ∑ l2 : Fin d,
      Z (k1, p) (l1, q) * Z (k2, q) (l2, p) *
        (if m = k1 ∧ l1 = m ∧ l2 = k2 then 1 else 0) = (ptrA Z * ptrA Z).trace := by
    have h1 : ∀ m p q : Fin d,
        ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
          Z (k1, p) (l1, q) * Z (k2, q) (l2, p) *
            (if m = k1 ∧ l1 = m ∧ l2 = k2 then 1 else 0) =
        ∑ k2 : Fin d, Z (m, p) (m, q) * Z (k2, q) (k2, p) := fun m p q => by
      rw [Finset.sum_eq_single m]
      · rw [Finset.sum_eq_single m]
        · refine Finset.sum_congr rfl fun k2 _ => ?_
          rw [Finset.sum_eq_single k2]
          · simp
          · intro l2 _ hl2; simp [hl2]
          · intro h; exact absurd (Finset.mem_univ k2) h
        · intro l1 _ hl1; refine Finset.sum_eq_zero fun k2 _ => Finset.sum_eq_zero fun l2 _ => by simp [hl1]
        · intro h; exact absurd (Finset.mem_univ m) h
      · intro k1 _ hk1
        refine Finset.sum_eq_zero fun l1 _ => Finset.sum_eq_zero fun k2 _ =>
          Finset.sum_eq_zero fun l2 _ => by simp [Ne.symm hk1]
      · intro h; exact absurd (Finset.mem_univ m) h
    simp_rw [h1]
    rw [← hY2_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  have hs4 : ∑ m : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d,
      ∑ k2 : Fin d, ∑ l2 : Fin d,
      Z (k1, p) (l1, q) * Z (k2, q) (l2, p) *
        (if m = k1 ∧ l1 = k2 ∧ l2 = m then 1 else 0) = (Z * Z).trace := by
    have h1 : ∀ m p q : Fin d,
        ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
          Z (k1, p) (l1, q) * Z (k2, q) (l2, p) *
            (if m = k1 ∧ l1 = k2 ∧ l2 = m then 1 else 0) =
        ∑ k2 : Fin d, Z (m, p) (k2, q) * Z (k2, q) (m, p) := fun m p q => by
      rw [Finset.sum_eq_single m]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k2 _ => ?_
        rw [Finset.sum_eq_single k2]
        · rw [Finset.sum_eq_single m]
          · simp
          · intro l2 _ hl2; simp [hl2]
          · intro h; exact absurd (Finset.mem_univ m) h
        · intro l1 _ hl1; refine Finset.sum_eq_zero fun l2 _ => by simp [hl1]
        · intro h; exact absurd (Finset.mem_univ k2) h
      · intro k1 _ hk1
        refine Finset.sum_eq_zero fun l1 _ => Finset.sum_eq_zero fun k2 _ =>
          Finset.sum_eq_zero fun l2 _ => by simp [Ne.symm hk1]
      · intro h; exact absurd (Finset.mem_univ m) h
    simp_rw [h1]
    rw [← hZ2_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  have hs5 : ∑ m : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d,
      ∑ k2 : Fin d, ∑ l2 : Fin d,
      Z (k1, p) (l1, q) * Z (k2, q) (l2, p) *
        (if m = k2 ∧ l1 = m ∧ l2 = k1 then 1 else 0) = (Z * Z).trace := by
    have h1 : ∀ m p q : Fin d,
        ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
          Z (k1, p) (l1, q) * Z (k2, q) (l2, p) *
            (if m = k2 ∧ l1 = m ∧ l2 = k1 then 1 else 0) =
        ∑ k1 : Fin d, Z (k1, p) (m, q) * Z (m, q) (k1, p) := fun m p q => by
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.sum_eq_single m]
      · rw [Finset.sum_eq_single m]
        · rw [Finset.sum_eq_single k1]
          · simp
          · intro l2 _ hl2; simp [hl2]
          · intro h; exact absurd (Finset.mem_univ k1) h
        · intro k2 _ hk2; refine Finset.sum_eq_zero fun l2 _ => by simp [Ne.symm hk2]
        · intro h; exact absurd (Finset.mem_univ m) h
      · intro l1 _ hl1; refine Finset.sum_eq_zero fun k2 _ => Finset.sum_eq_zero fun l2 _ => by simp [hl1]
      · intro h; exact absurd (Finset.mem_univ m) h
    simp_rw [h1]
    rw [← hZ2_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
  have hs6 : ∑ m : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d,
      ∑ k2 : Fin d, ∑ l2 : Fin d,
      Z (k1, p) (l1, q) * Z (k2, q) (l2, p) *
        (if m = k2 ∧ l1 = k1 ∧ l2 = m then 1 else 0) = (ptrA Z * ptrA Z).trace := by
    have h1 : ∀ m p q : Fin d,
        ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
          Z (k1, p) (l1, q) * Z (k2, q) (l2, p) *
            (if m = k2 ∧ l1 = k1 ∧ l2 = m then 1 else 0) =
        ∑ k1 : Fin d, Z (k1, p) (k1, q) * Z (m, q) (m, p) := fun m p q => by
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.sum_eq_single k1]
      · rw [Finset.sum_eq_single m]
        · rw [Finset.sum_eq_single m]
          · simp
          · intro l2 _ hl2; simp [hl2]
          · intro h; exact absurd (Finset.mem_univ m) h
        · intro k2 _ hk2; refine Finset.sum_eq_zero fun l2 _ => by simp [Ne.symm hk2]
        · intro h; exact absurd (Finset.mem_univ m) h
      · intro l1 _ hl1; refine Finset.sum_eq_zero fun k2 _ => Finset.sum_eq_zero fun l2 _ => by simp [hl1]
      · intro h; exact absurd (Finset.mem_univ k1) h
    simp_rw [h1]
    rw [← hY2_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
  rw [hs1, hs2, hs3, hs4, hs5, hs6]
  ring

private theorem wick_T3 {d : ℕ} (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hdiagR : ∀ p : Fin d × Fin d, ∑ k : Fin d, Z p (k, k) = 0)
    (hdiagL : ∀ q : Fin d × Fin d, ∑ k : Fin d, Z (k, k) q = 0) :
    Wick4.expect (fun s =>
      (compA Z (Wick4.vec s)).trace *
        (star (star (Wick4.vec s)) ⬝ᵥ (compA Z (Wick4.vec s)).mulVec (star (Wick4.vec s)))) =
      Z.trace ^ 2 + (ptrB Z * ptrB Z).trace + (ptrB Z * (ptrA Z)ᵀ).trace := by
  have htrX : (ptrB Z).trace = Z.trace := trace_ptrB Z
  have hrew (s : Wick4.Sample (Fin d)) :
      (compA Z (Wick4.vec s)).trace *
        (star (star (Wick4.vec s)) ⬝ᵥ (compA Z (Wick4.vec s)).mulVec (star (Wick4.vec s))) =
      ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d, ∑ p : Fin d, ∑ q : Fin d,
        (ptrB Z k1 l1 * Z (k2, p) (l2, q)) *
        (Wick4.vec s l1 * Wick4.vec s l2 * Wick4.vec s p *
          star (Wick4.vec s k1) * star (Wick4.vec s k2) * star (Wick4.vec s q)) := by
    rw [compA_trace]
    simp only [compA, dotProduct, mulVec, Pi.star_apply, star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l1 _ => ?_
    let g (k2 l2 p q : Fin d) : ℂ :=
      ptrB Z k1 l1 * Z (k2, p) (l2, q) *
        (Wick4.vec s l1 * Wick4.vec s l2 * Wick4.vec s p *
          star (Wick4.vec s k1) * star (Wick4.vec s k2) * star (Wick4.vec s q))
    rw [Finset.mul_sum]
    have hmid :
        (∑ p : Fin d, star (Wick4.vec s k1) * Wick4.vec s l1 * ptrB Z k1 l1 *
          (Wick4.vec s p * ∑ q : Fin d,
            (∑ k2 : Fin d, ∑ l2 : Fin d,
              star (Wick4.vec s k2) * Wick4.vec s l2 * Z (k2, p) (l2, q)) *
            star (Wick4.vec s q))) =
        ∑ p : Fin d, ∑ q : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d, g k2 l2 p q := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k2 _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l2 _ => by dsimp only [g]; ring
    rw [hmid]
    calc ∑ p : Fin d, ∑ q : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d, g k2 l2 p q
        = ∑ p : Fin d, ∑ k2 : Fin d, ∑ q : Fin d, ∑ l2 : Fin d, g k2 l2 p q :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ k2 : Fin d, ∑ p : Fin d, ∑ q : Fin d, ∑ l2 : Fin d, g k2 l2 p q := Finset.sum_comm
      _ = ∑ k2 : Fin d, ∑ p : Fin d, ∑ l2 : Fin d, ∑ q : Fin d, g k2 l2 p q :=
          Finset.sum_congr rfl fun k2 _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ k2 : Fin d, ∑ l2 : Fin d, ∑ p : Fin d, ∑ q : Fin d, g k2 l2 p q :=
          Finset.sum_congr rfl fun k2 _ => Finset.sum_comm
  simp_rw [hrew, Wick4.expect_sum, Wick4.expect_mul_left, wick3]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hs1 : ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d, ∑ p : Fin d, ∑ q : Fin d,
      ptrB Z k1 l1 * Z (k2, p) (l2, q) * (if l1 = k1 ∧ l2 = k2 ∧ p = q then 1 else 0) =
      Z.trace ^ 2 := by
    have h1 : ∀ k1 : Fin d,
        ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d, ∑ p : Fin d, ∑ q : Fin d,
          ptrB Z k1 l1 * Z (k2, p) (l2, q) * (if l1 = k1 ∧ l2 = k2 ∧ p = q then 1 else 0) =
        ptrB Z k1 k1 * Z.trace := fun k1 => by
      rw [Finset.sum_eq_single k1]
      · simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k2 _ => ?_
        rw [Finset.sum_eq_single k2]
        · refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single p]
          · simp
          · intro q _ hq; simp [Ne.symm hq]
          · intro h; exact absurd (Finset.mem_univ p) h
        · intro l2 _ hl2; refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by simp [hl2]
        · intro h; exact absurd (Finset.mem_univ k2) h
      · intro l1 _ hl1
        refine Finset.sum_eq_zero fun k2 _ => Finset.sum_eq_zero fun l2 _ =>
          Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by simp [hl1]
      · intro h; exact absurd (Finset.mem_univ k1) h
    simp_rw [h1, ← Finset.sum_mul]
    change (ptrB Z).trace * Z.trace = _
    rw [htrX, sq]
  have hs2 : ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d, ∑ p : Fin d, ∑ q : Fin d,
      ptrB Z k1 l1 * Z (k2, p) (l2, q) * (if l1 = k1 ∧ l2 = q ∧ p = k2 then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun k1 _ => ?_
    rw [Finset.sum_eq_single k1]
    · refine Finset.sum_eq_zero fun k2 _ => ?_
      have hinner :
          ∑ l2 : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            ptrB Z k1 k1 * Z (k2, p) (l2, q) * (if k1 = k1 ∧ l2 = q ∧ p = k2 then 1 else 0) =
          ptrB Z k1 k1 * ∑ q : Fin d, Z (k2, k2) (q, q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single k2]
        · rw [Finset.sum_eq_single q]
          · simp
          · intro q' _ hq'; simp [Ne.symm hq']
          · intro h; exact absurd (Finset.mem_univ q) h
        · intro p _ hp; refine Finset.sum_eq_zero fun q' _ => by simp [hp]
        · intro h; exact absurd (Finset.mem_univ k2) h
      rw [hinner, hdiagR (k2, k2), mul_zero]
    · intro l1 _ hl1
      refine Finset.sum_eq_zero fun k2 _ => Finset.sum_eq_zero fun l2 _ =>
        Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by simp [hl1]
    · intro h; exact absurd (Finset.mem_univ k1) h
  have hs3 : ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d, ∑ p : Fin d, ∑ q : Fin d,
      ptrB Z k1 l1 * Z (k2, p) (l2, q) * (if l1 = k2 ∧ l2 = k1 ∧ p = q then 1 else 0) =
      (ptrB Z * ptrB Z).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    rw [Finset.sum_eq_single k2]
    · rw [Finset.sum_eq_single k1]
      · simp only [ptrB, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hq; simp [Ne.symm hq]
        · intro h; exact absurd (Finset.mem_univ p) h
      · intro l2 _ hl2; refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by simp [hl2]
      · intro h; exact absurd (Finset.mem_univ k1) h
    · intro l1 _ hl1
      refine Finset.sum_eq_zero fun l2 _ => Finset.sum_eq_zero fun p _ =>
        Finset.sum_eq_zero fun q _ => by simp [hl1]
    · intro h; exact absurd (Finset.mem_univ k2) h
  have hs4 : ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d, ∑ p : Fin d, ∑ q : Fin d,
      ptrB Z k1 l1 * Z (k2, p) (l2, q) * (if l1 = k2 ∧ l2 = q ∧ p = k1 then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun k1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k2 _ => ?_
    rw [Finset.sum_eq_single k2]
    · have hinner :
          ∑ l2 : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            ptrB Z k1 k2 * Z (k2, p) (l2, q) * (if k2 = k2 ∧ l2 = q ∧ p = k1 then 1 else 0) =
          ptrB Z k1 k2 * ∑ q : Fin d, Z (k2, k1) (q, q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single k1]
        · rw [Finset.sum_eq_single q]
          · simp
          · intro q' _ hq'; simp [Ne.symm hq']
          · intro h; exact absurd (Finset.mem_univ q) h
        · intro p _ hp; refine Finset.sum_eq_zero fun q' _ => by simp [hp]
        · intro h; exact absurd (Finset.mem_univ k1) h
      rw [hinner, hdiagR (k2, k1), mul_zero]
    · intro l1 _ hl1
      refine Finset.sum_eq_zero fun l2 _ => Finset.sum_eq_zero fun p _ =>
        Finset.sum_eq_zero fun q _ => by simp [hl1]
    · intro h; exact absurd (Finset.mem_univ k2) h
  have hs5 : ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d, ∑ p : Fin d, ∑ q : Fin d,
      ptrB Z k1 l1 * Z (k2, p) (l2, q) * (if l1 = q ∧ l2 = k1 ∧ p = k2 then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun k1 _ => Finset.sum_eq_zero fun l1 _ => ?_
    have hinner :
        ∑ k2 : Fin d, ∑ l2 : Fin d, ∑ p : Fin d, ∑ q : Fin d,
          ptrB Z k1 l1 * Z (k2, p) (l2, q) * (if l1 = q ∧ l2 = k1 ∧ p = k2 then 1 else 0) =
        ptrB Z k1 l1 * ∑ k2 : Fin d, Z (k2, k2) (k1, l1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k2 _ => ?_
      rw [Finset.sum_eq_single k1]
      · rw [Finset.sum_eq_single k2]
        · rw [Finset.sum_eq_single l1]
          · simp
          · intro q _ hq; simp [Ne.symm hq]
          · intro h; exact absurd (Finset.mem_univ l1) h
        · intro p _ hp; refine Finset.sum_eq_zero fun q _ => by simp [hp]
        · intro h; exact absurd (Finset.mem_univ k2) h
      · intro l2 _ hl2; refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by simp [hl2]
      · intro h; exact absurd (Finset.mem_univ k1) h
    rw [hinner, hdiagL (k1, l1), mul_zero]
  have hs6 : ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d, ∑ p : Fin d, ∑ q : Fin d,
      ptrB Z k1 l1 * Z (k2, p) (l2, q) * (if l1 = q ∧ l2 = k2 ∧ p = k1 then 1 else 0) =
      (ptrB Z * (ptrA Z)ᵀ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ptrA]
    refine Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun l1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k2 _ => ?_
    rw [Finset.sum_eq_single k2]
    · rw [Finset.sum_eq_single k1]
      · rw [Finset.sum_eq_single l1]
        · simp
        · intro q _ hq; simp [Ne.symm hq]
        · intro h; exact absurd (Finset.mem_univ l1) h
      · intro p _ hp; refine Finset.sum_eq_zero fun q _ => by simp [hp]
      · intro h; exact absurd (Finset.mem_univ k1) h
    · intro l2 _ hl2; refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => by simp [hl2]
    · intro h; exact absurd (Finset.mem_univ k2) h
  rw [hs1, hs2, hs3, hs4, hs5, hs6]
  ring

private theorem wick_T4 {d : ℕ} (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hdiagR : ∀ p : Fin d × Fin d, ∑ k : Fin d, Z p (k, k) = 0)
    (hdiagL : ∀ q : Fin d × Fin d, ∑ k : Fin d, Z (k, k) q = 0) :
    Wick4.expect (fun s =>
      star (star (Wick4.vec s)) ⬝ᵥ
        (compA Z (Wick4.vec s) * compA Z (Wick4.vec s)).mulVec (star (Wick4.vec s))) =
      (ptrA Z * ptrA Z).trace + (Z * Z).trace +
        (flipOp d * partialTranspose Z * partialTranspose Z).trace := by
  have hrew (s : Wick4.Sample (Fin d)) :
      star (star (Wick4.vec s)) ⬝ᵥ
        (compA Z (Wick4.vec s) * compA Z (Wick4.vec s)).mulVec (star (Wick4.vec s)) =
      ∑ p : Fin d, ∑ r : Fin d, ∑ q : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
        (Z (k1, p) (l1, r) * Z (k2, r) (l2, q)) *
        (Wick4.vec s l1 * Wick4.vec s l2 * Wick4.vec s p *
          star (Wick4.vec s k1) * star (Wick4.vec s k2) * star (Wick4.vec s q)) := by
    simp only [compA, dotProduct, mulVec, Matrix.mul_apply, Pi.star_apply, star_star]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    have hmid :
        (∑ q : Fin d, Wick4.vec s p *
          ((∑ r : Fin d,
            (∑ k1 : Fin d, ∑ l1 : Fin d,
              star (Wick4.vec s k1) * Wick4.vec s l1 * Z (k1, p) (l1, r)) *
            (∑ k2 : Fin d, ∑ l2 : Fin d,
              star (Wick4.vec s k2) * Wick4.vec s l2 * Z (k2, r) (l2, q))) *
            star (Wick4.vec s q))) =
        ∑ q : Fin d, ∑ r : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
          (Z (k1, p) (l1, r) * Z (k2, r) (l2, q)) *
          (Wick4.vec s l1 * Wick4.vec s l2 * Wick4.vec s p *
            star (Wick4.vec s k1) * star (Wick4.vec s k2) * star (Wick4.vec s q)) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l1 _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k2 _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l2 _ => by ring
    rw [hmid]
    exact Finset.sum_comm
  simp_rw [hrew, Wick4.expect_sum, Wick4.expect_mul_left, wick3]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hs1 : ∑ p : Fin d, ∑ r : Fin d, ∑ q : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d,
      ∑ k2 : Fin d, ∑ l2 : Fin d,
      Z (k1, p) (l1, r) * Z (k2, r) (l2, q) * (if l1 = k1 ∧ l2 = k2 ∧ p = q then 1 else 0) =
      (ptrA Z * ptrA Z).trace := by
    simp only [ptrA, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    rw [Finset.sum_eq_single p]
    · refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.sum_eq_single k1]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k2 _ => ?_
        rw [Finset.sum_eq_single k2]
        · simp
        · intro l2 _ hl2; simp [hl2]
        · intro h; exact absurd (Finset.mem_univ k2) h
      · intro l1 _ hl1; refine Finset.sum_eq_zero fun k2 _ => Finset.sum_eq_zero fun l2 _ => by simp [hl1]
      · intro h; exact absurd (Finset.mem_univ k1) h
    · intro q _ hq
      refine Finset.sum_eq_zero fun k1 _ => Finset.sum_eq_zero fun l1 _ =>
        Finset.sum_eq_zero fun k2 _ => Finset.sum_eq_zero fun l2 _ => by simp [Ne.symm hq]
    · intro h; exact absurd (Finset.mem_univ p) h
  have hs2 : ∑ p : Fin d, ∑ r : Fin d, ∑ q : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d,
      ∑ k2 : Fin d, ∑ l2 : Fin d,
      Z (k1, p) (l1, r) * Z (k2, r) (l2, q) * (if l1 = k1 ∧ l2 = q ∧ p = k2 then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun r _ => ?_
    have hinner :
        ∑ q : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
          Z (k1, p) (l1, r) * Z (k2, r) (l2, q) * (if l1 = k1 ∧ l2 = q ∧ p = k2 then 1 else 0) =
        (∑ k1 : Fin d, Z (k1, p) (k1, r)) * (∑ q : Fin d, Z (p, r) (q, q)) := by
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_eq_single k1]
      · rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single q]
          · simp
          · intro l2 _ hl2; simp [hl2]
          · intro h; exact absurd (Finset.mem_univ q) h
        · intro k2 _ hk2; refine Finset.sum_eq_zero fun l2 _ => by simp [Ne.symm hk2]
        · intro h; exact absurd (Finset.mem_univ p) h
      · intro l1 _ hl1; refine Finset.sum_eq_zero fun k2 _ => Finset.sum_eq_zero fun l2 _ => by simp [hl1]
      · intro h; exact absurd (Finset.mem_univ k1) h
    rw [hinner, hdiagR (p, r), mul_zero]
  have hs3 : ∑ p : Fin d, ∑ r : Fin d, ∑ q : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d,
      ∑ k2 : Fin d, ∑ l2 : Fin d,
      Z (k1, p) (l1, r) * Z (k2, r) (l2, q) * (if l1 = k2 ∧ l2 = k1 ∧ p = q then 1 else 0) =
      (Z * Z).trace := by
    have h1 : ∀ p r : Fin d,
        ∑ q : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
          Z (k1, p) (l1, r) * Z (k2, r) (l2, q) * (if l1 = k2 ∧ l2 = k1 ∧ p = q then 1 else 0) =
        ∑ k1 : Fin d, ∑ k2 : Fin d, Z (k1, p) (k2, r) * Z (k2, r) (k1, p) := fun p r => by
      rw [Finset.sum_eq_single p]
      · refine Finset.sum_congr rfl fun k1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k2 _ => ?_
        rw [Finset.sum_eq_single k2]
        · rw [Finset.sum_eq_single k1]
          · simp
          · intro l2 _ hl2; simp [hl2]
          · intro h; exact absurd (Finset.mem_univ k1) h
        · intro l1 _ hl1; refine Finset.sum_eq_zero fun l2 _ => by simp [hl1]
        · intro h; exact absurd (Finset.mem_univ k2) h
      · intro q _ hq
        refine Finset.sum_eq_zero fun k1 _ => Finset.sum_eq_zero fun l1 _ =>
          Finset.sum_eq_zero fun k2 _ => Finset.sum_eq_zero fun l2 _ => by simp [Ne.symm hq]
      · intro h; exact absurd (Finset.mem_univ p) h
    simp_rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    calc ∑ p : Fin d, ∑ r : Fin d, ∑ k1 : Fin d, ∑ k2 : Fin d,
            Z (k1, p) (k2, r) * Z (k2, r) (k1, p)
        = ∑ p : Fin d, ∑ k1 : Fin d, ∑ r : Fin d, ∑ k2 : Fin d,
            Z (k1, p) (k2, r) * Z (k2, r) (k1, p) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ k1 : Fin d, ∑ p : Fin d, ∑ r : Fin d, ∑ k2 : Fin d,
            Z (k1, p) (k2, r) * Z (k2, r) (k1, p) := Finset.sum_comm
      _ = ∑ k1 : Fin d, ∑ p : Fin d, ∑ k2 : Fin d, ∑ r : Fin d,
            Z (k1, p) (k2, r) * Z (k2, r) (k1, p) :=
          Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
  have hs4 : ∑ p : Fin d, ∑ r : Fin d, ∑ q : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d,
      ∑ k2 : Fin d, ∑ l2 : Fin d,
      Z (k1, p) (l1, r) * Z (k2, r) (l2, q) * (if l1 = k2 ∧ l2 = q ∧ p = k1 then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun r _ => ?_
    have hinner :
        ∑ q : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
          Z (k1, p) (l1, r) * Z (k2, r) (l2, q) * (if l1 = k2 ∧ l2 = q ∧ p = k1 then 1 else 0) =
        ∑ k2 : Fin d, Z (p, p) (k2, r) * ∑ q : Fin d, Z (k2, r) (q, q) := by
      have hstep : ∀ q : Fin d,
          ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
            Z (k1, p) (l1, r) * Z (k2, r) (l2, q) * (if l1 = k2 ∧ l2 = q ∧ p = k1 then 1 else 0) =
          ∑ k2 : Fin d, Z (p, p) (k2, r) * Z (k2, r) (q, q) := fun q => by
        rw [Finset.sum_eq_single p]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k2 _ => ?_
          rw [Finset.sum_eq_single k2]
          · rw [Finset.sum_eq_single q]
            · simp
            · intro l2 _ hl2; simp [hl2]
            · intro h; exact absurd (Finset.mem_univ q) h
          · intro l1 _ hl1; refine Finset.sum_eq_zero fun l2 _ => by simp [hl1]
          · intro h; exact absurd (Finset.mem_univ k2) h
        · intro k1 _ hk1
          refine Finset.sum_eq_zero fun l1 _ => Finset.sum_eq_zero fun k2 _ =>
            Finset.sum_eq_zero fun l2 _ => by simp [Ne.symm hk1]
        · intro h; exact absurd (Finset.mem_univ p) h
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k2 _ => (Finset.mul_sum _ _ _).symm
    rw [hinner]
    exact Finset.sum_eq_zero fun k2 _ => by rw [hdiagR (k2, r), mul_zero]
  have hs5 : ∑ p : Fin d, ∑ r : Fin d, ∑ q : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d,
      ∑ k2 : Fin d, ∑ l2 : Fin d,
      Z (k1, p) (l1, r) * Z (k2, r) (l2, q) * (if l1 = q ∧ l2 = k1 ∧ p = k2 then 1 else 0) =
      (flipOp d * partialTranspose Z * partialTranspose Z).trace := by
    have h1 : ∀ p r q k1 : Fin d,
        ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
          Z (k1, p) (l1, r) * Z (k2, r) (l2, q) * (if l1 = q ∧ l2 = k1 ∧ p = k2 then 1 else 0) =
        Z (k1, p) (q, r) * Z (p, r) (k1, q) := fun p r q k1 => by
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single k1]
          · simp
          · intro l2 _ hl2; simp [hl2]
          · intro h; exact absurd (Finset.mem_univ k1) h
        · intro k2 _ hk2; refine Finset.sum_eq_zero fun l2 _ => by simp [Ne.symm hk2]
        · intro h; exact absurd (Finset.mem_univ p) h
      · intro l1 _ hl1; refine Finset.sum_eq_zero fun k2 _ => Finset.sum_eq_zero fun l2 _ => by simp [hl1]
      · intro h; exact absurd (Finset.mem_univ q) h
    simp_rw [h1]
    have hRHS : (flipOp d * partialTranspose Z * partialTranspose Z).trace =
        ∑ k1 : Fin d, ∑ r : Fin d, ∑ q : Fin d, ∑ p : Fin d,
          Z (k1, p) (q, r) * Z (p, r) (k1, q) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
      have hF (a b : Fin d) :
          ∑ c : Fin d, ∑ e : Fin d,
            (∑ u : Fin d, ∑ v : Fin d, flipOp d (a, b) (u, v) * partialTranspose Z (u, v) (c, e)) *
              partialTranspose Z (c, e) (a, b) =
          ∑ c : Fin d, ∑ e : Fin d, Z (b, e) (c, a) * Z (c, b) (a, e) := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp [flipOp, partialTranspose]
          · intro v _ hv; simp [flipOp, Ne.symm hv]
          · intro h; exact absurd (Finset.mem_univ a) h
        · intro u _ hu; refine Finset.sum_eq_zero fun v _ => by simp [flipOp, Ne.symm hu]
        · intro h; exact absurd (Finset.mem_univ b) h
      simp_rw [hF]
      calc ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
              Z (b, e) (c, a) * Z (c, b) (a, e)
          = ∑ q : Fin d, ∑ p : Fin d, ∑ k1 : Fin d, ∑ r : Fin d,
              Z (k1, p) (q, r) * Z (p, r) (k1, q) :=
            Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
              Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun r _ => mul_comm _ _
        _ = ∑ q : Fin d, ∑ k1 : Fin d, ∑ p : Fin d, ∑ r : Fin d,
              Z (k1, p) (q, r) * Z (p, r) (k1, q) :=
            Finset.sum_congr rfl fun q _ => Finset.sum_comm
        _ = ∑ k1 : Fin d, ∑ q : Fin d, ∑ p : Fin d, ∑ r : Fin d,
              Z (k1, p) (q, r) * Z (p, r) (k1, q) := Finset.sum_comm
        _ = ∑ k1 : Fin d, ∑ q : Fin d, ∑ r : Fin d, ∑ p : Fin d,
              Z (k1, p) (q, r) * Z (p, r) (k1, q) :=
            Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun q _ => Finset.sum_comm
        _ = ∑ k1 : Fin d, ∑ r : Fin d, ∑ q : Fin d, ∑ p : Fin d,
              Z (k1, p) (q, r) * Z (p, r) (k1, q) :=
            Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
    rw [hRHS]
    calc ∑ p : Fin d, ∑ r : Fin d, ∑ q : Fin d, ∑ k1 : Fin d,
            Z (k1, p) (q, r) * Z (p, r) (k1, q)
        = ∑ p : Fin d, ∑ r : Fin d, ∑ k1 : Fin d, ∑ q : Fin d,
            Z (k1, p) (q, r) * Z (p, r) (k1, q) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ p : Fin d, ∑ k1 : Fin d, ∑ r : Fin d, ∑ q : Fin d,
            Z (k1, p) (q, r) * Z (p, r) (k1, q) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ k1 : Fin d, ∑ p : Fin d, ∑ r : Fin d, ∑ q : Fin d,
            Z (k1, p) (q, r) * Z (p, r) (k1, q) := Finset.sum_comm
      _ = ∑ k1 : Fin d, ∑ r : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            Z (k1, p) (q, r) * Z (p, r) (k1, q) :=
          Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
      _ = ∑ k1 : Fin d, ∑ r : Fin d, ∑ q : Fin d, ∑ p : Fin d,
            Z (k1, p) (q, r) * Z (p, r) (k1, q) :=
          Finset.sum_congr rfl fun k1 _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
  have hs6 : ∑ p : Fin d, ∑ r : Fin d, ∑ q : Fin d, ∑ k1 : Fin d, ∑ l1 : Fin d,
      ∑ k2 : Fin d, ∑ l2 : Fin d,
      Z (k1, p) (l1, r) * Z (k2, r) (l2, q) * (if l1 = q ∧ l2 = k2 ∧ p = k1 then 1 else 0) = 0 := by
    have h1 : ∀ p r q : Fin d,
        ∑ k1 : Fin d, ∑ l1 : Fin d, ∑ k2 : Fin d, ∑ l2 : Fin d,
          Z (k1, p) (l1, r) * Z (k2, r) (l2, q) * (if l1 = q ∧ l2 = k2 ∧ p = k1 then 1 else 0) =
        Z (p, p) (q, r) * ∑ k2 : Fin d, Z (k2, r) (k2, q) := fun p r q => by
      rw [Finset.sum_eq_single p]
      · rw [Finset.sum_eq_single q]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k2 _ => ?_
          rw [Finset.sum_eq_single k2]
          · simp
          · intro l2 _ hl2; simp [hl2]
          · intro h; exact absurd (Finset.mem_univ k2) h
        · intro l1 _ hl1; refine Finset.sum_eq_zero fun k2 _ => Finset.sum_eq_zero fun l2 _ => by simp [hl1]
        · intro h; exact absurd (Finset.mem_univ q) h
      · intro k1 _ hk1
        refine Finset.sum_eq_zero fun l1 _ => Finset.sum_eq_zero fun k2 _ =>
          Finset.sum_eq_zero fun l2 _ => by simp [Ne.symm hk1]
      · intro h; exact absurd (Finset.mem_univ p) h
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [← Finset.sum_mul, hdiagL (q, r), zero_mul]
  rw [hs1, hs2, hs3, hs4, hs5, hs6]
  ring

/-- Wick expectation of the compression `e_2`-positivity polynomial on side A. -/
theorem wick_compression_sideA {d : ℕ} (hd : 0 < d)
    {Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hZh : Z.IsHermitian) (hZpsi : Z.mulVec (maxEntVec d) = 0)
    (hZcond : ∀ (a b : Fin d → ℂ),
      (star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ maxEntVec d) = 0 →
      0 ≤ (star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ
            Z.mulVec (fun q => a q.1 * b q.2)).re) :
    0 ≤ ((d : ℂ) * Z.trace ^ 2 + (d : ℂ) * (ptrB Z * ptrB Z).trace -
      (d : ℂ) * (ptrA Z * ptrA Z).trace - (d : ℂ) * (Z * Z).trace -
      2 * (ptrB Z * (ptrA Z)ᵀ).trace +
      2 * (flipOp d * partialTranspose Z * partialTranspose Z).trace).re := by
  obtain ⟨hdiagR, hdiagL⟩ := sum_diag_eq_zero_of_mulVec_maxEnt hd hZh hZpsi
  have hMh (a : Fin d → ℂ) : (compA Z a).IsHermitian := by
    ext p q
    simp only [compA, conjTranspose_apply, star_sum, star_mul, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hz := congrFun (congrFun hZh.eq (k, p)) (l, q)
    simp only [conjTranspose_apply] at hz
    rw [hz]; ring
  have hMperp (a b : Fin d → ℂ) (hb : star (star a) ⬝ᵥ b = 0) :
      0 ≤ (star b ⬝ᵥ (compA Z a).mulVec b).re := by
    have horth : star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ maxEntVec d = 0 := by
      simp only [dotProduct, maxEntVec, Fintype.sum_prod_type, Pi.star_apply, star_mul]
      have hrew :
          ∑ k : Fin d, ∑ l : Fin d,
            star (b l) * star (a k) * (if k = l then ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) else 0) =
          star (star (star a) ⬝ᵥ b) * ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) := by
        simp only [dotProduct, Pi.star_apply, star_star, star_sum, star_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [hrew, hb, star_zero, zero_mul]
    have hquad : star b ⬝ᵥ (compA Z a).mulVec b =
        star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ
          Z.mulVec (fun q => a q.1 * b q.2) := by
      simp only [compA, dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, star_mul,
        Finset.sum_mul, Finset.mul_sum]
      have h1 : ∀ p : Fin d,
          (∑ q : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            star (b p) * (star (a k) * a l * Z (k, p) (l, q) * b q)) =
          ∑ k : Fin d, ∑ l : Fin d, ∑ q : Fin d,
            star (b p) * star (a k) * (Z (k, p) (l, q) * (a l * b q)) := fun p => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ => by ring
      simp_rw [h1]
      exact Finset.sum_comm
    rw [hquad]
    exact hZcond a b horth
  let Q (s : Wick4.Sample (Fin d)) : ℂ :=
    let a := Wick4.vec s
    let v := star a
    (star v ⬝ᵥ v) * ((compA Z a).trace ^ 2 - (compA Z a * compA Z a).trace) -
      2 * (compA Z a).trace * (star v ⬝ᵥ (compA Z a).mulVec v) +
      2 * (star v ⬝ᵥ (compA Z a * compA Z a).mulVec v)
  have hQ_nn : ∀ s, 0 ≤ (Q s).re := fun s =>
    e2_perp_nonneg (hMh (Wick4.vec s)) (star (Wick4.vec s)) (hMperp (Wick4.vec s))
  have hexp_nn : 0 ≤ (Wick4.expect Q).re := Wick4.expect_re_nonneg hQ_nn
  have hQ_eval : Wick4.expect Q =
      (d : ℂ) * Z.trace ^ 2 + (d : ℂ) * (ptrB Z * ptrB Z).trace -
        (d : ℂ) * (ptrA Z * ptrA Z).trace - (d : ℂ) * (Z * Z).trace -
        2 * (ptrB Z * (ptrA Z)ᵀ).trace +
        2 * (flipOp d * partialTranspose Z * partialTranspose Z).trace := by
    have hsplit : Q = fun s =>
        ((star (star (Wick4.vec s)) ⬝ᵥ star (Wick4.vec s)) * (compA Z (Wick4.vec s)).trace ^ 2 -
          (star (star (Wick4.vec s)) ⬝ᵥ star (Wick4.vec s)) *
            (compA Z (Wick4.vec s) * compA Z (Wick4.vec s)).trace) -
        2 * ((compA Z (Wick4.vec s)).trace *
          (star (star (Wick4.vec s)) ⬝ᵥ (compA Z (Wick4.vec s)).mulVec (star (Wick4.vec s)))) +
        2 * (star (star (Wick4.vec s)) ⬝ᵥ
          (compA Z (Wick4.vec s) * compA Z (Wick4.vec s)).mulVec (star (Wick4.vec s))) := by
      funext s; simp only [Q]; ring
    rw [hsplit, Wick4.expect_add, Wick4.expect_sub, Wick4.expect_sub, Wick4.expect_mul_left,
      Wick4.expect_mul_left, wick_T1, wick_T2, wick_T3 Z hdiagR hdiagL, wick_T4 Z hdiagR hdiagL]
    ring
  rw [← hQ_eval]
  exact hexp_nn

/-- Basic properties of the swap operator `flipOp d`. -/
theorem flipOp_herm (d : ℕ) : (flipOp d).IsHermitian := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [flipOp, conjTranspose_apply]
  split_ifs <;> simp_all

theorem flipOp_sq (d : ℕ) : flipOp d * flipOp d = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.mul_apply, flipOp, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp only [and_self, ↓reduceIte, one_mul, Prod.mk.injEq]
      have hcomm : (j = l ∧ i = k) ↔ (i = k ∧ j = l) := and_comm
      simp [hcomm]
    · intro v _ hv; simp [Ne.symm hv]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro u _ hu; refine Finset.sum_eq_zero fun v _ => by simp [Ne.symm hu]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem flipOp_mul_apply {d : ℕ} (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (i j k l : Fin d) :
    (flipOp d * A) (i, j) (k, l) = A (j, i) (k, l) := by
  simp only [Matrix.mul_apply, flipOp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro v _ hv; simp [Ne.symm hv]
    · intro h; exact absurd (Finset.mem_univ i) h
  · intro u _ hu; refine Finset.sum_eq_zero fun v _ => by simp [Ne.symm hu]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem mul_flipOp_apply {d : ℕ} (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (i j k l : Fin d) :
    (A * flipOp d) (i, j) (k, l) = A (i, j) (l, k) := by
  simp only [Matrix.mul_apply, flipOp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro v _ hv; simp [hv]
    · intro h; exact absurd (Finset.mem_univ k) h
  · intro u _ hu; refine Finset.sum_eq_zero fun v _ => by simp [hu]
  · intro h; exact absurd (Finset.mem_univ l) h

theorem flipOp_conj_apply {d : ℕ} (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (i j k l : Fin d) :
    (flipOp d * A * flipOp d) (i, j) (k, l) = A (j, i) (l, k) := by
  rw [mul_flipOp_apply, flipOp_mul_apply]

/-- Symmetrized master inequality (`PROOF_v40.md §4`):
`0 ≤ d δ^2 - d Re Tr(Z^2) - 2 Re Tr(X Yᵀ) + 2 Re Tr(F (Z^Γ)^2)`. -/
theorem wick_master_symm {d : ℕ} (hd : 0 < d)
    {Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hZh : Z.IsHermitian) (hZpsi : Z.mulVec (maxEntVec d) = 0)
    (hZcond : ∀ (a b : Fin d → ℂ),
      (star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ maxEntVec d) = 0 →
      0 ≤ (star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ
            Z.mulVec (fun q => a q.1 * b q.2)).re) :
    0 ≤ (d : ℝ) * (Z.trace.re) ^ 2 - (d : ℝ) * (Z * Z).trace.re -
      2 * (ptrB Z * (ptrA Z)ᵀ).trace.re +
      2 * (flipOp d * partialTranspose Z * partialTranspose Z).trace.re := by
  have hA := wick_compression_sideA hd hZh hZpsi hZcond
  let Z' := flipOp d * Z * flipOp d
  have hZ'h : Z'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (flipOp_herm d).eq,
      hZh.eq, ← Matrix.mul_assoc]
  have hFpsi : (flipOp d).mulVec (maxEntVec d) = maxEntVec d := by
    funext ⟨i, j⟩
    simp only [mulVec, dotProduct, flipOp, maxEntVec, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp [eq_comm]
      · intro v _ hv; simp [Ne.symm hv]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro u _ hu; refine Finset.sum_eq_zero fun v _ => by simp [Ne.symm hu]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hZ'psi : Z'.mulVec (maxEntVec d) = 0 := by
    change (flipOp d * Z * flipOp d).mulVec (maxEntVec d) = 0
    rw [← mulVec_mulVec, ← mulVec_mulVec, hFpsi, hZpsi, mulVec_zero]
  have hZ'cond : ∀ (a b : Fin d → ℂ),
      (star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ maxEntVec d) = 0 →
      0 ≤ (star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ
            Z'.mulVec (fun q => a q.1 * b q.2)).re := by
    intro a b horth
    have hFprod : (flipOp d).mulVec (fun q : Fin d × Fin d => a q.1 * b q.2) =
        fun q => b q.1 * a q.2 := by
      funext ⟨i, j⟩
      simp only [mulVec, dotProduct, flipOp, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro v _ hv; simp [Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro u _ hu; refine Finset.sum_eq_zero fun v _ => by simp [Ne.symm hu]
      · intro h; exact absurd (Finset.mem_univ j) h
    have horth' : star (fun q : Fin d × Fin d => b q.1 * a q.2) ⬝ᵥ maxEntVec d = 0 := by
      rw [← horth]
      simp only [dotProduct, maxEntVec, Fintype.sum_prod_type, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · subst hij; simp [mul_comm]
      · simp
    have hquad : star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ
        Z'.mulVec (fun q => a q.1 * b q.2) =
        star (fun q : Fin d × Fin d => b q.1 * a q.2) ⬝ᵥ
          Z.mulVec (fun q => b q.1 * a q.2) := by
      change star _ ⬝ᵥ (flipOp d * Z * flipOp d).mulVec _ = _
      rw [← mulVec_mulVec, ← mulVec_mulVec, hFprod, dotProduct_mulVec]
      congr 1
      rw [← hFprod, star_mulVec, (flipOp_herm d).eq]
    rw [hquad]
    exact hZcond b a horth'
  have hB := wick_compression_sideA hd hZ'h hZ'psi hZ'cond
  have htrZ' : Z'.trace = Z.trace := by
    change (flipOp d * Z * flipOp d).trace = Z.trace
    rw [Matrix.trace_mul_cycle, flipOp_sq, Matrix.one_mul]
  have htrZ'2 : (Z' * Z').trace = (Z * Z).trace := by
    have h1 : Z' * Z' = flipOp d * (Z * Z) * flipOp d := by
      change flipOp d * Z * flipOp d * (flipOp d * Z * flipOp d) = _
      calc flipOp d * Z * flipOp d * (flipOp d * Z * flipOp d)
          = flipOp d * Z * (flipOp d * flipOp d) * Z * flipOp d := by simp only [Matrix.mul_assoc]
        _ = flipOp d * (Z * Z) * flipOp d := by rw [flipOp_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_cycle, flipOp_sq, Matrix.one_mul]
  have hptrB' : ptrB Z' = ptrA Z := by
    ext i j; simp only [ptrB, ptrA, Z', flipOp_conj_apply]
  have hptrA' : ptrA Z' = ptrB Z := by
    ext i j; simp only [ptrB, ptrA, Z', flipOp_conj_apply]
  have hXY' : (ptrB Z' * (ptrA Z')ᵀ).trace = (ptrB Z * (ptrA Z)ᵀ).trace := by
    rw [hptrB', hptrA']
    have ht : (ptrA Z * (ptrB Z)ᵀ).trace = ((ptrA Z * (ptrB Z)ᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
    rw [ht, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPT' : partialTranspose Z' = flipOp d * (partialTranspose Z)ᵀ * flipOp d := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [partialTranspose, Z', flipOp_conj_apply, Matrix.transpose_apply]
  have hFPT' : (flipOp d * partialTranspose Z' * partialTranspose Z').trace =
      (flipOp d * partialTranspose Z * partialTranspose Z).trace := by
    rw [hPT']
    have h1 : flipOp d * (flipOp d * (partialTranspose Z)ᵀ * flipOp d) *
        (flipOp d * (partialTranspose Z)ᵀ * flipOp d) =
        (partialTranspose Z)ᵀ * (partialTranspose Z)ᵀ * flipOp d := by
      calc flipOp d * (flipOp d * (partialTranspose Z)ᵀ * flipOp d) *
            (flipOp d * (partialTranspose Z)ᵀ * flipOp d)
          = (flipOp d * flipOp d) * (partialTranspose Z)ᵀ * (flipOp d * flipOp d) *
              (partialTranspose Z)ᵀ * flipOp d := by simp only [Matrix.mul_assoc]
        _ = (partialTranspose Z)ᵀ * (partialTranspose Z)ᵀ * flipOp d := by
            rw [flipOp_sq, Matrix.one_mul, Matrix.mul_one]
    rw [h1]
    have htr := (Matrix.trace_transpose ((partialTranspose Z)ᵀ * (partialTranspose Z)ᵀ * flipOp d)).symm
    rw [htr, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hFT : (flipOp d)ᵀ = flipOp d := by
      ext ⟨i, j⟩ ⟨k, l⟩; simp [flipOp, Matrix.transpose_apply, and_comm, eq_comm]
    rw [hFT, Matrix.mul_assoc]
  rw [htrZ', htrZ'2, hXY', hptrB', hptrA', hFPT'] at hB
  have hsum : 0 ≤ (2 * ((d : ℂ) * Z.trace ^ 2 - (d : ℂ) * (Z * Z).trace -
      2 * (ptrB Z * (ptrA Z)ᵀ).trace +
      2 * (flipOp d * partialTranspose Z * partialTranspose Z).trace)).re := by
    have heq :
        2 * ((d : ℂ) * Z.trace ^ 2 - (d : ℂ) * (Z * Z).trace -
          2 * (ptrB Z * (ptrA Z)ᵀ).trace +
          2 * (flipOp d * partialTranspose Z * partialTranspose Z).trace) =
        ((d : ℂ) * Z.trace ^ 2 + (d : ℂ) * (ptrB Z * ptrB Z).trace -
          (d : ℂ) * (ptrA Z * ptrA Z).trace - (d : ℂ) * (Z * Z).trace -
          2 * (ptrB Z * (ptrA Z)ᵀ).trace +
          2 * (flipOp d * partialTranspose Z * partialTranspose Z).trace) +
        ((d : ℂ) * Z.trace ^ 2 + (d : ℂ) * (ptrA Z * ptrA Z).trace -
          (d : ℂ) * (ptrB Z * ptrB Z).trace - (d : ℂ) * (Z * Z).trace -
          2 * (ptrB Z * (ptrA Z)ᵀ).trace +
          2 * (flipOp d * partialTranspose Z * partialTranspose Z).trace) := by ring
    rw [heq, Complex.add_re]
    exact add_nonneg hA hB
  have hZtr_real : Z.trace = (Z.trace.re : ℂ) := by
    apply Complex.ext
    · simp
    · simp only [Complex.ofReal_im, Matrix.trace, Matrix.diag_apply, Complex.im_sum]
      exact Finset.sum_eq_zero fun p _ => by
        have h := congrFun (congrFun hZh.eq p) p
        simp only [conjTranspose_apply, Complex.star_def] at h
        have him := congrArg Complex.im h
        simp only [Complex.conj_im] at him
        linarith
  have hre :
      (2 * ((d : ℂ) * Z.trace ^ 2 - (d : ℂ) * (Z * Z).trace -
        2 * (ptrB Z * (ptrA Z)ᵀ).trace +
        2 * (flipOp d * partialTranspose Z * partialTranspose Z).trace)).re =
      2 * ((d : ℝ) * (Z.trace.re) ^ 2 - (d : ℝ) * (Z * Z).trace.re -
        2 * (ptrB Z * (ptrA Z)ᵀ).trace.re +
        2 * (flipOp d * partialTranspose Z * partialTranspose Z).trace.re) := by
    rw [hZtr_real]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_natCast, Complex.mul_re, Complex.add_re,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero]
  rw [hre] at hsum
  linarith

/-- Helper: Cauchy–Schwarz for Hermitian matrices `A, B`: `(Re Tr(A B))^2 ≤ Re Tr(A^2) * Re Tr(B^2)`. -/
theorem herm_cauchy_schwarz {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hAh : A.IsHermitian) (hBh : B.IsHermitian) :
    ((A * B).trace.re) ^ 2 ≤ (A * A).trace.re * (B * B).trace.re := by
  have hq : ∀ t : ℝ, 0 ≤ ((A + (t : ℂ) • B) * (A + (t : ℂ) • B)).trace.re := fun t => by
    have hH : (A + (t : ℂ) • B).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hAh.eq, hBh.eq,
        Complex.star_def, Complex.conj_ofReal]
    have heq : (A + (t : ℂ) • B) * (A + (t : ℂ) • B) = (A + (t : ℂ) • B)ᴴ * (A + (t : ℂ) • B) := by
      rw [hH.eq]
    rw [heq, Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp (t : ℝ) :
      ((A + (t : ℂ) • B) * (A + (t : ℂ) • B)).trace.re =
      (A * A).trace.re + 2 * t * (A * B).trace.re + t ^ 2 * (B * B).trace.re := by
    have h1 : (A + (t : ℂ) • B) * (A + (t : ℂ) • B) =
        A * A + (t : ℂ) • (A * B + B * A) + ((t ^ 2 : ℝ) : ℂ) • (B * B) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
      push_cast; rw [sq]; abel
    rw [h1, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_add, Matrix.trace_mul_comm B A, smul_eq_mul, smul_eq_mul]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    ring
  have hB2_nn : 0 ≤ (B * B).trace.re := by
    have h := hq 1
    -- Direct check for B^2 ≥ 0
    have heq : B * B = Bᴴ * B := by rw [hBh.eq]
    rw [heq, Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact Finset.sum_nonneg fun j _ => sq_nonneg _
  by_cases hB0 : (B * B).trace.re = 0
  · have hlin : ∀ t : ℝ, 0 ≤ (A * A).trace.re + 2 * t * (A * B).trace.re := fun t => by
      have h := hq t; rw [hexp, hB0, mul_zero, add_zero] at h; exact h
    have hAB0 : (A * B).trace.re = 0 := by
      by_contra hne
      let t0 := -((A * A).trace.re + 1) / (2 * (A * B).trace.re)
      have h := hlin t0
      have h2 : 2 * t0 * (A * B).trace.re = -((A * A).trace.re + 1) := by
        dsimp [t0]; field_simp [hne]
      linarith
    rw [hAB0, hB0]; norm_num
  · have hBpos : 0 < (B * B).trace.re := lt_of_le_of_ne hB2_nn (Ne.symm hB0)
    have h := hq (-(A * B).trace.re / (B * B).trace.re)
    rw [hexp] at h
    have hmul := mul_nonneg hBpos.le h
    have halg : (B * B).trace.re * ((A * A).trace.re +
        2 * (-(A * B).trace.re / (B * B).trace.re) * (A * B).trace.re +
        (-(A * B).trace.re / (B * B).trace.re) ^ 2 * (B * B).trace.re) =
        (A * A).trace.re * (B * B).trace.re - ((A * B).trace.re) ^ 2 := by
      field_simp [hBpos.ne']; ring
    linarith

/-- Involution `Z ↦ F Zᵀ F`. -/
noncomputable def invZMat {d : ℕ} (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  flipOp d * Zᵀ * flipOp d

/-- Even part `S = (Z + F Zᵀ F)/2`. -/
noncomputable def evenPart {d : ℕ} (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (2 : ℂ)⁻¹ • (Z + invZMat Z)

/-- Odd part `T = (Z - F Zᵀ F)/2`. -/
noncomputable def oddPart {d : ℕ} (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (2 : ℂ)⁻¹ • (Z - invZMat Z)

/-- Even marginal `XS = (ptrB Z + (ptrA Z)ᵀ)/2`. -/
noncomputable def margEven {d : ℕ} (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (2 : ℂ)⁻¹ • (ptrB Z + (ptrA Z)ᵀ)

/-- Odd marginal `XT = (ptrB Z - (ptrA Z)ᵀ)/2`. -/
noncomputable def margOdd {d : ℕ} (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  (2 : ℂ)⁻¹ • (ptrB Z - (ptrA Z)ᵀ)

private theorem invZMat_isHermitian {d : ℕ} {Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hZh : Z.IsHermitian) : (invZMat Z).IsHermitian := by
  have hZTh : Zᵀ.IsHermitian := by
    ext p q
    simp only [conjTranspose_apply, Matrix.transpose_apply]
    have h := congrFun (congrFun hZh.eq q) p
    simpa [conjTranspose_apply] using h
  rw [Matrix.IsHermitian, invZMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    (flipOp_herm d).eq, hZTh.eq, ← Matrix.mul_assoc]

private theorem evenPart_isHermitian {d : ℕ} {Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hZh : Z.IsHermitian) : (evenPart Z).IsHermitian := by
  rw [Matrix.IsHermitian, evenPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hZh.eq,
    (invZMat_isHermitian hZh).eq, star_inv₀, Complex.star_def, map_ofNat]

private theorem oddPart_isHermitian {d : ℕ} {Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hZh : Z.IsHermitian) : (oddPart Z).IsHermitian := by
  rw [Matrix.IsHermitian, oddPart, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hZh.eq,
    (invZMat_isHermitian hZh).eq, star_inv₀, Complex.star_def, map_ofNat]

private theorem ptrB_isHermitian {d : ℕ} {Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hZh : Z.IsHermitian) : (ptrB Z).IsHermitian := by
  ext i j
  simp only [ptrB, conjTranspose_apply, star_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := congrFun (congrFun hZh.eq (i, b)) (j, b)
  simpa [conjTranspose_apply] using h

private theorem ptrA_isHermitian {d : ℕ} {Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hZh : Z.IsHermitian) : (ptrA Z).IsHermitian := by
  ext i j
  simp only [ptrA, conjTranspose_apply, star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := congrFun (congrFun hZh.eq (a, i)) (a, j)
  simpa [conjTranspose_apply] using h

private theorem ptrAT_isHermitian {d : ℕ} {Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hZh : Z.IsHermitian) : (ptrA Z)ᵀ.IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, Matrix.transpose_apply]
  have h := congrFun (congrFun (ptrA_isHermitian hZh).eq j) i
  simpa [conjTranspose_apply] using h

private theorem margEven_isHermitian {d : ℕ} {Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hZh : Z.IsHermitian) : (margEven Z).IsHermitian := by
  rw [Matrix.IsHermitian, margEven, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    (ptrB_isHermitian hZh).eq, (ptrAT_isHermitian hZh).eq, star_inv₀, Complex.star_def, map_ofNat]

private theorem margOdd_isHermitian {d : ℕ} {Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hZh : Z.IsHermitian) : (margOdd Z).IsHermitian := by
  rw [Matrix.IsHermitian, margOdd, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    (ptrB_isHermitian hZh).eq, (ptrAT_isHermitian hZh).eq, star_inv₀, Complex.star_def, map_ofNat]

/-- Steps 1 & 2: even/odd Frobenius split and antisymmetric flip bound
`Re Tr(F (Z^Γ)^2) ≤ Re Tr(S^2) - (Re Tr Z)^2 / (d (d - 1))`. -/
private theorem invZ_even_odd_bound {d : ℕ} (hd : 3 ≤ d)
    {Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hZh : Z.IsHermitian) (hZpsi : Z.mulVec (maxEntVec d) = 0) :
    (Z * Z).trace.re = (evenPart Z * evenPart Z).trace.re + (oddPart Z * oddPart Z).trace.re ∧
    (flipOp d * partialTranspose Z * partialTranspose Z).trace.re ≤
      (evenPart Z * evenPart Z).trace.re - (Z.trace.re) ^ 2 / ((d : ℝ) * ((d : ℝ) - 1)) := by
  have hd0 : 0 < d := by omega
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set S := evenPart Z
  set T := oddPart Z
  set invZ := invZMat Z
  have hSh : S.IsHermitian := evenPart_isHermitian hZh
  have hinvZ_sq : (invZ * invZ).trace = (Z * Z).trace := by
    have h1 : invZ * invZ = flipOp d * (Zᵀ * Zᵀ) * flipOp d := by
      dsimp [invZ, invZMat]
      calc flipOp d * Zᵀ * flipOp d * (flipOp d * Zᵀ * flipOp d)
          = flipOp d * Zᵀ * (flipOp d * flipOp d) * Zᵀ * flipOp d := by simp only [Matrix.mul_assoc]
        _ = flipOp d * (Zᵀ * Zᵀ) * flipOp d := by rw [flipOp_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_cycle, flipOp_sq, Matrix.one_mul, ← Matrix.transpose_mul,
      Matrix.trace_transpose]
  have hZ_split : (Z * Z).trace.re = (S * S).trace.re + (T * T).trace.re := by
    have hsum : S * S + T * T = (2 : ℂ)⁻¹ • (Z * Z + invZ * invZ) := by
      ext p q
      simp only [S, T, evenPart, oddPart, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    have htr := congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ => M.trace) hsum
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_add, hinvZ_sq, smul_eq_mul] at htr
    have htr' : (S * S).trace + (T * T).trace = (Z * Z).trace := by rw [htr]; ring
    have := congrArg Complex.re htr'
    simpa [Complex.add_re] using this.symm
  have hS_comm : flipOp d * partialTranspose S * flipOp d = partialTranspose S := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [S, evenPart, invZMat, partialTranspose, flipOp_conj_apply, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul, Matrix.transpose_apply]
    ring
  have hT_anti : flipOp d * partialTranspose T * flipOp d = -partialTranspose T := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [T, oddPart, invZMat, partialTranspose, flipOp_conj_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul, Matrix.transpose_apply]
    ring
  have hF_ST : flipOp d * partialTranspose S = partialTranspose S * flipOp d := by
    calc flipOp d * partialTranspose S
        = flipOp d * partialTranspose S * (flipOp d * flipOp d) := by rw [flipOp_sq, Matrix.mul_one]
      _ = (flipOp d * partialTranspose S * flipOp d) * flipOp d := by simp only [Matrix.mul_assoc]
      _ = partialTranspose S * flipOp d := by rw [hS_comm]
  have hF_TT : flipOp d * partialTranspose T = -(partialTranspose T * flipOp d) := by
    calc flipOp d * partialTranspose T
        = flipOp d * partialTranspose T * (flipOp d * flipOp d) := by rw [flipOp_sq, Matrix.mul_one]
      _ = (flipOp d * partialTranspose T * flipOp d) * flipOp d := by simp only [Matrix.mul_assoc]
      _ = -(partialTranspose T * flipOp d) := by rw [hT_anti, Matrix.neg_mul]
  have hFZT_eq : (flipOp d * partialTranspose Z * partialTranspose Z).trace =
      (flipOp d * partialTranspose S * partialTranspose S).trace := by
    have hZ_ST : partialTranspose Z = partialTranspose S + partialTranspose T := by
      ext ⟨i, j⟩ ⟨k, l⟩
      simp only [S, T, evenPart, oddPart, partialTranspose, Matrix.add_apply, Matrix.smul_apply,
        Matrix.sub_apply, smul_eq_mul]
      ring
    have hcross : (flipOp d * partialTranspose S * partialTranspose T).trace = 0 := by
      have h1 : (flipOp d * partialTranspose S * partialTranspose T).trace =
          -(flipOp d * partialTranspose S * partialTranspose T).trace := by
        calc (flipOp d * partialTranspose S * partialTranspose T).trace
            = (partialTranspose S * (flipOp d * partialTranspose T)).trace := by
              rw [hF_ST, Matrix.mul_assoc]
          _ = (partialTranspose S * -(partialTranspose T * flipOp d)).trace := by rw [hF_TT]
          _ = -(partialTranspose S * partialTranspose T * flipOp d).trace := by
              rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc]
          _ = -(flipOp d * partialTranspose S * partialTranspose T).trace := by
              rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      have : (2 : ℂ) * (flipOp d * partialTranspose S * partialTranspose T).trace = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hcross2 : (flipOp d * partialTranspose T * partialTranspose S).trace = 0 := by
      have h1 : (flipOp d * partialTranspose T * partialTranspose S).trace =
          -(flipOp d * partialTranspose T * partialTranspose S).trace := by
        calc (flipOp d * partialTranspose T * partialTranspose S).trace
            = (-(partialTranspose T * flipOp d) * partialTranspose S).trace := by rw [hF_TT]
          _ = -(partialTranspose T * (flipOp d * partialTranspose S)).trace := by
              rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
          _ = -(partialTranspose T * partialTranspose S * flipOp d).trace := by
              rw [hF_ST, Matrix.mul_assoc]
          _ = -(flipOp d * partialTranspose T * partialTranspose S).trace := by
              rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      have : (2 : ℂ) * (flipOp d * partialTranspose T * partialTranspose S).trace = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    have hTT : (flipOp d * partialTranspose T * partialTranspose T).trace = 0 := by
      have h2 : (flipOp d * partialTranspose T * partialTranspose T).trace =
          -(flipOp d * partialTranspose T * partialTranspose T).trace := by
        calc (flipOp d * partialTranspose T * partialTranspose T).trace
            = (-(partialTranspose T * flipOp d) * partialTranspose T).trace := by rw [hF_TT]
          _ = -(partialTranspose T * (flipOp d * partialTranspose T)).trace := by
              rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
          _ = -(flipOp d * partialTranspose T * partialTranspose T).trace := by
              rw [Matrix.trace_mul_comm (partialTranspose T), Matrix.mul_assoc]
      have : (2 : ℂ) * (flipOp d * partialTranspose T * partialTranspose T).trace = 0 := by
        linear_combination h2
      exact (mul_eq_zero.mp this).resolve_left (by norm_num)
    rw [hZ_ST]
    have hexp : flipOp d * (partialTranspose S + partialTranspose T) *
        (partialTranspose S + partialTranspose T) =
        flipOp d * partialTranspose S * partialTranspose S +
        flipOp d * partialTranspose S * partialTranspose T +
        flipOp d * partialTranspose T * partialTranspose S +
        flipOp d * partialTranspose T * partialTranspose T := by noncomm_ring
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hcross, hcross2, hTT]
    ring
  refine ⟨hZ_split, ?_⟩
  rw [hFZT_eq]
  let Pm : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := (2 : ℂ)⁻¹ • (1 - flipOp d)
  have hPmh : Pm.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, (flipOp_herm d).eq, star_inv₀, Complex.star_def, map_ofNat]
  have hPm2 : Pm * Pm = Pm := by
    have h1 : (1 - flipOp d) * (1 - flipOp d) = (2 : ℂ) • (1 - flipOp d) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        flipOp_sq]
      ext p q; simp [smul_eq_mul]; ring
    dsimp [Pm]
    rw [Matrix.smul_mul, Matrix.mul_smul, h1]
    ext p q; simp [smul_eq_mul]
  let Am : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := Pm * partialTranspose S
  have hSpt_h : (partialTranspose S).IsHermitian := ConeDuality.partialTranspose_isHermitian hSh
  have hPm_comm : Pm * partialTranspose S = partialTranspose S * Pm := by
    dsimp [Pm]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hF_ST]
  have hAm_h : Am.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hSpt_h.eq, hPmh.eq, ← hPm_comm]
  have htrPm : Pm.trace.re = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    have htr1 : (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ).trace = (d : ℂ) * (d : ℂ) := by
      simp [Matrix.trace]
    have htrF : (flipOp d).trace = (d : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, flipOp, Fintype.sum_prod_type]
      have h1 (i : Fin d) :
          ∑ j : Fin d, (if i = j ∧ j = i then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp [h1]
    dsimp [Pm]
    rw [Matrix.trace_smul, Matrix.trace_sub, htr1, htrF, smul_eq_mul]
    have h2 : (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) := by norm_num
    rw [h2]
    simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    ring
  have htrSpt : (partialTranspose S).trace = Z.trace := by
    have h1 : (partialTranspose S).trace = S.trace := by
      simp [Matrix.trace, Matrix.diag_apply, partialTranspose]
    have h2 : invZ.trace = Z.trace := by
      dsimp [invZ, invZMat]
      rw [Matrix.trace_mul_cycle, flipOp_sq, Matrix.one_mul, Matrix.trace_transpose]
    rw [h1]; dsimp [S, evenPart]; rw [Matrix.trace_smul, Matrix.trace_add, h2, smul_eq_mul]; ring
  have htrFSpt : (flipOp d * partialTranspose S).trace = 0 := by
    obtain ⟨hdiagR, hdiagL⟩ := sum_diag_eq_zero_of_mulVec_maxEnt hd0 hZh hZpsi
    have htrF_eq : (flipOp d * partialTranspose S).trace =
        ∑ i : Fin d, ∑ j : Fin d, S (i, i) (j, j) := by
      simp only [Matrix.trace, Matrix.diag_apply, flipOp_mul_apply, partialTranspose,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    rw [htrF_eq]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hterm (j : Fin d) :
        S (i, i) (j, j) = (2 : ℂ)⁻¹ * (Z (i, i) (j, j) + Z (j, j) (i, i)) := by
      simp only [S, evenPart, invZMat, Matrix.smul_apply, Matrix.add_apply, flipOp_conj_apply,
        Matrix.transpose_apply, smul_eq_mul]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, hdiagR (i, i), hdiagL (i, i),
      add_zero, mul_zero]
  have htrAm : (Am * Pm).trace.re = Z.trace.re / 2 := by
    have h1 : Am * Pm = Am := by
      dsimp [Am]; rw [Matrix.mul_assoc, ← hPm_comm, ← Matrix.mul_assoc, hPm2]
    rw [h1]
    dsimp [Am, Pm]
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub,
      htrSpt, htrFSpt, sub_zero, smul_eq_mul]
    have h2 : (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) := by norm_num
    rw [h2]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hcs := herm_cauchy_schwarz hAm_h hPmh
  rw [hPm2, htrAm, htrPm] at hcs
  have hAm2_lb : (Z.trace.re) ^ 2 / (2 * (d : ℝ) * ((d : ℝ) - 1)) ≤ (Am * Am).trace.re := by
    have hdenom : 0 < (d : ℝ) * ((d : ℝ) - 1) := mul_pos hd_pos hdm1_pos
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hSpt_norm : (partialTranspose S * partialTranspose S).trace = (S * S).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTranspose,
      Fintype.sum_prod_type]
    calc ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
            S (a, e) (c, b) * S (c, b) (a, e)
        = ∑ a : Fin d, ∑ e : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            S (a, e) (c, b) * S (c, b) (a, e) :=
          Finset.sum_congr rfl fun a _ => by
            calc ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, S (a, e) (c, b) * S (c, b) (a, e)
                = ∑ b : Fin d, ∑ e : Fin d, ∑ c : Fin d, S (a, e) (c, b) * S (c, b) (a, e) :=
                  Finset.sum_congr rfl fun b _ => Finset.sum_comm
              _ = ∑ e : Fin d, ∑ b : Fin d, ∑ c : Fin d, S (a, e) (c, b) * S (c, b) (a, e) :=
                  Finset.sum_comm
      _ = ∑ a : Fin d, ∑ e : Fin d, ∑ c : Fin d, ∑ b : Fin d,
            S (a, e) (c, b) * S (c, b) (a, e) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => Finset.sum_comm
  have hF_rel : flipOp d * partialTranspose S * partialTranspose S =
      partialTranspose S * partialTranspose S - (2 : ℂ) • (Am * Am) := by
    have hAm2 : Am * Am = Pm * (partialTranspose S * partialTranspose S) := by
      dsimp [Am]
      calc Pm * partialTranspose S * (Pm * partialTranspose S)
          = Pm * (partialTranspose S * Pm) * partialTranspose S := by simp only [Matrix.mul_assoc]
        _ = (Pm * Pm) * (partialTranspose S * partialTranspose S) := by
            rw [← hPm_comm]; simp only [Matrix.mul_assoc]
        _ = Pm * (partialTranspose S * partialTranspose S) := by rw [hPm2]
    rw [hAm2]
    have h2 : (2 : ℂ) • (Pm * (partialTranspose S * partialTranspose S)) =
        partialTranspose S * partialTranspose S - flipOp d * partialTranspose S * partialTranspose S := by
      dsimp [Pm]
      rw [Matrix.smul_mul, smul_smul]
      have h21 : (2 : ℂ) * (2 : ℂ)⁻¹ = 1 := by norm_num
      rw [h21, one_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [h2]
    abel
  have hre := congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ => M.trace.re) hF_rel
  simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hSpt_norm, Complex.sub_re,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre
  have h2div : 2 * ((Z.trace.re) ^ 2 / (2 * (d : ℝ) * ((d : ℝ) - 1))) =
      (Z.trace.re) ^ 2 / ((d : ℝ) * ((d : ℝ) - 1)) := by
    field_simp [hd_pos.ne', hdm1_pos.ne']
  linarith

/-- Steps 3 & 4: marginal decomposition and local projection bound
`(2 / d) Re Tr(XT^2) ≤ Re Tr(T^2)`. -/
private theorem local_marginal_projection_bound {d : ℕ} (hd : 3 ≤ d)
    {Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hZh : Z.IsHermitian) :
    (ptrB Z * (ptrA Z)ᵀ).trace.re =
      (margEven Z * margEven Z).trace.re - (margOdd Z * margOdd Z).trace.re ∧
    (Z.trace.re) ^ 2 / (d : ℝ) ≤ (margEven Z * margEven Z).trace.re ∧
    (2 / (d : ℝ)) * (margOdd Z * margOdd Z).trace.re ≤ (oddPart Z * oddPart Z).trace.re := by
  have hd0 : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  set X := ptrB Z
  set Y := ptrA Z
  set XS := margEven Z
  set XT := margOdd Z
  set T := oddPart Z
  have hXSh : XS.IsHermitian := margEven_isHermitian hZh
  have hXTh : XT.IsHermitian := margOdd_isHermitian hZh
  have hTh : T.IsHermitian := oddPart_isHermitian hZh
  have htrX : X.trace = Z.trace := by
    simp [X, ptrB, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
  have htrYT : Yᵀ.trace = Z.trace := by
    rw [Matrix.trace_transpose]
    simp only [Y, ptrA, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  have htrXS : XS.trace.re = Z.trace.re := by
    have h : XS.trace = Z.trace := by
      dsimp [XS, margEven]; rw [Matrix.trace_smul, Matrix.trace_add, htrX, htrYT, smul_eq_mul]; ring
    rw [h]
  have htrXT : XT.trace = 0 := by
    dsimp [XT, margOdd]; rw [Matrix.trace_smul, Matrix.trace_sub, htrX, htrYT, sub_self, smul_zero]
  have hXYT_eq : (X * Yᵀ).trace.re = (XS * XS).trace.re - (XT * XT).trace.re := by
    have h1 : XS * XS - XT * XT = (2 : ℂ)⁻¹ • (X * Yᵀ + Yᵀ * X) := by
      ext i j
      simp only [XS, XT, margEven, margOdd, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have htr := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M.trace) h1
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_comm Yᵀ X,
      smul_eq_mul] at htr
    have htr' : (XS * XS).trace - (XT * XT).trace = (X * Yᵀ).trace := by rw [htr]; ring
    have := congrArg Complex.re htr'
    simpa [Complex.sub_re] using this.symm
  have hXS2_lb : (Z.trace.re) ^ 2 / (d : ℝ) ≤ (XS * XS).trace.re := by
    have hcs := herm_cauchy_schwarz hXSh (Matrix.isHermitian_one (n := Fin d) (α := ℂ))
    rw [Matrix.mul_one, Matrix.mul_one, htrXS] at hcs
    have htr1 : ((1 : Matrix (Fin d) (Fin d) ℂ).trace).re = (d : ℝ) := by simp [Matrix.trace]
    rw [htr1] at hcs
    rw [div_le_iff₀ hd_pos]
    linarith
  refine ⟨hXYT_eq, hXS2_lb, ?_⟩
  let L : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    (d : ℂ)⁻¹ • (XT ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) -
      (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ XTᵀ)
  have hXTTh : XTᵀ.IsHermitian := by
    ext i j; simp only [conjTranspose_apply, Matrix.transpose_apply]
    have h := congrFun (congrFun hXTh.eq j) i; simpa [conjTranspose_apply] using h
  have hLh : L.IsHermitian := by
    dsimp [L]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      conjTranspose_kronecker, conjTranspose_kronecker, hXTh.eq, hXTTh.eq,
      Matrix.conjTranspose_one, star_inv₀, Complex.star_def, map_natCast]
  have hTL_nn : 0 ≤ ((T - L) * (T - L)).trace.re := by
    have hH : (T - L).IsHermitian := hTh.sub hLh
    have heq : (T - L) * (T - L) = (T - L)ᴴ * (T - L) := by rw [hH.eq]
    rw [heq, Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun p _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    exact Finset.sum_nonneg fun q _ => sq_nonneg _
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
  have htrL2 : (L * L).trace = ((2 / (d : ℝ) : ℝ) : ℂ) * (XT * XT).trace := by
    dsimp [L]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    have hmul : (XT ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) - (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ XTᵀ) *
        (XT ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) - (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ XTᵀ) =
        (XT * XT) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) - XT ⊗ₖ XTᵀ - XT ⊗ₖ XTᵀ +
          (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (XTᵀ * XTᵀ) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, ← mul_kronecker_mul,
        ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
      simp only [Matrix.one_mul, Matrix.mul_one]
      abel
    rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_kronecker,
      Matrix.trace_kronecker, Matrix.trace_kronecker, htrXT, zero_mul, sub_zero, sub_zero,
      ← Matrix.transpose_mul, Matrix.trace_transpose]
    have htr1 : (1 : Matrix (Fin d) (Fin d) ℂ).trace = (d : ℂ) := by simp [Matrix.trace]
    rw [htr1]
    push_cast; field_simp [hd_ne]; ring
  have hptrB_T : ptrB T = XT := by
    ext i j
    simp only [T, oddPart, XT, margOdd, ptrB, ptrA, invZMat, Matrix.smul_apply, Matrix.sub_apply,
      flipOp_conj_apply, Matrix.transpose_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
  have hptrA_T : ptrA T = -XTᵀ := by
    ext i j
    simp only [T, oddPart, XT, margOdd, ptrA, ptrB, invZMat, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.neg_apply, flipOp_conj_apply, Matrix.transpose_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib]
    ring
  have htr_T_kron1 (A : Matrix (Fin d) (Fin d) ℂ) :
      (T * (A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ))).trace = (ptrB T * A).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kronecker_apply,
      Matrix.one_apply, ptrB, Fintype.sum_prod_type]
    have h1 (i j : Fin d) :
        ∑ k : Fin d, ∑ l : Fin d, T (i, j) (k, l) * (A k i * if l = j then 1 else 0) =
        ∑ k : Fin d, T (i, j) (k, j) * A k i := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl; simp [hl]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp_rw [h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
  have htr_T_1kron (B : Matrix (Fin d) (Fin d) ℂ) :
      (T * ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ B)).trace = (ptrA T * B).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kronecker_apply,
      Matrix.one_apply, ptrA, Fintype.sum_prod_type]
    have h1 (i j : Fin d) :
        ∑ k : Fin d, ∑ l : Fin d, T (i, j) (k, l) * ((if k = i then 1 else 0) * B l j) =
        ∑ l : Fin d, T (i, j) (i, l) * B l j := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => (Finset.sum_mul _ _ _).symm
  have htrTL : (T * L).trace = ((2 / (d : ℝ) : ℝ) : ℂ) * (XT * XT).trace := by
    dsimp [L]
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, htr_T_kron1,
      htr_T_1kron, hptrB_T, hptrA_T, Matrix.neg_mul, Matrix.trace_neg, sub_neg_eq_add,
      ← Matrix.transpose_mul, Matrix.trace_transpose, smul_eq_mul]
    push_cast; field_simp [hd_ne]; ring
  have hexp : ((T - L) * (T - L)).trace =
      (T * T).trace - 2 * (T * L).trace + (L * L).trace := by
    have h1 : (T - L) * (T - L) = T * T - T * L - L * T + L * L := by noncomm_ring
    rw [h1, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm L T]
    ring
  rw [hexp, htrTL, htrL2] at hTL_nn
  have hre : ((T * T).trace - 2 * (((2 / (d : ℝ) : ℝ) : ℂ) * (XT * XT).trace) +
      ((2 / (d : ℝ) : ℝ) : ℂ) * (XT * XT).trace).re =
      (T * T).trace.re - (2 / (d : ℝ)) * (XT * XT).trace.re := by
    have hsimp : (T * T).trace - 2 * (((2 / (d : ℝ) : ℝ) : ℂ) * (XT * XT).trace) +
        ((2 / (d : ℝ) : ℝ) : ℂ) * (XT * XT).trace =
        (T * T).trace - ((2 / (d : ℝ) : ℝ) : ℂ) * (XT * XT).trace := by ring
    rw [hsimp, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  rw [hre] at hTL_nn
  linarith

/-- Helper: 4-phase average on `|ii⟩ - |jj⟩` for conditionally nonnegative `Z1`. -/
private theorem phase_avg_pair_nonneg {d : ℕ}
    {Z1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hZ1cond : ∀ (a b : Fin d → ℂ),
      (star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ maxEntVec d) = 0 →
      0 ≤ (star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ
            Z1.mulVec (fun q => a q.1 * b q.2)).re)
    (i j : Fin d) (hij : i ≠ j) :
    0 ≤ (Z1 (i, i) (i, i) + Z1 (j, j) (j, j) - Z1 (i, i) (j, j) - Z1 (j, j) (i, i) +
      Z1 (i, j) (i, j) + Z1 (j, i) (j, i)).re := by
  let ph : Fin 4 → ℂ := fun k => match k with | 0 => 1 | 1 => Complex.I | 2 => -1 | 3 => -Complex.I
  have hph_unit (k : Fin 4) : ph k * star (ph k) = 1 := by
    fin_cases k <;> simp [ph]
  have hph_test (k : Fin 4) :
      0 ≤ (star (fun q : Fin d × Fin d =>
          ((if q.1 = i then (1 : ℂ) else 0) + ph k * (if q.1 = j then 1 else 0)) *
          ((if q.2 = i then (1 : ℂ) else 0) - star (ph k) * (if q.2 = j then 1 else 0))) ⬝ᵥ
        Z1.mulVec (fun q =>
          ((if q.1 = i then (1 : ℂ) else 0) + ph k * (if q.1 = j then 1 else 0)) *
          ((if q.2 = i then (1 : ℂ) else 0) - star (ph k) * (if q.2 = j then 1 else 0)))).re := by
    refine hZ1cond
      (fun r => (if r = i then 1 else 0) + ph k * (if r = j then 1 else 0))
      (fun r => (if r = i then 1 else 0) - star (ph k) * (if r = j then 1 else 0)) ?_
    simp only [dotProduct, maxEntVec, Fintype.sum_prod_type, Pi.star_apply]
    have h1 :
        ∑ r : Fin d, ∑ s : Fin d,
          star (((if r = i then (1 : ℂ) else 0) + ph k * (if r = j then 1 else 0)) *
            ((if s = i then 1 else 0) - star (ph k) * (if s = j then 1 else 0))) *
          (if r = s then ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) else 0) =
        star (1 - ph k * star (ph k)) * ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) := by
      have hdiag (r : Fin d) :
          ∑ s : Fin d,
            star (((if r = i then (1 : ℂ) else 0) + ph k * (if r = j then 1 else 0)) *
              ((if s = i then 1 else 0) - star (ph k) * (if s = j then 1 else 0))) *
            (if r = s then ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) else 0) =
          star (((if r = i then (1 : ℂ) else 0) + ph k * (if r = j then 1 else 0)) *
            ((if r = i then 1 else 0) - star (ph k) * (if r = j then 1 else 0))) *
            ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hs; simp [Ne.symm hs]
        · intro h; exact absurd (Finset.mem_univ r) h
      simp_rw [hdiag, ← Finset.sum_mul]
      congr 1
      rw [← star_sum]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hj_mem]
      have hrest : ∑ r ∈ (Finset.univ.erase i).erase j,
          ((if r = i then (1 : ℂ) else 0) + ph k * (if r = j then 1 else 0)) *
          ((if r = i then 1 else 0) - star (ph k) * (if r = j then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
        have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [hri, hrj]
      rw [hrest, add_zero]
      simp [hij, hij.symm]; ring
    rw [h1, hph_unit k, sub_self, star_zero, zero_mul]
  have hsum4 : 0 ≤ ∑ k : Fin 4,
      (star (fun q : Fin d × Fin d =>
          ((if q.1 = i then (1 : ℂ) else 0) + ph k * (if q.1 = j then 1 else 0)) *
          ((if q.2 = i then (1 : ℂ) else 0) - star (ph k) * (if q.2 = j then 1 else 0))) ⬝ᵥ
        Z1.mulVec (fun q =>
          ((if q.1 = i then (1 : ℂ) else 0) + ph k * (if q.1 = j then 1 else 0)) *
          ((if q.2 = i then (1 : ℂ) else 0) - star (ph k) * (if q.2 = j then 1 else 0)))).re :=
    Finset.sum_nonneg fun k _ => hph_test k
  have heval_vec (k : Fin 4) :
      (fun q : Fin d × Fin d =>
        ((if q.1 = i then (1 : ℂ) else 0) + ph k * (if q.1 = j then 1 else 0)) *
        ((if q.2 = i then (1 : ℂ) else 0) - star (ph k) * (if q.2 = j then 1 else 0))) =
      fun q =>
        (if q = (i, i) then (1 : ℂ) else 0) - (if q = (j, j) then 1 else 0) +
        ph k * (if q = (j, i) then 1 else 0) - star (ph k) * (if q = (i, j) then 1 else 0) := by
    have hunit := hph_unit k
    funext ⟨r, s⟩
    by_cases hri : r = i <;> by_cases hrj : r = j <;>
      by_cases hsi : s = i <;> by_cases hsj : s = j <;>
      simp_all
  have hquad_k (k : Fin 4) :
      star (fun q : Fin d × Fin d =>
          ((if q.1 = i then (1 : ℂ) else 0) + ph k * (if q.1 = j then 1 else 0)) *
          ((if q.2 = i then (1 : ℂ) else 0) - star (ph k) * (if q.2 = j then 1 else 0))) ⬝ᵥ
        Z1.mulVec (fun q =>
          ((if q.1 = i then (1 : ℂ) else 0) + ph k * (if q.1 = j then 1 else 0)) *
          ((if q.2 = i then (1 : ℂ) else 0) - star (ph k) * (if q.2 = j then 1 else 0))) =
      let w0 := fun q : Fin d × Fin d =>
        (if q = (i, i) then (1 : ℂ) else 0) - (if q = (j, j) then 1 else 0)
      let w1 := fun q : Fin d × Fin d => if q = (j, i) then (1 : ℂ) else 0
      let w2 := fun q : Fin d × Fin d => if q = (i, j) then (1 : ℂ) else 0
      (star w0 ⬝ᵥ Z1.mulVec w0) + (star w1 ⬝ᵥ Z1.mulVec w1) + (star w2 ⬝ᵥ Z1.mulVec w2) +
      ph k * ((star w0 ⬝ᵥ Z1.mulVec w1) - (star w2 ⬝ᵥ Z1.mulVec w0)) +
      star (ph k) * ((star w1 ⬝ᵥ Z1.mulVec w0) - (star w0 ⬝ᵥ Z1.mulVec w2)) -
      (ph k) ^ 2 * (star w2 ⬝ᵥ Z1.mulVec w1) -
      (star (ph k)) ^ 2 * (star w1 ⬝ᵥ Z1.mulVec w2) := by
    rw [heval_vec k]
    have hunit := hph_unit k
    dsimp only
    have hvec :
        (fun q : Fin d × Fin d =>
          (if q = (i, i) then (1 : ℂ) else 0) - (if q = (j, j) then 1 else 0) +
          ph k * (if q = (j, i) then 1 else 0) - star (ph k) * (if q = (i, j) then 1 else 0)) =
        ((fun q => (if q = (i, i) then (1 : ℂ) else 0) - (if q = (j, j) then 1 else 0)) +
          ph k • (fun q => if q = (j, i) then (1 : ℂ) else 0)) -
          star (ph k) • (fun q => if q = (i, j) then (1 : ℂ) else 0) := by
      funext q; simp
    rw [hvec, mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul, star_sub, star_add,
      star_smul, star_smul, star_star, sub_dotProduct, add_dotProduct, dotProduct_sub,
      dotProduct_add, dotProduct_sub, dotProduct_add, dotProduct_sub, dotProduct_add,
      smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul]
    simp only [smul_eq_mul]
    linear_combination
      (star (fun q : Fin d × Fin d => if q = (j, i) then (1 : ℂ) else 0) ⬝ᵥ
        Z1.mulVec (fun q => if q = (j, i) then 1 else 0)) * hunit +
      (star (fun q : Fin d × Fin d => if q = (i, j) then (1 : ℂ) else 0) ⬝ᵥ
        Z1.mulVec (fun q => if q = (i, j) then 1 else 0)) * hunit
  have hph1 : ∑ k : Fin 4, ph k = 0 := by simp [Fin.sum_univ_four, ph]
  have hph1s : ∑ k : Fin 4, star (ph k) = 0 := by rw [← star_sum, hph1, star_zero]
  have hph2 : ∑ k : Fin 4, ph k ^ 2 = 0 := by simp [Fin.sum_univ_four, ph, Complex.I_sq]
  have hph2s : ∑ k : Fin 4, star (ph k) ^ 2 = 0 := by
    have : ∑ k : Fin 4, star (ph k) ^ 2 = star (∑ k : Fin 4, ph k ^ 2) := by
      simp [star_sum, star_pow]
    rw [this, hph2, star_zero]
  have havg :
      ∑ k : Fin 4,
        star (fun q : Fin d × Fin d =>
            ((if q.1 = i then (1 : ℂ) else 0) + ph k * (if q.1 = j then 1 else 0)) *
            ((if q.2 = i then (1 : ℂ) else 0) - star (ph k) * (if q.2 = j then 1 else 0))) ⬝ᵥ
          Z1.mulVec (fun q =>
            ((if q.1 = i then (1 : ℂ) else 0) + ph k * (if q.1 = j then 1 else 0)) *
            ((if q.2 = i then (1 : ℂ) else 0) - star (ph k) * (if q.2 = j then 1 else 0))) =
      4 * (Z1 (i, i) (i, i) + Z1 (j, j) (j, j) - Z1 (i, i) (j, j) - Z1 (j, j) (i, i) +
        Z1 (i, j) (i, j) + Z1 (j, i) (j, i)) := by
    simp_rw [hquad_k]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      hph1, hph1s, hph2, hph2s, zero_mul, add_zero, sub_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have hbasis (p q : Fin d × Fin d) :
        star (fun r : Fin d × Fin d => if r = p then (1 : ℂ) else 0) ⬝ᵥ
          Z1.mulVec (fun r => if r = q then 1 else 0) = Z1 p q := by
      simp only [dotProduct, mulVec, Pi.star_apply]
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, star_one, one_mul]
        rw [Finset.sum_eq_single q]
        · simp
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_univ q) h
      · intro r _ hr; simp [hr]
      · intro h; exact absurd (Finset.mem_univ p) h
    have hw0 :
        star (fun q : Fin d × Fin d => (if q = (i, i) then (1 : ℂ) else 0) -
            (if q = (j, j) then (1 : ℂ) else 0)) ⬝ᵥ
          Z1.mulVec (fun q => (if q = (i, i) then (1 : ℂ) else 0) - (if q = (j, j) then 1 else 0)) =
        Z1 (i, i) (i, i) + Z1 (j, j) (j, j) - Z1 (i, i) (j, j) - Z1 (j, j) (i, i) := by
      have hsub : (fun q : Fin d × Fin d =>
          (if q = (i, i) then (1 : ℂ) else 0) - (if q = (j, j) then (1 : ℂ) else 0)) =
          (fun q => if q = (i, i) then (1 : ℂ) else 0) -
          (fun q => if q = (j, j) then (1 : ℂ) else 0) := rfl
      rw [hsub, mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        hbasis, hbasis, hbasis, hbasis]
      ring
    rw [hw0, hbasis (j, i) (j, i), hbasis (i, j) (i, j)]
    ring
  rw [← Complex.re_sum, havg, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero] at hsum4
  linarith

/-- Step 5: diagonalizing `margOdd Z` via `U ⊗ U*` yields
`Re Tr(XT^2) ≤ (d^2 / (2 (d - 1)^2)) (Re Tr Z)^2`. -/
private theorem xt_diag_phase_bound {d : ℕ} (hd : 3 ≤ d)
    {Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hZherm : Z.IsHermitian) (hZpsi : Z.mulVec (maxEntVec d) = 0)
    (hZcond : ∀ (a b : Fin d → ℂ),
      (star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ maxEntVec d) = 0 →
      0 ≤ (star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ
            Z.mulVec (fun q => a q.1 * b q.2)).re) :
    (margOdd Z * margOdd Z).trace.re ≤
      ((d : ℝ) ^ 2 / (2 * ((d : ℝ) - 1) ^ 2)) * (Z.trace.re) ^ 2 := by
  have hd0 : 0 < d := by omega
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set δ : ℝ := Z.trace.re
  set X := ptrB Z
  set Y := ptrA Z
  set XT := margOdd Z
  have hXTh : XT.IsHermitian := margOdd_isHermitian hZherm
  have htrXT : XT.trace = 0 := by
    have htrX : X.trace = Z.trace := by
      simp [X, ptrB, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
    have htrYT : Yᵀ.trace = Z.trace := by
      rw [Matrix.trace_transpose]
      simp only [Y, ptrA, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm
    dsimp [XT, margOdd]
    rw [Matrix.trace_smul, Matrix.trace_sub, htrX, htrYT, sub_self, smul_zero]
  let U : Matrix (Fin d) (Fin d) ℂ := hXTh.eigenvectorUnitary
  let ev : Fin d → ℝ := hXTh.eigenvalues
  let Ubar : Matrix (Fin d) (Fin d) ℂ := U.map (starRingEnd ℂ)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hXTh.eigenvectorUnitary
  have hUU' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hXTh.eigenvectorUnitary
  have hspec : XT = U * diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hXTh.spectral_theorem
  have hUbar_mul : Ubar * Ubarᴴ = 1 := by
    ext i j
    have h := congrArg (starRingEnd ℂ) (congrFun (congrFun hUU i) j)
    simp only [Ubar, Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply, Matrix.one_apply,
      map_sum, map_mul, Complex.star_def, starRingEnd_self_apply] at h ⊢
    convert h using 1; split_ifs <;> simp
  have hUbar_mul' : Ubarᴴ * Ubar = 1 := by
    ext i j
    have h := congrArg (starRingEnd ℂ) (congrFun (congrFun hUU' i) j)
    simp only [Ubar, Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply, Matrix.one_apply,
      map_sum, map_mul, Complex.star_def, starRingEnd_self_apply] at h ⊢
    convert h using 1; split_ifs <;> simp
  let V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := U ⊗ₖ Ubar
  have hVV : V * Vᴴ = 1 := by
    dsimp [V]; rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUU, hUbar_mul, one_kronecker_one]
  have hVV' : Vᴴ * V = 1 := by
    dsimp [V]; rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUU', hUbar_mul', one_kronecker_one]
  have hVpsi : V.mulVec (maxEntVec d) = maxEntVec d := by
    funext ⟨i, j⟩
    simp only [V, Ubar, mulVec, dotProduct, kronecker_apply, Matrix.map_apply, maxEntVec,
      Fintype.sum_prod_type]
    have h1 :
        ∑ k : Fin d, ∑ l : Fin d,
          U i k * (starRingEnd ℂ) (U j l) *
            (if k = l then ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) else 0) =
        ((U * Uᴴ) i j) * ((Real.sqrt (d : ℝ) : ℝ)⁻¹ : ℂ) := by
      simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [h1, hUU, Matrix.one_apply]
    split_ifs <;> simp
  let Z1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := Vᴴ * Z * V
  have hZ1h : Z1.IsHermitian := by
    dsimp [Z1]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      conjTranspose_conjTranspose, hZherm.eq, ← Matrix.mul_assoc]
  have hZ1psi : Z1.mulVec (maxEntVec d) = 0 := by
    dsimp [Z1]; rw [← mulVec_mulVec, ← mulVec_mulVec, hVpsi, hZpsi, mulVec_zero]
  have hZ1cond : ∀ (a b : Fin d → ℂ),
      (star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ maxEntVec d) = 0 →
      0 ≤ (star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ
            Z1.mulVec (fun q => a q.1 * b q.2)).re := by
    intro a b horth
    have hVprod : V.mulVec (fun q : Fin d × Fin d => a q.1 * b q.2) =
        fun q => (U.mulVec a) q.1 * (Ubar.mulVec b) q.2 := by
      funext ⟨i, j⟩
      simp only [V, mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    have horth' : star (fun q : Fin d × Fin d => (U.mulVec a) q.1 * (Ubar.mulVec b) q.2) ⬝ᵥ
        maxEntVec d = 0 := by
      rw [← hVprod, ← horth]
      have hVadj_psi : Vᴴ.mulVec (maxEntVec d) = maxEntVec d := by
        calc Vᴴ.mulVec (maxEntVec d) = Vᴴ.mulVec (V.mulVec (maxEntVec d)) := by rw [hVpsi]
          _ = (Vᴴ * V).mulVec (maxEntVec d) := mulVec_mulVec _ _ _
          _ = maxEntVec d := by rw [hVV', one_mulVec]
      rw [star_mulVec, ← dotProduct_mulVec, hVadj_psi]
    have hquad : star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ
        Z1.mulVec (fun q => a q.1 * b q.2) =
        star (fun q : Fin d × Fin d => (U.mulVec a) q.1 * (Ubar.mulVec b) q.2) ⬝ᵥ
          Z.mulVec (fun q => (U.mulVec a) q.1 * (Ubar.mulVec b) q.2) := by
      dsimp [Z1]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← hVprod]
      congr 1
      rw [star_mulVec]
    rw [hquad]
    exact hZcond (U.mulVec a) (Ubar.mulVec b) horth'
  have htrZ1 : Z1.trace.re = δ := by
    dsimp [Z1, δ]
    rw [Matrix.trace_mul_cycle, hVV, Matrix.one_mul]
  have hptrB1 : ptrB Z1 = Uᴴ * X * U := by
    ext i j
    simp only [ptrB, Z1, V, Matrix.mul_apply, conjTranspose_kronecker, kronecker_apply,
      Fintype.sum_prod_type, X]
    calc ∑ b : Fin d, ∑ p1 : Fin d, ∑ p2 : Fin d,
            (∑ r1 : Fin d, ∑ r2 : Fin d,
              (Uᴴ i r1 * Ubarᴴ b r2) * Z (r1, r2) (p1, p2)) * (U p1 j * Ubar p2 b)
        = ∑ r1 : Fin d, ∑ p1 : Fin d, Uᴴ i r1 *
            (∑ r2 : Fin d, ∑ p2 : Fin d,
              Z (r1, r2) (p1, p2) * (∑ b : Fin d, Ubar p2 b * Ubarᴴ b r2)) * U p1 j := by
          have hL :
              (∑ b : Fin d, ∑ p1 : Fin d, ∑ p2 : Fin d,
                (∑ r1 : Fin d, ∑ r2 : Fin d,
                  (Uᴴ i r1 * Ubarᴴ b r2) * Z (r1, r2) (p1, p2)) * (U p1 j * Ubar p2 b)) =
              ∑ b : Fin d, ∑ p1 : Fin d, ∑ p2 : Fin d, ∑ r1 : Fin d, ∑ r2 : Fin d,
                (Uᴴ i r1 * Ubarᴴ b r2) * Z (r1, r2) (p1, p2) * (U p1 j * Ubar p2 b) := by
            simp_rw [Finset.sum_mul]
          have hR :
              (∑ r1 : Fin d, ∑ p1 : Fin d, Uᴴ i r1 *
                (∑ r2 : Fin d, ∑ p2 : Fin d,
                  Z (r1, r2) (p1, p2) * (∑ b : Fin d, Ubar p2 b * Ubarᴴ b r2)) * U p1 j) =
              ∑ r1 : Fin d, ∑ p1 : Fin d, ∑ r2 : Fin d, ∑ p2 : Fin d, ∑ b : Fin d,
                (Uᴴ i r1 * Ubarᴴ b r2) * Z (r1, r2) (p1, p2) * (U p1 j * Ubar p2 b) := by
            refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun p1 _ => ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun p2 _ =>
              Finset.sum_congr rfl fun b _ => by ring
          rw [hL, hR]
          calc ∑ b : Fin d, ∑ p1 : Fin d, ∑ p2 : Fin d, ∑ r1 : Fin d, ∑ r2 : Fin d,
                (Uᴴ i r1 * Ubarᴴ b r2) * Z (r1, r2) (p1, p2) * (U p1 j * Ubar p2 b)
              = ∑ p1 : Fin d, ∑ b : Fin d, ∑ p2 : Fin d, ∑ r1 : Fin d, ∑ r2 : Fin d, _ :=
                Finset.sum_comm
            _ = ∑ p1 : Fin d, ∑ b : Fin d, ∑ r1 : Fin d, ∑ p2 : Fin d, ∑ r2 : Fin d, _ :=
                Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
            _ = ∑ p1 : Fin d, ∑ r1 : Fin d, ∑ b : Fin d, ∑ p2 : Fin d, ∑ r2 : Fin d, _ :=
                Finset.sum_congr rfl fun p1 _ => Finset.sum_comm
            _ = ∑ r1 : Fin d, ∑ p1 : Fin d, ∑ b : Fin d, ∑ p2 : Fin d, ∑ r2 : Fin d, _ :=
                Finset.sum_comm
            _ = ∑ r1 : Fin d, ∑ p1 : Fin d, ∑ p2 : Fin d, ∑ b : Fin d, ∑ r2 : Fin d, _ :=
                Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun p1 _ => Finset.sum_comm
            _ = ∑ r1 : Fin d, ∑ p1 : Fin d, ∑ p2 : Fin d, ∑ r2 : Fin d, ∑ b : Fin d, _ :=
                Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun p1 _ =>
                  Finset.sum_congr rfl fun p2 _ => Finset.sum_comm
            _ = ∑ r1 : Fin d, ∑ p1 : Fin d, ∑ r2 : Fin d, ∑ p2 : Fin d, ∑ b : Fin d, _ :=
                Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun p1 _ => Finset.sum_comm
      _ = ∑ r1 : Fin d, ∑ p1 : Fin d, Uᴴ i r1 * (∑ r2 : Fin d, Z (r1, r2) (p1, r2)) * U p1 j := by
          refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun p1 _ => ?_
          congr 2
          refine Finset.sum_congr rfl fun r2 _ => ?_
          have hinner (p2 : Fin d) :
              ∑ b : Fin d, Ubar p2 b * Ubarᴴ b r2 = if p2 = r2 then 1 else 0 := by
            have h := congrFun (congrFun hUbar_mul p2) r2
            simpa [Matrix.mul_apply, Matrix.one_apply] using h
          simp_rw [hinner]
          rw [Finset.sum_eq_single r2]
          · simp
          · intro p2 _ hp2; simp [hp2]
          · intro h; exact absurd (Finset.mem_univ r2) h
      _ = ∑ p1 : Fin d, (∑ r1 : Fin d, Uᴴ i r1 * (∑ r2 : Fin d, Z (r1, r2) (p1, r2))) * U p1 j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p1 _ => (Finset.sum_mul _ _ _).symm
  have hptrAT1 : (ptrA Z1)ᵀ = Uᴴ * Yᵀ * U := by
    have hptrA1 : ptrA Z1 = Ubarᴴ * Y * Ubar := by
      ext i j
      simp only [ptrA, Z1, V, Matrix.mul_apply, conjTranspose_kronecker, kronecker_apply,
        Fintype.sum_prod_type, Y]
      calc ∑ a : Fin d, ∑ p1 : Fin d, ∑ p2 : Fin d,
              (∑ r1 : Fin d, ∑ r2 : Fin d,
                (Uᴴ a r1 * Ubarᴴ i r2) * Z (r1, r2) (p1, p2)) * (U p1 a * Ubar p2 j)
          = ∑ r2 : Fin d, ∑ p2 : Fin d, Ubarᴴ i r2 *
              (∑ r1 : Fin d, ∑ p1 : Fin d,
                Z (r1, r2) (p1, p2) * (∑ a : Fin d, U p1 a * Uᴴ a r1)) * Ubar p2 j := by
            have hL :
                (∑ a : Fin d, ∑ p1 : Fin d, ∑ p2 : Fin d,
                  (∑ r1 : Fin d, ∑ r2 : Fin d,
                    (Uᴴ a r1 * Ubarᴴ i r2) * Z (r1, r2) (p1, p2)) * (U p1 a * Ubar p2 j)) =
                ∑ a : Fin d, ∑ p1 : Fin d, ∑ p2 : Fin d, ∑ r1 : Fin d, ∑ r2 : Fin d,
                  (Uᴴ a r1 * Ubarᴴ i r2) * Z (r1, r2) (p1, p2) * (U p1 a * Ubar p2 j) := by
              simp_rw [Finset.sum_mul]
            have hR :
                (∑ r2 : Fin d, ∑ p2 : Fin d, Ubarᴴ i r2 *
                  (∑ r1 : Fin d, ∑ p1 : Fin d,
                    Z (r1, r2) (p1, p2) * (∑ a : Fin d, U p1 a * Uᴴ a r1)) * Ubar p2 j) =
                ∑ r2 : Fin d, ∑ p2 : Fin d, ∑ r1 : Fin d, ∑ p1 : Fin d, ∑ a : Fin d,
                  (Uᴴ a r1 * Ubarᴴ i r2) * Z (r1, r2) (p1, p2) * (U p1 a * Ubar p2 j) := by
              refine Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun p2 _ => ?_
              simp_rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun p1 _ =>
                Finset.sum_congr rfl fun a _ => by ring
            rw [hL, hR]
            calc ∑ a : Fin d, ∑ p1 : Fin d, ∑ p2 : Fin d, ∑ r1 : Fin d, ∑ r2 : Fin d,
                  (Uᴴ a r1 * Ubarᴴ i r2) * Z (r1, r2) (p1, p2) * (U p1 a * Ubar p2 j)
                = ∑ a : Fin d, ∑ p2 : Fin d, ∑ p1 : Fin d, ∑ r1 : Fin d, ∑ r2 : Fin d, _ :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ p2 : Fin d, ∑ a : Fin d, ∑ p1 : Fin d, ∑ r1 : Fin d, ∑ r2 : Fin d, _ :=
                  Finset.sum_comm
              _ = ∑ p2 : Fin d, ∑ a : Fin d, ∑ p1 : Fin d, ∑ r2 : Fin d, ∑ r1 : Fin d, _ :=
                  Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun a _ =>
                    Finset.sum_congr rfl fun p1 _ => Finset.sum_comm
              _ = ∑ p2 : Fin d, ∑ a : Fin d, ∑ r2 : Fin d, ∑ p1 : Fin d, ∑ r1 : Fin d, _ :=
                  Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ p2 : Fin d, ∑ r2 : Fin d, ∑ a : Fin d, ∑ p1 : Fin d, ∑ r1 : Fin d, _ :=
                  Finset.sum_congr rfl fun p2 _ => Finset.sum_comm
              _ = ∑ r2 : Fin d, ∑ p2 : Fin d, ∑ a : Fin d, ∑ p1 : Fin d, ∑ r1 : Fin d, _ :=
                  Finset.sum_comm
              _ = ∑ r2 : Fin d, ∑ p2 : Fin d, ∑ a : Fin d, ∑ r1 : Fin d, ∑ p1 : Fin d, _ :=
                  Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun p2 _ =>
                    Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ r2 : Fin d, ∑ p2 : Fin d, ∑ r1 : Fin d, ∑ a : Fin d, ∑ p1 : Fin d, _ :=
                  Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun p2 _ => Finset.sum_comm
              _ = ∑ r2 : Fin d, ∑ p2 : Fin d, ∑ r1 : Fin d, ∑ p1 : Fin d, ∑ a : Fin d, _ :=
                  Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun p2 _ =>
                    Finset.sum_congr rfl fun r1 _ => Finset.sum_comm
        _ = ∑ r2 : Fin d, ∑ p2 : Fin d, Ubarᴴ i r2 * (∑ r1 : Fin d, Z (r1, r2) (r1, p2)) * Ubar p2 j := by
            refine Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun p2 _ => ?_
            congr 2
            refine Finset.sum_congr rfl fun r1 _ => ?_
            have hinner (p1 : Fin d) :
                ∑ a : Fin d, U p1 a * Uᴴ a r1 = if p1 = r1 then 1 else 0 := by
              have h := congrFun (congrFun hUU p1) r1
              simpa [Matrix.mul_apply, Matrix.one_apply] using h
            simp_rw [hinner]
            rw [Finset.sum_eq_single r1]
            · simp
            · intro p1 _ hp1; simp [hp1]
            · intro h; exact absurd (Finset.mem_univ r1) h
        _ = ∑ p2 : Fin d, (∑ r2 : Fin d, Ubarᴴ i r2 * (∑ r1 : Fin d, Z (r1, r2) (r1, p2))) * Ubar p2 j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p2 _ => (Finset.sum_mul _ _ _).symm
    rw [hptrA1, Matrix.transpose_mul, Matrix.transpose_mul]
    have h1 : Ubarᵀ = Uᴴ := by ext i j; simp [Ubar, Matrix.transpose_apply, conjTranspose_apply]
    have h2 : (Ubarᴴ)ᵀ = U := by ext i j; simp [Ubar, Matrix.transpose_apply, conjTranspose_apply]
    rw [h1, h2, Matrix.mul_assoc]
  have hdiag_ev : Uᴴ * XT * U = diagonal (fun i => (ev i : ℂ)) := by
    calc Uᴴ * XT * U = (Uᴴ * U) * diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) := by
          rw [hspec]; simp only [Matrix.mul_assoc]
      _ = diagonal (fun i => (ev i : ℂ)) := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
  have htrXT2 : (XT * XT).trace.re = ∑ i : Fin d, ev i ^ 2 := by
    have hdiag2 : diagonal (fun i => (ev i : ℂ)) * diagonal (fun i => (ev i : ℂ)) =
        diagonal (fun i => (ev i : ℂ) ^ 2) := by
      rw [diagonal_mul_diagonal]; congr 1; ext i; ring
    have h1 : (XT * XT).trace = ∑ i : Fin d, (ev i : ℂ) ^ 2 := by
      have h2 : XT * XT = U * diagonal (fun i => (ev i : ℂ) ^ 2) * Uᴴ := by
        rw [hspec]
        calc U * diagonal (fun i => (ev i : ℂ)) * Uᴴ * (U * diagonal (fun i => (ev i : ℂ)) * Uᴴ)
            = U * diagonal (fun i => (ev i : ℂ)) * (Uᴴ * U) * diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
              simp only [Matrix.mul_assoc]
          _ = U * (diagonal (fun i => (ev i : ℂ)) * diagonal (fun i => (ev i : ℂ))) * Uᴴ := by
              rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = U * diagonal (fun i => (ev i : ℂ) ^ 2) * Uᴴ := by rw [hdiag2]
      rw [h2, Matrix.trace_mul_cycle, hUU', Matrix.one_mul, Matrix.trace_diagonal]
    rw [h1]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hsum_ev : ∑ i : Fin d, ev i = 0 := by
    have h1 : (Uᴴ * XT * U).trace = 0 := by
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, htrXT]
    rw [hdiag_ev, Matrix.trace_diagonal] at h1
    have := congrArg Complex.re h1
    simpa only [← Complex.ofReal_sum, Complex.ofReal_re, Complex.zero_re] using this
  let z : Fin d → Fin d → ℝ := fun i j => (Z1 (i, j) (i, j)).re
  have hz_nn : ∀ i j : Fin d, i ≠ j → 0 ≤ z i j := by
    intro i j hij
    let ei : Fin d → ℂ := fun k => if k = i then 1 else 0
    let ej : Fin d → ℂ := fun k => if k = j then 1 else 0
    have horth : star (fun q : Fin d × Fin d => ei q.1 * ej q.2) ⬝ᵥ maxEntVec d = 0 := by
      simp only [dotProduct, maxEntVec, Fintype.sum_prod_type, ei, ej, Pi.star_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp [hij]
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hq := hZ1cond ei ej horth
    have hval : star (fun q : Fin d × Fin d => ei q.1 * ej q.2) ⬝ᵥ
        Z1.mulVec (fun q => ei q.1 * ej q.2) = Z1 (i, j) (i, j) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, ei, ej, Pi.star_apply]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, mul_one, star_one, one_mul]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single j]
            · simp
            · intro l _ hl; simp [hl]
            · intro h; exact absurd (Finset.mem_univ j) h
          · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [hk]
          · intro h; exact absurd (Finset.mem_univ i) h
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hval] at hq
    exact hq
  let b : ℝ := ∑ i : Fin d, ∑ j : Fin d, (if i = j then (0 : ℝ) else z i j)
  have hb_nn : 0 ≤ b := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]; exact hz_nn i j hij
  have hev_eq (i : Fin d) :
      2 * ev i = (∑ j : Fin d, (if i = j then (0 : ℝ) else z i j)) -
        (∑ j : Fin d, (if j = i then (0 : ℝ) else z j i)) := by
    have hmat : (2 : ℂ)⁻¹ • (ptrB Z1 - (ptrA Z1)ᵀ) = diagonal (fun k => (ev k : ℂ)) := by
      rw [hptrB1, hptrAT1]
      have h1 : (2 : ℂ)⁻¹ • (Uᴴ * X * U - Uᴴ * Yᵀ * U) = Uᴴ * XT * U := by
        dsimp [XT, margOdd]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
      rw [h1, hdiag_ev]
    have hent := congrArg Complex.re (congrFun (congrFun hmat i) i)
    have h2 : (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) := by norm_num
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, diagonal_apply_eq,
      ptrB, ptrA, smul_eq_mul, h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.re_sum, zero_mul, sub_zero] at hent
    have hdiff : (∑ j : Fin d, z i j) - (∑ j : Fin d, z j i) =
        (∑ j : Fin d, (if i = j then (0 : ℝ) else z i j)) -
          (∑ j : Fin d, (if j = i then (0 : ℝ) else z j i)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    dsimp [z] at hdiff
    linarith
  have hL1_le : ∑ i : Fin d, |ev i| ≤ b := by
    have h2 : ∑ i : Fin d, |2 * ev i| ≤ 2 * b := by
      have hle (i : Fin d) :
          |2 * ev i| ≤ (∑ j : Fin d, (if i = j then (0 : ℝ) else z i j)) +
            (∑ j : Fin d, (if j = i then (0 : ℝ) else z j i)) := by
        rw [hev_eq i]
        have h1 : 0 ≤ ∑ j : Fin d, (if i = j then (0 : ℝ) else z i j) :=
          Finset.sum_nonneg fun j _ => by
            by_cases hij : i = j
            · simp [hij]
            · simp only [hij, ↓reduceIte]; exact hz_nn i j hij
        have h2' : 0 ≤ ∑ j : Fin d, (if j = i then (0 : ℝ) else z j i) :=
          Finset.sum_nonneg fun j _ => by
            by_cases hji : j = i
            · simp [hji]
            · simp only [hji, ↓reduceIte]; exact hz_nn j i hji
        rw [abs_le]; constructor <;> linarith
      calc ∑ i : Fin d, |2 * ev i|
          ≤ ∑ i : Fin d, ((∑ j : Fin d, (if i = j then (0 : ℝ) else z i j)) +
              (∑ j : Fin d, (if j = i then (0 : ℝ) else z j i))) :=
            Finset.sum_le_sum fun i _ => hle i
        _ = b + ∑ i : Fin d, ∑ j : Fin d, (if j = i then (0 : ℝ) else z j i) := by
            rw [Finset.sum_add_distrib]
        _ = 2 * b := by
            rw [Finset.sum_comm]; dsimp [b]; ring
    have hpull : ∑ i : Fin d, |2 * ev i| = 2 * ∑ i : Fin d, |ev i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hL2_le : ∑ i : Fin d, ev i ^ 2 ≤ b ^ 2 / 2 := by
    let pos (i : Fin d) : ℝ := max (ev i) 0
    let neg (i : Fin d) : ℝ := max (-ev i) 0
    have hP_eq_N : ∑ i : Fin d, pos i = ∑ i : Fin d, neg i := by
      have hdiff : ∑ i : Fin d, (pos i - neg i) = ∑ i : Fin d, ev i :=
        Finset.sum_congr rfl fun i _ => by
          dsimp [pos, neg]
          rcases le_total 0 (ev i) with h | h
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      rw [Finset.sum_sub_distrib, hsum_ev] at hdiff
      linarith
    have hPN_sum : ∑ i : Fin d, pos i + ∑ i : Fin d, neg i = ∑ i : Fin d, |ev i| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        dsimp [pos, neg]
        rcases le_total 0 (ev i) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
        · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    have hP_le : ∑ i : Fin d, pos i ≤ b / 2 := by linarith
    have hN_le : ∑ i : Fin d, neg i ≤ b / 2 := by linarith
    have hsq_le (f : Fin d → ℝ) (hf : ∀ i, 0 ≤ f i) :
        ∑ i : Fin d, f i ^ 2 ≤ (∑ i : Fin d, f i) ^ 2 := by
      have h1 : (∑ i : Fin d, f i) ^ 2 = ∑ i : Fin d, ∑ j : Fin d, f i * f j := by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [h1]
      refine Finset.sum_le_sum fun i _ => ?_
      have hle := Finset.single_le_sum (f := fun j => f i * f j)
        (fun j _ => mul_nonneg (hf i) (hf j)) (Finset.mem_univ i)
      simpa [sq] using hle
    have hsplit : ∑ i : Fin d, ev i ^ 2 = ∑ i : Fin d, pos i ^ 2 + ∑ i : Fin d, neg i ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by
        dsimp [pos, neg]
        rcases le_total 0 (ev i) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hP_nn : 0 ≤ ∑ i : Fin d, pos i := Finset.sum_nonneg fun i _ => le_max_right _ _
    have hN_nn : 0 ≤ ∑ i : Fin d, neg i := Finset.sum_nonneg fun i _ => le_max_right _ _
    have hP2 : ∑ i : Fin d, pos i ^ 2 ≤ (b / 2) ^ 2 :=
      (hsq_le pos (fun i => le_max_right _ _)).trans (by nlinarith)
    have hN2 : ∑ i : Fin d, neg i ^ 2 ≤ (b / 2) ^ 2 :=
      (hsq_le neg (fun i => le_max_right _ _)).trans (by nlinarith)
    linarith
  have hb_le : ((d : ℝ) - 1) * b ≤ (d : ℝ) * δ := by
    have htot : 0 ≤ ∑ i : Fin d, ∑ j : Fin d,
        (if i = j then (0 : ℝ) else
          (Z1 (i, i) (i, i) + Z1 (j, j) (j, j) - Z1 (i, i) (j, j) - Z1 (j, j) (i, i) +
            Z1 (i, j) (i, j) + Z1 (j, i) (j, i)).re) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte]; exact phase_avg_pair_nonneg hZ1cond i j hij
    obtain ⟨hdiag1R, hdiag1L⟩ := sum_diag_eq_zero_of_mulVec_maxEnt hd0 hZ1h hZ1psi
    have hdiag_sum : ∑ i : Fin d, z i i = δ - b := by
      have htot_tr : ∑ i : Fin d, ∑ j : Fin d, z i j = δ := by
        rw [← htrZ1]
        simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Fintype.sum_prod_type, z]
      have hsplit : ∑ i : Fin d, ∑ j : Fin d, z i j = (∑ i : Fin d, z i i) + b := by
        dsimp [b]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp [hji]
      linarith
    have heval_tot :
        ∑ i : Fin d, ∑ j : Fin d,
          (if i = j then (0 : ℝ) else
            (Z1 (i, i) (i, i) + Z1 (j, j) (j, j) - Z1 (i, i) (j, j) - Z1 (j, j) (i, i) +
              Z1 (i, j) (i, j) + Z1 (j, i) (j, i)).re) =
        2 * (d : ℝ) * (δ - b) + 2 * b := by
      have hsplit (i j : Fin d) :
          (if i = j then (0 : ℝ) else
            (Z1 (i, i) (i, i) + Z1 (j, j) (j, j) - Z1 (i, i) (j, j) - Z1 (j, j) (i, i) +
              Z1 (i, j) (i, j) + Z1 (j, i) (j, i)).re) =
          (z i i + z j j - (Z1 (i, i) (j, j)).re - (Z1 (j, j) (i, i)).re) +
            (if i = j then (0 : ℝ) else z i j) + (if i = j then (0 : ℝ) else z j i) := by
        by_cases hij : i = j
        · subst hij; simp [z]
        · simp only [hij, ↓reduceIte, Complex.add_re, Complex.sub_re, z]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hsum1 : ∑ i : Fin d, ∑ _j : Fin d, z i i = (d : ℝ) * (δ - b) := by
        simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hdiag_sum]
      have hsum2 : ∑ _i : Fin d, ∑ j : Fin d, z j j = (d : ℝ) * (δ - b) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdiag_sum]
      have hsum3 : ∑ i : Fin d, ∑ j : Fin d, (Z1 (i, i) (j, j)).re = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Complex.re_sum, hdiag1R (i, i), Complex.zero_re]
      have hsum4 : ∑ i : Fin d, ∑ j : Fin d, (Z1 (j, j) (i, i)).re = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Complex.re_sum, hdiag1L (i, i), Complex.zero_re]
      have hsum_ji : ∑ i : Fin d, ∑ j : Fin d, (if i = j then (0 : ℝ) else z j i) = b := by
        dsimp [b]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hsum1, hsum2, hsum3, hsum4, hsum_ji]
      dsimp [b]; ring
    rw [heval_tot] at htot
    linarith
  have hδ_nn : 0 ≤ δ := by nlinarith
  rw [htrXT2]
  have hb_sq : b ^ 2 ≤ ((d : ℝ) * δ / ((d : ℝ) - 1)) ^ 2 := by
    have h1 : b ≤ (d : ℝ) * δ / ((d : ℝ) - 1) := by
      rw [le_div_iff₀ hdm1_pos]; linarith
    nlinarith
  calc ∑ i : Fin d, ev i ^ 2 ≤ b ^ 2 / 2 := hL2_le
    _ ≤ ((d : ℝ) * δ / ((d : ℝ) - 1)) ^ 2 / 2 := by linarith
    _ = ((d : ℝ) ^ 2 / (2 * ((d : ℝ) - 1) ^ 2)) * δ ^ 2 := by
        field_simp [hdm1_pos.ne']

/-- Theorem 7 (`conditional_purity_max_entangled_square`):
`Re Tr(Z^2) ≤ ((d + 1)/(d - 1) + d/(d - 1)^2) (Re Tr Z)^2` for all `d ≥ 3`. -/
theorem conditional_purity_max_entangled_square_proof
    (d : ℕ) (hd : 3 ≤ d)
    (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hZherm : Z.IsHermitian) (hZpsi : Z.mulVec (maxEntVec d) = 0)
    (hZcond : ∀ (a b : Fin d → ℂ),
      (star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ maxEntVec d) = 0 →
      0 ≤ (star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ
            Z.mulVec (fun q => a q.1 * b q.2)).re) :
    (Z * Z).trace.re ≤
      (((d : ℝ) + 1) / ((d : ℝ) - 1) + (d : ℝ) / ((d : ℝ) - 1) ^ 2) * (Z.trace.re) ^ 2 := by
  have hd0 : 0 < d := by omega
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hdm1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hdm2_pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hmaster := wick_master_symm hd0 hZherm hZpsi hZcond
  obtain ⟨hZ_split, hFS2_le⟩ := invZ_even_odd_bound hd hZherm hZpsi
  obtain ⟨hXYT_eq, hXS2_lb, hT2_lb⟩ := local_marginal_projection_bound hd hZherm
  have hXT2_ub := xt_diag_phase_bound hd hZherm hZpsi hZcond
  set δ : ℝ := Z.trace.re
  have hcomb : ((d : ℝ) - 2) * (Z * Z).trace.re ≤
      ((d : ℝ) - 2 / ((d : ℝ) - 1)) * δ ^ 2 +
        (2 * ((d : ℝ) - 2) / (d : ℝ)) * (margOdd Z * margOdd Z).trace.re := by
    have hcoeff : (d : ℝ) * δ ^ 2 - 2 * (δ ^ 2 / (d : ℝ)) - 2 * (δ ^ 2 / ((d : ℝ) * ((d : ℝ) - 1))) =
        ((d : ℝ) - 2 / ((d : ℝ) - 1)) * δ ^ 2 := by
      field_simp [hd_pos.ne', hdm1_pos.ne']; ring
    have hTdiff : 2 * ((margOdd Z * margOdd Z).trace.re - (oddPart Z * oddPart Z).trace.re) ≤
        (2 * ((d : ℝ) - 2) / (d : ℝ)) * (margOdd Z * margOdd Z).trace.re := by
      have : (2 * ((d : ℝ) - 2) / (d : ℝ)) * (margOdd Z * margOdd Z).trace.re =
          2 * (margOdd Z * margOdd Z).trace.re -
            2 * ((2 / (d : ℝ)) * (margOdd Z * margOdd Z).trace.re) := by
        field_simp [hd_pos.ne']
      linarith
    linarith
  have hfinal : ((d : ℝ) - 2) * (Z * Z).trace.re ≤
      ((d : ℝ) - 2) * (((d : ℝ) + 1) / ((d : ℝ) - 1) + (d : ℝ) / ((d : ℝ) - 1) ^ 2) * δ ^ 2 := by
    have hcoef_pos : 0 ≤ 2 * ((d : ℝ) - 2) / (d : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hXT2_ub hcoef_pos
    have halg :
        ((d : ℝ) - 2 / ((d : ℝ) - 1)) * δ ^ 2 +
          (2 * ((d : ℝ) - 2) / (d : ℝ)) * (((d : ℝ) ^ 2 / (2 * ((d : ℝ) - 1) ^ 2)) * δ ^ 2) =
        ((d : ℝ) - 2) * (((d : ℝ) + 1) / ((d : ℝ) - 1) + (d : ℝ) / ((d : ℝ) - 1) ^ 2) * δ ^ 2 := by
      field_simp [hd_pos.ne', hdm1_pos.ne']; ring
    linarith
  nlinarith

end OpenQuantumProblem15.CondPuritySquare
end
