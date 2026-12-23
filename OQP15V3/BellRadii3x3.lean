module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.BellAffine3x3

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix

namespace OpenQuantumProblem15

namespace Bell3

/-! ### APPT Spectral Inequalities `L(p) ≥ 0` and `C(t)(p) ≥ 0` for `3 × 3` Bell-Diagonal States -/

/-- Any permutation of an orthonormal basis in `ℂ^9` is implemented by a unitary matrix sending
`weylBellVec3` to an explicit orthonormal family `v : Fin 9 → (Fin 3 × Fin 3 → ℂ)`. -/
theorem appt_orthonormal_pairing
    {p : Fin 3 × Fin 3 → ℝ} (hAPPT : IsAbsolutelyPPT (bellDiagOp3 p))
    (e : Fin 9 ≃ Fin 3 × Fin 3)
    (v : Fin 9 → (Fin 3 × Fin 3 → ℂ))
    (hv : ∀ i j : Fin 9, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (φ : Fin 3 × Fin 3 → ℂ) :
    0 ≤ ∑ k : Fin 9, p (e k) *
      (star (v k) ⬝ᵥ (partialTranspose (vecMulVec φ (star φ))).mulVec (v k)).re := by
  -- Build the unitary `U = ∑ k, |v k⟩⟨B_{e k}|`
  let U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
    ∑ k : Fin 9, vecMulVec (v k) (star (weylBellVec3 (e k).1 (e k).2))
  have hU_mul_bell (k : Fin 9) :
      U.mulVec (weylBellVec3 (e k).1 (e k).2) = v k := by
    funext q
    simp only [U, Matrix.sum_mulVec, Finset.sum_apply]
    rw [Finset.sum_eq_single k]
    · simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, mul_assoc, ← Finset.mul_sum]
      have h1 : ∑ r, star (weylBellVec3 (e k).1 (e k).2 r) * weylBellVec3 (e k).1 (e k).2 r = 1 :=
        by simpa [dotProduct] using weylBellVec3_orthonormal (e k).1 (e k).2 (e k).1 (e k).2
      rw [h1, mul_one]
    · intro j _ hj
      simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, mul_assoc, ← Finset.mul_sum]
      have h0 : ∑ r, star (weylBellVec3 (e j).1 (e j).2 r) * weylBellVec3 (e k).1 (e k).2 r = 0 := by
        have hne : e j ≠ e k := fun h => hj (e.injective h)
        have h := weylBellVec3_orthonormal (e j).1 (e j).2 (e k).1 (e k).2
        simp only [Prod.mk.eta, hne, ↓reduceIte] at h
        exact h
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hU_star_U : Uᴴ * U = 1 := by
    have h1 : Uᴴ * U = ∑ k : Fin 9, weylBellProj3 (e k).1 (e k).2 := by
      have hexp : Uᴴ * U = ∑ j : Fin 9, ∑ k : Fin 9,
          (vecMulVec (v j) (star (weylBellVec3 (e j).1 (e j).2)))ᴴ *
            vecMulVec (v k) (star (weylBellVec3 (e k).1 (e k).2)) := by
        simp only [U, conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum]
        exact Finset.sum_comm
      rw [hexp]
      ext a b
      simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, vecMulVec_apply,
        Pi.star_apply, star_mul, star_star, weylBellProj3]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · have hdot : ∑ x, (weylBellVec3 (e j).1 (e j).2 a * star (v j x)) *
            (v j x * star (weylBellVec3 (e j).1 (e j).2 b)) =
            (star (v j) ⬝ᵥ v j) * (weylBellVec3 (e j).1 (e j).2 a *
              star (weylBellVec3 (e j).1 (e j).2 b)) := by
          simp only [dotProduct, Pi.star_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hdot, hv j j]; simp
      · intro k _ hk
        have hdot : ∑ x, (weylBellVec3 (e j).1 (e j).2 a * star (v j x)) *
            (v k x * star (weylBellVec3 (e k).1 (e k).2 b)) =
            (star (v j) ⬝ᵥ v k) * (weylBellVec3 (e j).1 (e j).2 a *
              star (weylBellVec3 (e k).1 (e k).2 b)) := by
          simp only [dotProduct, Pi.star_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hdot, hv j k]; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [h1]
    have hsum : ∑ k : Fin 9, weylBellProj3 (e k).1 (e k).2 =
        ∑ q : Fin 3 × Fin 3, weylBellProj3 q.1 q.2 :=
      Equiv.sum_comp e (fun q => weylBellProj3 q.1 q.2)
    rw [hsum, Fintype.sum_prod_type, weylBellProj3_sum_eq_one]
  have hUmem : U ∈ unitaryGroup (Fin 3 × Fin 3) ℂ := mem_unitaryGroup_iff'.mpr hU_star_U
  have hPPT : (partialTranspose (U * bellDiagOp3 p * star U)).PosSemidef := hAPPT U hUmem
  have hquad := (Complex.nonneg_iff.mp (hPPT.dotProduct_mulVec_nonneg φ)).1
  have hconj : U * bellDiagOp3 p * star U =
      ∑ k : Fin 9, (p (e k) : ℂ) • vecMulVec (v k) (star (v k)) := by
    unfold bellDiagOp3
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e (fun q => (p q : ℂ) • weylBellProj3 q.1 q.2)]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    ext a b
    have h1 : (U * weylBellProj3 (e k).1 (e k).2 * star U) a b =
        (U.mulVec (weylBellVec3 (e k).1 (e k).2) a) *
          star (U.mulVec (weylBellVec3 (e k).1 (e k).2) b) := by
      simp only [weylBellProj3, Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct,
        Matrix.star_eq_conjTranspose, conjTranspose_apply, Pi.star_apply, star_sum, star_mul]
      rw [Finset.sum_mul]
      conv_lhs => arg 2; ext y; rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [h1, hU_mul_bell k]
    rfl
  have htrace_gen (X : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
      star φ ⬝ᵥ (partialTranspose X).mulVec φ =
        (X * partialTranspose (vecMulVec φ (star φ))).trace := by
    simp only [dotProduct, mulVec, Pi.star_apply, partialTranspose, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, vecMulVec_apply, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => arg 2; ext l; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  rw [htrace_gen, hconj, Matrix.sum_mul, trace_sum, Complex.re_sum] at hquad
  refine le_trans hquad (le_of_eq ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  congr 1
  rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- Explicit 9-vector orthonormal basis diagonalizing `(|φ⟩⟨φ|)^Γ` for any diagonal Schmidt vector
`φ = a |00⟩ + b |11⟩ + c |22⟩`. -/
noncomputable def schmidtPTBasis : Fin 9 → (Fin 3 × Fin 3 → ℂ) :=
  let s2 : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  ![fun p => if p = (0, 1) then s2 else if p = (1, 0) then -s2 else 0,
    fun p => if p = (0, 2) then s2 else if p = (2, 0) then -s2 else 0,
    fun p => if p = (1, 2) then s2 else if p = (2, 1) then -s2 else 0,
    fun p => if p = (1, 2) then s2 else if p = (2, 1) then s2 else 0,
    fun p => if p = (1, 1) then 1 else 0,
    fun p => if p = (2, 2) then 1 else 0,
    fun p => if p = (0, 1) then s2 else if p = (1, 0) then s2 else 0,
    fun p => if p = (0, 2) then s2 else if p = (2, 0) then s2 else 0,
    fun p => if p = (0, 0) then 1 else 0]

theorem schmidtPTBasis_orthonormal (i j : Fin 9) :
    star (schmidtPTBasis i) ⬝ᵥ schmidtPTBasis j = if i = j then 1 else 0 := by
  have hsq2 := inv_sqrt2_mul_self
  fin_cases i <;> fin_cases j <;>
    simp [schmidtPTBasis, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, hsq2] <;>
    norm_num

/-- Diagonal Schmidt vector `φ(a, b, c) = a |00⟩ + b |11⟩ + c |22⟩`. -/
noncomputable def diagSchmidt (a b c : ℝ) : Fin 3 × Fin 3 → ℂ :=
  fun p =>
    if p = (0, 0) then (a : ℂ)
    else if p = (1, 1) then (b : ℂ)
    else if p = (2, 2) then (c : ℂ)
    else 0

private theorem fin9_sum (f : Fin 9 → ℝ) :
    ∑ k : Fin 9, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp [Fin.sum_univ_succ]; ring

theorem schmidtPT_eval (a b c : ℝ) (k : Fin 9) :
    (star (schmidtPTBasis k) ⬝ᵥ
      (partialTranspose (vecMulVec (diagSchmidt a b c) (star (diagSchmidt a b c)))).mulVec
        (schmidtPTBasis k)).re =
      ![-(a * b), -(a * c), -(b * c), b * c, b ^ 2, c ^ 2, a * b, a * c, a ^ 2] k := by
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases k
  all_goals
    simp [schmidtPTBasis, diagSchmidt, dotProduct, mulVec, partialTranspose, vecMulVec_apply,
      Fintype.sum_prod_type, Fin.sum_univ_three]
  all_goals ring_nf
  all_goals simp only [hsqrt2]
  all_goals ring

/-- APPT cost `L(q) = -q 0 + q 6 + q 7 + q 8 ≥ 0` for any ordering `q = p ∘ e` of an APPT
Bell-diagonal state `bellDiagOp3 p`. -/
theorem appt_cost_L {p : Fin 3 × Fin 3 → ℝ} (hAPPT : IsAbsolutelyPPT (bellDiagOp3 p))
    (e : Fin 9 ≃ Fin 3 × Fin 3) :
    0 ≤ -(p (e 0)) + p (e 6) + p (e 7) + p (e 8) := by
  let e' : Fin 9 ≃ Fin 3 × Fin 3 := (Equiv.swap (4 : Fin 9) 7).trans e
  have h := appt_orthonormal_pairing hAPPT e' schmidtPTBasis schmidtPTBasis_orthonormal
    (diagSchmidt 1 1 0)
  simp_rw [schmidtPT_eval] at h
  have hsum :
      ∑ k : Fin 9, p (e' k) *
        ![-(1 * 1 : ℝ), -(1 * 0), -(1 * 0), 1 * 0, 1 ^ 2, 0 ^ 2, 1 * 1, 1 * 0, 1 ^ 2] k =
      -(p (e 0)) + p (e 6) + p (e 7) + p (e 8) := by
    rw [fin9_sum]
    simp only [e', Equiv.trans_apply, Equiv.swap_apply_def]
    norm_num
    ring
  linarith

/-- APPT cost `C(t)(q) = -q 0 - q 1 + t(-q 2 + q 3 + q 4 + q 5) + q 6 + q 7 + q 8 / t ≥ 0`
for `t > 0` and any ordering `q = p ∘ e` of an APPT Bell-diagonal state `bellDiagOp3 p`. -/
theorem appt_cost_C {p : Fin 3 × Fin 3 → ℝ} (hAPPT : IsAbsolutelyPPT (bellDiagOp3 p))
    (e : Fin 9 ≃ Fin 3 × Fin 3) {t : ℝ} (ht : 0 < t) :
    0 ≤ -(p (e 0)) - p (e 1) + t * (-(p (e 2)) + p (e 3) + p (e 4) + p (e 5)) +
      p (e 6) + p (e 7) + p (e 8) / t := by
  let s := Real.sqrt t
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
  have hs_sq : s ^ 2 = t := Real.sq_sqrt ht.le
  have hinv_sq : s⁻¹ ^ 2 = t⁻¹ := by rw [inv_pow, hs_sq]
  have hmul : s⁻¹ * s = 1 := inv_mul_cancel₀ hs_pos.ne'
  have h := appt_orthonormal_pairing hAPPT e schmidtPTBasis schmidtPTBasis_orthonormal
    (diagSchmidt s⁻¹ s s)
  simp_rw [schmidtPT_eval] at h
  have hsum :
      ∑ k : Fin 9, p (e k) *
        ![-(s⁻¹ * s), -(s⁻¹ * s), -(s * s), s * s, s ^ 2, s ^ 2, s⁻¹ * s, s⁻¹ * s, s⁻¹ ^ 2] k =
      -(p (e 0)) - p (e 1) + t * (-(p (e 2)) + p (e 3) + p (e 4) + p (e 5)) +
        p (e 6) + p (e 7) + p (e 8) / t := by
    rw [fin9_sum]
    simp [hmul, ← sq, hs_sq, hinv_sq, div_eq_mul_inv]
    ring
  linarith

/-! ### Exact Piecewise-Affine Prefix Comparison (`PROOF_v77 §1`) -/

/-- Summation by parts on `Fin 9`: for sorted `q 0 ≥ q 1 ≥ ... ≥ q 8 ≥ 0` and any real vectors
`u, v : Fin 9 → ℝ` with prefix sums `∑_{k ≤ j} v k ≤ ∑_{k ≤ j} u k` for `j = 0..7` and
`∑_{k} v k + c ≤ ∑_{k} u k`, we have `∑_k v k * q k + c * q 8 ≤ ∑_k u k * q k`. -/
theorem sum_by_parts_fin9 {q u v : Fin 9 → ℝ} {c : ℝ}
    (hq_anti : ∀ i j : Fin 9, i ≤ j → q j ≤ q i)
    (hq8 : 0 ≤ q 8)
    (h0 : v 0 ≤ u 0)
    (h1 : v 0 + v 1 ≤ u 0 + u 1)
    (h2 : v 0 + v 1 + v 2 ≤ u 0 + u 1 + u 2)
    (h3 : v 0 + v 1 + v 2 + v 3 ≤ u 0 + u 1 + u 2 + u 3)
    (h4 : v 0 + v 1 + v 2 + v 3 + v 4 ≤ u 0 + u 1 + u 2 + u 3 + u 4)
    (h5 : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 ≤ u 0 + u 1 + u 2 + u 3 + u 4 + u 5)
    (h6 : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 ≤ u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6)
    (h7 : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 ≤
      u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7)
    (h8 : v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + c ≤
      u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 + u 8) :
    (∑ k : Fin 9, v k * q k) + c * q 8 ≤ ∑ k : Fin 9, u k * q k := by
  have hd0 : 0 ≤ q 0 - q 1 := sub_nonneg.mpr (hq_anti 0 1 (by decide))
  have hd1 : 0 ≤ q 1 - q 2 := sub_nonneg.mpr (hq_anti 1 2 (by decide))
  have hd2 : 0 ≤ q 2 - q 3 := sub_nonneg.mpr (hq_anti 2 3 (by decide))
  have hd3 : 0 ≤ q 3 - q 4 := sub_nonneg.mpr (hq_anti 3 4 (by decide))
  have hd4 : 0 ≤ q 4 - q 5 := sub_nonneg.mpr (hq_anti 4 5 (by decide))
  have hd5 : 0 ≤ q 5 - q 6 := sub_nonneg.mpr (hq_anti 5 6 (by decide))
  have hd6 : 0 ≤ q 6 - q 7 := sub_nonneg.mpr (hq_anti 6 7 (by decide))
  have hd7 : 0 ≤ q 7 - q 8 := sub_nonneg.mpr (hq_anti 7 8 (by decide))
  have hid :
      (∑ k : Fin 9, u k * q k) - ((∑ k : Fin 9, v k * q k) + c * q 8) =
        (u 0 - v 0) * (q 0 - q 1) +
        ((u 0 + u 1) - (v 0 + v 1)) * (q 1 - q 2) +
        ((u 0 + u 1 + u 2) - (v 0 + v 1 + v 2)) * (q 2 - q 3) +
        ((u 0 + u 1 + u 2 + u 3) - (v 0 + v 1 + v 2 + v 3)) * (q 3 - q 4) +
        ((u 0 + u 1 + u 2 + u 3 + u 4) - (v 0 + v 1 + v 2 + v 3 + v 4)) * (q 4 - q 5) +
        ((u 0 + u 1 + u 2 + u 3 + u 4 + u 5) - (v 0 + v 1 + v 2 + v 3 + v 4 + v 5)) * (q 5 - q 6) +
        ((u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6) -
          (v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6)) * (q 6 - q 7) +
        ((u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7) -
          (v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7)) * (q 7 - q 8) +
        ((u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 + u 8) -
          (v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 + c)) * q 8 := by
    rw [fin9_sum, fin9_sum]
    ring
  have hnn : 0 ≤ (∑ k : Fin 9, u k * q k) - ((∑ k : Fin 9, v k * q k) + c * q 8) := by
    rw [hid]
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg
        (mul_nonneg (sub_nonneg.mpr h0) hd0)
        (mul_nonneg (sub_nonneg.mpr h1) hd1))
        (mul_nonneg (sub_nonneg.mpr h2) hd2))
        (mul_nonneg (sub_nonneg.mpr h3) hd3))
        (mul_nonneg (sub_nonneg.mpr h4) hd4))
        (mul_nonneg (sub_nonneg.mpr h5) hd5))
        (mul_nonneg (sub_nonneg.mpr h6) hd6))
        (mul_nonneg (sub_nonneg.mpr h7) hd7))
        (mul_nonneg (sub_nonneg.mpr h8) hq8)
  linarith

/-- Core scalar theorem of `PROOF_v77 §1`: given sorted `w 0 ≤ ... ≤ w 8` (sum 1) satisfying
the raw prefix profile at `x ∈ [0, 1/3]`, `s_2 ≥ -1/3`, `s_4 ≥ -1/4`, and sorted APPT weights
`q 0 ≥ ... ≥ q 8 ≥ 0` satisfying `L(q) ≥ 0`, `C(2/5)(q) ≥ 0`, `C(1/2)(q) ≥ 0`, we have
`q 8 / 3 ≤ ∑_k w k * q k`. -/
theorem scalar_bell_cost_ge_third
    {w q : Fin 9 → ℝ} {x : ℝ}
    (hw_mono : ∀ i j : Fin 9, i ≤ j → w i ≤ w j)
    (hw_sum : ∑ k : Fin 9, w k = 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 3)
    (hr1 : -x ≤ w 0)
    (hr2 : -2 * x ≤ w 0 + w 1)
    (hr3 : -2 * x ≤ w 0 + w 1 + w 2)
    (hr4 : -2 * x ≤ w 0 + w 1 + w 2 + w 3)
    (hr5 : -2 * x ≤ w 0 + w 1 + w 2 + w 3 + w 4)
    (hr6 : -x ≤ w 0 + w 1 + w 2 + w 3 + w 4 + w 5)
    (hr7 : 0 ≤ w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6)
    (hr8 : x ≤ w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)
    (hs2 : -(1 / 3 : ℝ) ≤ w 0 + w 1)
    (hs4 : -(1 / 4 : ℝ) ≤ w 0 + w 1 + w 2 + w 3)
    (hq_anti : ∀ i j : Fin 9, i ≤ j → q j ≤ q i)
    (hq8 : 0 ≤ q 8)
    (hL : 0 ≤ -(q 0) + q 6 + q 7 + q 8)
    (hC25 : 0 ≤ -(q 0) - q 1 + (2 / 5 : ℝ) * (-(q 2) + q 3 + q 4 + q 5) +
      q 6 + q 7 + q 8 / (2 / 5 : ℝ))
    (hC12 : 0 ≤ -(q 0) - q 1 + (1 / 2 : ℝ) * (-(q 2) + q 3 + q 4 + q 5) +
      q 6 + q 7 + q 8 / (1 / 2 : ℝ)) :
    q 8 / 3 ≤ ∑ k : Fin 9, w k * q k := by
  have hw_tot : w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8 = 1 := by
    rw [← fin9_sum w]; exact hw_sum
  have hw01 : w 0 ≤ w 1 := hw_mono 0 1 (by decide)
  have hw12 : w 1 ≤ w 2 := hw_mono 1 2 (by decide)
  have hw23 : w 2 ≤ w 3 := hw_mono 2 3 (by decide)
  have hw34 : w 3 ≤ w 4 := hw_mono 3 4 (by decide)
  have hw45 : w 4 ≤ w 5 := hw_mono 4 5 (by decide)
  have hw56 : w 5 ≤ w 6 := hw_mono 5 6 (by decide)
  have hw67 : w 6 ≤ w 7 := hw_mono 6 7 (by decide)
  have hw78 : w 7 ≤ w 8 := hw_mono 7 8 (by decide)
  -- Derived bounds: `s_5 ≥ 5 s_4 / 4 ≥ -5/16` and `s_3 ≥ s_4 - (1 - s_4)/5 ≥ -1/2`
  have hs5 : -(5 / 16 : ℝ) ≤ w 0 + w 1 + w 2 + w 3 + w 4 := by linarith
  have hs3 : -(1 / 2 : ℝ) ≤ w 0 + w 1 + w 2 := by linarith
  -- Split into three segments: `[0, 5/32]`, `[5/32, 5/24]`, `[5/24, 1/3]`
  have hsbp (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℝ)
      (h0 : a0 ≤ w 0)
      (h1 : a0 + a1 ≤ w 0 + w 1)
      (h2 : a0 + a1 + a2 ≤ w 0 + w 1 + w 2)
      (h3 : a0 + a1 + a2 + a3 ≤ w 0 + w 1 + w 2 + w 3)
      (h4 : a0 + a1 + a2 + a3 + a4 ≤ w 0 + w 1 + w 2 + w 3 + w 4)
      (h5 : a0 + a1 + a2 + a3 + a4 + a5 ≤ w 0 + w 1 + w 2 + w 3 + w 4 + w 5)
      (h6 : a0 + a1 + a2 + a3 + a4 + a5 + a6 ≤ w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6)
      (h7 : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 ≤
        w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7)
      (h8 : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + 1 / 3 ≤
        w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8) :
      (a0 * q 0 + a1 * q 1 + a2 * q 2 + a3 * q 3 + a4 * q 4 +
        a5 * q 5 + a6 * q 6 + a7 * q 7 + a8 * q 8) + 1 / 3 * q 8 ≤ ∑ k : Fin 9, w k * q k := by
    let v : Fin 9 → ℝ := ![a0, a1, a2, a3, a4, a5, a6, a7, a8]
    have hsum : ∑ k : Fin 9, v k * q k =
        a0 * q 0 + a1 * q 1 + a2 * q 2 + a3 * q 3 + a4 * q 4 +
        a5 * q 5 + a6 * q 6 + a7 * q 7 + a8 * q 8 := by
      simp [v, Fin.sum_univ_succ]; ring
    rw [← hsum]
    exact sum_by_parts_fin9 hq_anti hq8 h0 h1 h2 h3 h4 h5 h6 h7 h8
  by_cases hseg1 : x ≤ 5 / 32
  · let α : ℝ := 5 / 4 * x
    have hα : α = 5 / 4 * x := rfl
    have hstep := hsbp (-α) (-α) (-(2 / 5) * α) ((2 / 5) * α) ((2 / 5) * α) ((2 / 5) * α)
      α α ((5 / 2) * α)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hnn : 0 ≤ α * (-(q 0) - q 1 + (2 / 5 : ℝ) * (-(q 2) + q 3 + q 4 + q 5) +
        q 6 + q 7 + q 8 / (2 / 5 : ℝ)) := mul_nonneg (by linarith) hC25
    linarith
  · push Not at hseg1
    by_cases hseg2 : x ≤ 5 / 24
    · let lam : ℝ := (x - 5 / 32) / (5 / 24 - 5 / 32)
      have hlam_eq : lam = (x - 5 / 32) * (96 / 5) := by unfold lam; ring
      have hlam0 : 0 ≤ lam := by linarith
      have hlam1 : lam ≤ 1 := by linarith
      let α1 : ℝ := (1 - lam) * (25 / 128)
      let α2 : ℝ := lam * (5 / 24)
      have hα1 : α1 = (1 - lam) * (25 / 128) := rfl
      have hα2 : α2 = lam * (5 / 24) := rfl
      have hx_eq : x = (1 - lam) * (5 / 32) + lam * (5 / 24) := by linarith
      have hstep := hsbp (-(α1 + α2)) (-(α1 + α2)) (-((2 / 5) * α1 + (1 / 2) * α2))
        ((2 / 5) * α1 + (1 / 2) * α2) ((2 / 5) * α1 + (1 / 2) * α2)
        ((2 / 5) * α1 + (1 / 2) * α2) (α1 + α2) (α1 + α2) ((5 / 2) * α1 + 2 * α2)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      have hnn : 0 ≤ α1 * (-(q 0) - q 1 + (2 / 5 : ℝ) * (-(q 2) + q 3 + q 4 + q 5) +
          q 6 + q 7 + q 8 / (2 / 5 : ℝ)) +
        α2 * (-(q 0) - q 1 + (1 / 2 : ℝ) * (-(q 2) + q 3 + q 4 + q 5) +
          q 6 + q 7 + q 8 / (1 / 2 : ℝ)) :=
        add_nonneg (mul_nonneg (by linarith) hC25) (mul_nonneg (by linarith) hC12)
      linarith
    · push Not at hseg2
      let a : ℝ := -(w 0 + w 1 + w 2)
      let y : ℝ := min x ((1 - a) / 2)
      let b : ℝ := min y (2 / 3 - 2 * y)
      have ha_le : a ≤ 1 / 2 := by unfold a; linarith
      have hy_lo : 5 / 24 ≤ y := by
        unfold y; exact le_min hseg2.le (by linarith)
      have hy_hi : y ≤ 1 / 3 := (min_le_left _ _).trans hx1
      have hb_lo : 0 ≤ b := le_min (by linarith) (by linarith)
      have hb_le_y : b ≤ y := min_le_left _ _
      have hmass : 2 * y + b ≤ 2 / 3 := by
        have h := min_le_right y (2 / 3 - 2 * y)
        linarith
      have hyb1 : 1 / 3 ≤ y + b := by
        unfold b
        rcases le_total y (2 / 3 - 2 * y) with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      have hyb2 : 5 / 16 ≤ y + b / 2 := by
        unfold b
        rcases le_total y (2 / 3 - 2 * y) with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      have hp3 : -(y + 3 * b / 2) ≤ w 0 + w 1 + w 2 := by
        unfold b
        rcases le_total y (2 / 3 - 2 * y) with h | h
        · rw [min_eq_left h]
          have hy_lt : y < 1 / 4 := by linarith
          have hxa : x ≤ (1 - a) / 2 := by
            by_contra hlt
            push Not at hlt
            have hy_eq : y = (1 - a) / 2 := min_eq_right hlt.le
            linarith
          have hyx : y = x := min_eq_left hxa
          have : a ≤ 2 * x := by unfold a; linarith
          unfold a at this; linarith
        · rw [min_eq_right h]
          have hy_a : y ≤ (1 - a) / 2 := min_le_right _ _
          unfold a at hy_a; linarith
      have hp1 : -y ≤ w 0 := by
        by_cases hxy : x ≤ (1 - a) / 2
        · have : y = x := min_eq_left hxy
          linarith
        · push Not at hxy
          have hy_eq : y = (1 - a) / 2 := min_eq_right hxy.le
          have ha_gt : 1 / 3 < a := by linarith
          linarith
      have hp6 : -y ≤ w 0 + w 1 + w 2 + w 3 + w 4 + w 5 := by
        by_cases hxy : x ≤ (1 - a) / 2
        · have : y = x := min_eq_left hxy
          linarith
        · push Not at hxy
          have hy_eq : y = (1 - a) / 2 := min_eq_right hxy.le
          have ha_gt : 1 / 3 < a := by linarith
          linarith
      have hp8 : y ≤ w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 := by
        have hyx : y ≤ x := min_le_left _ _
        linarith
      have hstep := hsbp (-y) (-b) (-(b / 2)) (b / 2) (b / 2) (b / 2) y y (y + b)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      have hnn : 0 ≤ (y - b) * (-(q 0) + q 6 + q 7 + q 8) +
        b * (-(q 0) - q 1 + (1 / 2 : ℝ) * (-(q 2) + q 3 + q 4 + q 5) +
          q 6 + q 7 + q 8 / (1 / 2 : ℝ)) :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hb_le_y) hL) (mul_nonneg hb_lo hC12)
      have hid : -y * q 0 + -b * q 1 + -(b / 2) * q 2 + b / 2 * q 3 + b / 2 * q 4 +
          b / 2 * q 5 + y * q 6 + y * q 7 + (y + b) * q 8 =
        (y - b) * (-(q 0) + q 6 + q 7 + q 8) +
        b * (-(q 0) - q 1 + (1 / 2 : ℝ) * (-(q 2) + q 3 + q 4 + q 5) +
          q 6 + q 7 + q 8 / (1 / 2 : ℝ)) := by ring
      rw [hid] at hstep
      calc q 8 / 3 = 0 + 1 / 3 * q 8 := by ring
        _ ≤ _ + 1 / 3 * q 8 := add_le_add hnn le_rfl
        _ ≤ ∑ k : Fin 9, w k * q k := hstep

/-- Sorting a function on `Fin 3 × Fin 3` in ascending order via `Equiv.Perm`. -/
private theorem exists_sort_asc (f : Fin 3 × Fin 3 → ℝ) :
    ∃ e : Fin 9 ≃ Fin 3 × Fin 3, ∀ i j : Fin 9, i ≤ j → f (e i) ≤ f (e j) := by
  let g : Fin 9 → ℝ := f ∘ (finProdFinEquiv (m := 3) (n := 3)).symm
  let σ : Equiv.Perm (Fin 9) := Tuple.sort g
  refine ⟨σ.trans (finProdFinEquiv (m := 3) (n := 3)).symm, fun i j hij => ?_⟩
  exact Tuple.monotone_sort g hij

/-- Sorting a function on `Fin 3 × Fin 3` in descending order via `Equiv.Perm`. -/
private theorem exists_sort_desc (f : Fin 3 × Fin 3 → ℝ) :
    ∃ e : Fin 9 ≃ Fin 3 × Fin 3, ∀ i j : Fin 9, i ≤ j → f (e j) ≤ f (e i) := by
  obtain ⟨e, he⟩ := exists_sort_asc (fun q => -(f q))
  exact ⟨e, fun i j hij => by linarith [he i j hij]⟩

/-- Prefix-sum minimality of an ascending function on `Fin 9`: any `m`-element subset has sum
at least the sum of the first `m` entries. -/
private theorem prefix_le_subset_sum_fin9 {u : Fin 9 → ℝ}
    (hu : ∀ i j : Fin 9, i ≤ j → u i ≤ u j)
    (m : ℕ) (hm : m < 9) (S : Finset (Fin 9)) (hS : S.card = m) :
    ∑ k ∈ Finset.univ.filter (fun j : Fin 9 => j.val < m), u k ≤ ∑ k ∈ S, u k := by
  let A : Finset (Fin 9) := Finset.univ.filter (fun j : Fin 9 => j.val < m)
  have hAcard : A.card = m := by
    have : ∀ n : ℕ, n < 9 → (Finset.univ.filter fun k : Fin 9 => k.val < n).card = n := by decide
    exact this m hm
  have hdiff : (A \ S).card = (S \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A S
    have h2 := Finset.card_sdiff_add_card_inter S A
    rw [Finset.inter_comm] at h2
    omega
  let pivot : Fin 9 := ⟨m, hm⟩
  have hle : ∑ a ∈ A \ S, u a ≤ ((A \ S).card : ℝ) * u pivot := by
    calc ∑ a ∈ A \ S, u a ≤ ∑ _a ∈ A \ S, u pivot :=
          Finset.sum_le_sum fun a ha => hu a pivot (by
            have hm' : a.val < m := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
            exact Fin.le_def.mpr hm'.le)
      _ = ((A \ S).card : ℝ) * u pivot := by simp
  have hge : ((S \ A).card : ℝ) * u pivot ≤ ∑ b ∈ S \ A, u b := by
    calc ((S \ A).card : ℝ) * u pivot = ∑ _b ∈ S \ A, u pivot := by simp
      _ ≤ ∑ b ∈ S \ A, u b :=
          Finset.sum_le_sum fun b hb => hu pivot b (by
            have hnot : ¬ (b.val < m) := fun h =>
              (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            exact Fin.le_def.mpr (Nat.not_lt.mp hnot))
  have hA_split : ∑ x ∈ A \ S, u x + ∑ x ∈ A ∩ S, u x = ∑ x ∈ A, u x := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A S), Finset.sdiff_union_inter]
  have hS_split : ∑ x ∈ S \ A, u x + ∑ x ∈ A ∩ S, u x = ∑ x ∈ S, u x := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter S A),
      Finset.sdiff_union_inter]
  have hcardR : ((A \ S).card : ℝ) = ((S \ A).card : ℝ) := by exact_mod_cast hdiff
  rw [hcardR] at hle
  change ∑ x ∈ A, u x ≤ ∑ k ∈ S, u k
  linarith

/-- Rearrangement inequality on `Fin 9`: if `u` is ascending and `v` is descending, then for any
permutation `τ : Equiv.Perm (Fin 9)`, `∑ k, u k * v k ≤ ∑ k, u (τ k) * v k`. -/
private theorem rearrangement_min_fin9 {u v : Fin 9 → ℝ}
    (hu : ∀ i j : Fin 9, i ≤ j → u i ≤ u j)
    (hv : ∀ i j : Fin 9, i ≤ j → v j ≤ v i)
    (τ : Equiv.Perm (Fin 9)) :
    ∑ k : Fin 9, u k * v k ≤ ∑ k : Fin 9, u (τ k) * v k := by
  have hpref (m : ℕ) (hm : m < 9) :
      ∑ k ∈ Finset.univ.filter (fun j : Fin 9 => j.val < m), u k ≤
      ∑ k ∈ Finset.univ.filter (fun j : Fin 9 => j.val < m), u (τ k) := by
    let I : Finset (Fin 9) := Finset.univ.filter (fun j : Fin 9 => j.val < m)
    have hIcard : I.card = m := by
      have : ∀ n : ℕ, n < 9 → (Finset.univ.filter fun k : Fin 9 => k.val < n).card = n := by decide
      exact this m hm
    have hScard : (I.image τ).card = m := by
      rw [Finset.card_image_of_injective _ τ.injective, hIcard]
    have hsum : ∑ k ∈ I, u (τ k) = ∑ k ∈ I.image τ, u k :=
      (Finset.sum_image (fun a _ b _ h => τ.injective h)).symm
    rw [hsum]
    exact prefix_le_subset_sum_fin9 hu m hm (I.image τ) hScard
  have htot : ∑ k : Fin 9, u (τ k) = ∑ k : Fin 9, u k := Equiv.sum_comp τ u
  have hp0 : u 0 ≤ u (τ 0) := by
    have h := hpref 1 (by decide)
    simpa [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero] using h
  have hp1 : u 0 + u 1 ≤ u (τ 0) + u (τ 1) := by
    have h := hpref 2 (by decide)
    simpa [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, add_assoc] using h
  have hp2 : u 0 + u 1 + u 2 ≤ u (τ 0) + u (τ 1) + u (τ 2) := by
    have h := hpref 3 (by decide)
    simpa [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, add_assoc] using h
  have hp3 : u 0 + u 1 + u 2 + u 3 ≤ u (τ 0) + u (τ 1) + u (τ 2) + u (τ 3) := by
    have h := hpref 4 (by decide)
    simpa [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, add_assoc] using h
  have hp4 : u 0 + u 1 + u 2 + u 3 + u 4 ≤ u (τ 0) + u (τ 1) + u (τ 2) + u (τ 3) + u (τ 4) := by
    have h := hpref 5 (by decide)
    simpa [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, add_assoc] using h
  have hp5 : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 ≤
      u (τ 0) + u (τ 1) + u (τ 2) + u (τ 3) + u (τ 4) + u (τ 5) := by
    have h := hpref 6 (by decide)
    simpa [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, add_assoc] using h
  have hp6 : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 ≤
      u (τ 0) + u (τ 1) + u (τ 2) + u (τ 3) + u (τ 4) + u (τ 5) + u (τ 6) := by
    have h := hpref 7 (by decide)
    simpa [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, add_assoc] using h
  have hp7 : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 ≤
      u (τ 0) + u (τ 1) + u (τ 2) + u (τ 3) + u (τ 4) + u (τ 5) + u (τ 6) + u (τ 7) := by
    have h := hpref 8 (by decide)
    simpa [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero, add_assoc] using h
  have hp8 : u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 + u 8 + 0 ≤
      u (τ 0) + u (τ 1) + u (τ 2) + u (τ 3) + u (τ 4) + u (τ 5) + u (τ 6) + u (τ 7) + u (τ 8) := by
    have h : ∑ k : Fin 9, u k = ∑ k : Fin 9, u (τ k) := htot.symm
    rw [fin9_sum u, fin9_sum (fun k => u (τ k))] at h
    linarith
  have hshift := sum_by_parts_fin9 (q := fun k => v k - v 8) (u := fun k => u (τ k)) (v := u) (c := 0)
    (fun i j hij => sub_le_sub_right (hv i j hij) (v 8)) (by norm_num)
    hp0 hp1 hp2 hp3 hp4 hp5 hp6 hp7 hp8
  simp only [mul_sub, Finset.sum_sub_distrib, zero_mul, ← Finset.sum_mul, htot] at hshift
  linarith

/-- Key lower bound (`PROOF_v77 §1`): for every unit-trace block-positive `W` on `ℂ^3 ⊗ ℂ^3` and
every APPT Bell-diagonal density matrix `K = bellDiagOp3 p` with minimum weight `p_min ≥ 0`,
we have `p_min / 3 ≤ (W * K).trace.re`. -/
theorem bell_cost_ge_pmin_div_three
    {p : Fin 3 × Fin 3 → ℝ} {p_min : ℝ}
    (hpmin0 : 0 ≤ p_min) (hpmin : ∀ i, p_min ≤ p i)
    (hAPPT : IsAbsolutelyPPT (bellDiagOp3 p))
    {W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ}
    (hW : IsProductPositive W) (hWtr : W.trace.re = 1) :
    p_min / 3 ≤ (W * bellDiagOp3 p).trace.re := by
  obtain ⟨ew, hew⟩ := exists_sort_asc (bellWeights W)
  obtain ⟨ep, hep⟩ := exists_sort_desc p
  let w : Fin 9 → ℝ := fun k => bellWeights W (ew k)
  let q : Fin 9 → ℝ := fun k => p (ep k)
  have hrearr : ∑ k : Fin 9, w k * q k ≤ (W * bellDiagOp3 p).trace.re := by
    rw [bellWeights_dot, ← Equiv.sum_comp ep (fun r => bellWeights W r * p r)]
    let τ : Equiv.Perm (Fin 9) := ep.trans ew.symm
    have heq : ∑ k : Fin 9, bellWeights W (ep k) * p (ep k) = ∑ k : Fin 9, w (τ k) * q k := by
      refine Finset.sum_congr rfl fun k _ => by simp [w, q, τ]
    rw [heq]
    exact rearrangement_min_fin9 hew hep τ
  obtain ⟨x, hx0, hx1, hraw⟩ := raw_prefix_from_lines hW hWtr
  have hpref (m : ℕ) (hm : m < 9) :
      let T : Finset (Fin 3 × Fin 3) := (Finset.univ.filter fun k : Fin 9 => k.val < m).image ew
      T.card = m ∧ ∑ r ∈ T, bellWeights W r = ∑ k ∈ Finset.univ.filter (fun k : Fin 9 => k.val < m), w k := by
    constructor
    · rw [Finset.card_image_of_injective _ ew.injective]
      have hcard : (Finset.univ.filter fun k : Fin 9 => k.val < m).card = m := by
        have : ∀ n : ℕ, n < 9 → (Finset.univ.filter fun k : Fin 9 => k.val < n).card = n := by
          decide
        exact this m hm
      exact hcard
    · rw [Finset.sum_image (fun a _ b _ h => ew.injective h)]
  have hraw_m (m : ℕ) (hm : m < 9) :
      (rawCoef ⟨m, hm⟩ : ℝ) * x ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin 9 => k.val < m), w k := by
    let T := (Finset.univ.filter fun k : Fin 9 => k.val < m).image ew
    obtain ⟨hcard, hsum⟩ := hpref m hm
    have hTlt : T.card < 9 := by rw [hcard]; exact hm
    have h := hraw T hTlt
    rw [hsum] at h
    have hcoef : rawCoef ⟨T.card, hTlt⟩ = rawCoef ⟨m, hm⟩ := congrArg rawCoef (Fin.ext hcard)
    rw [hcoef] at h
    exact h
  have hr1 : -x ≤ w 0 := by
    have h := hraw_m 1 (by decide)
    simpa [rawCoef, Finset.sum_filter, Fin.sum_univ_succ] using h
  have hr2 : -2 * x ≤ w 0 + w 1 := by
    have h := hraw_m 2 (by decide)
    have hs : ∑ k ∈ Finset.univ.filter (fun k : Fin 9 => k.val < 2), w k = w 0 + w 1 := by
      simp [Finset.sum_filter, Fin.sum_univ_succ]
    rw [hs] at h; simpa [rawCoef] using h
  have hr3 : -2 * x ≤ w 0 + w 1 + w 2 := by
    have h := hraw_m 3 (by decide)
    have hs : ∑ k ∈ Finset.univ.filter (fun k : Fin 9 => k.val < 3), w k = w 0 + w 1 + w 2 := by
      simp [Finset.sum_filter, Fin.sum_univ_succ, add_assoc]
    rw [hs] at h; simpa [rawCoef] using h
  have hr4 : -2 * x ≤ w 0 + w 1 + w 2 + w 3 := by
    have h := hraw_m 4 (by decide)
    have hs : ∑ k ∈ Finset.univ.filter (fun k : Fin 9 => k.val < 4), w k =
        w 0 + w 1 + w 2 + w 3 := by
      simp [Finset.sum_filter, Fin.sum_univ_succ, add_assoc]
    rw [hs] at h; simpa [rawCoef] using h
  have hr5 : -2 * x ≤ w 0 + w 1 + w 2 + w 3 + w 4 := by
    have h := hraw_m 5 (by decide)
    have hs : ∑ k ∈ Finset.univ.filter (fun k : Fin 9 => k.val < 5), w k =
        w 0 + w 1 + w 2 + w 3 + w 4 := by
      simp [Finset.sum_filter, Fin.sum_univ_succ, add_assoc]
    rw [hs] at h; simpa [rawCoef] using h
  have hr6 : -x ≤ w 0 + w 1 + w 2 + w 3 + w 4 + w 5 := by
    have h := hraw_m 6 (by decide)
    have hs : ∑ k ∈ Finset.univ.filter (fun k : Fin 9 => k.val < 6), w k =
        w 0 + w 1 + w 2 + w 3 + w 4 + w 5 := by
      simp [Finset.sum_filter, Fin.sum_univ_succ, add_assoc]
    rw [hs] at h; simpa [rawCoef] using h
  have hr7 : 0 ≤ w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 := by
    have h := hraw_m 7 (by decide)
    have hs : ∑ k ∈ Finset.univ.filter (fun k : Fin 9 => k.val < 7), w k =
        w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 := by
      simp [Finset.sum_filter, Fin.sum_univ_succ, add_assoc]
    rw [hs] at h; simpa [rawCoef] using h
  have hr8 : x ≤ w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 := by
    have h := hraw_m 8 (by decide)
    have hs : ∑ k ∈ Finset.univ.filter (fun k : Fin 9 => k.val < 8), w k =
        w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 := by
      simp [Finset.sum_filter, Fin.sum_univ_succ, add_assoc]
    rw [hs] at h; simpa [rawCoef] using h
  have hs2 : -(1 / 3 : ℝ) ≤ w 0 + w 1 :=
    pair_sum_ge_neg_third hW hWtr (fun h => (by decide : (0 : Fin 9) ≠ 1) (ew.injective h))
  have hs4 : -(1 / 4 : ℝ) ≤ w 0 + w 1 + w 2 + w 3 := by
    obtain ⟨hcard, hsum⟩ := hpref 4 (by decide)
    have h := quad_sum_ge_neg_quarter hW hWtr hcard
    have hs : ∑ k ∈ Finset.univ.filter (fun k : Fin 9 => k.val < 4), w k =
        w 0 + w 1 + w 2 + w 3 := by
      simp [Finset.sum_filter, Fin.sum_univ_succ, add_assoc]
    rw [hsum, hs] at h
    exact h
  have hw_sum : ∑ k : Fin 9, w k = 1 := by
    rw [show ∑ k : Fin 9, w k = ∑ r : Fin 3 × Fin 3, bellWeights W r from
      Equiv.sum_comp ew (bellWeights W)]
    exact bellWeights_sum hWtr
  have hq8 : 0 ≤ q 8 := hpmin0.trans (hpmin (ep 8))
  have hscalar := scalar_bell_cost_ge_third hew hw_sum hx0 hx1
    hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hs2 hs4 hep hq8
    (appt_cost_L hAPPT ep)
    (appt_cost_C hAPPT ep (by norm_num : (0 : ℝ) < 2 / 5))
    (appt_cost_C hAPPT ep (by norm_num : (0 : ℝ) < 1 / 2))
  have hmin : p_min / 3 ≤ q 8 / 3 := div_le_div_of_nonneg_right (hpmin (ep 8)) (by norm_num)
  linarith

end Bell3

/-- Every product-positive operator `V` is either `0` or a positive real multiple of a unit-trace
product-positive operator `W`. -/
private theorem bp_normalized {n m : ℕ}
    {V : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ} (hV : IsProductPositive V) :
    V = 0 ∨ ∃ (W : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) (c : ℝ),
      IsProductPositive W ∧ W.trace.re = 1 ∧ 0 < c ∧ V = (c : ℂ) • W := by
  have htr_nn : 0 ≤ V.trace.re :=
    GurvitsBarnum.Witness.trace_re_nonneg_of_blockPositive
      (fun _ hφ h1 => GurvitsBarnum.contractionBound_of_isPositiveMap hφ h1) hV.1 hV.2
  rcases eq_or_lt_of_le htr_nn with htr0 | htrpos
  · left
    have hfrob := bp_frobenius_sq_le_trace_sq V hV
    rw [← htr0, zero_pow (by norm_num : 2 ≠ 0), Bridge.re_trace_mul_self hV.1] at hfrob
    have hzero : ∀ i j, ‖V i j‖ ^ 2 = 0 := by
      have hall := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
        (f := fun i => ∑ j, ‖V i j‖ ^ 2)
        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
      have hsum0 : ∑ i, ∑ j, ‖V i j‖ ^ 2 = 0 :=
        le_antisymm hfrob (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      intro i j
      have hi := hall.mp hsum0 i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
    ext i j
    have h := hzero i j
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  · right
    let c : ℝ := V.trace.re
    let W : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ := ((c⁻¹ : ℝ) : ℂ) • V
    have hcpos : 0 < c := htrpos
    have hW : IsProductPositive W := by
      refine ⟨?_, fun a b => ?_⟩
      · ext i j
        simp only [W, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul,
          Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.star_def, hV.1.apply i j]; ring
      · simp only [W, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
        exact mul_nonneg (inv_pos.mpr hcpos).le (hV.2 a b)
    have hWtr : W.trace.re = 1 := by
      simp only [W, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      exact inv_mul_cancel₀ hcpos.ne'
    have hVeq : V = (c : ℂ) • W := by
      ext i j
      simp only [W, Matrix.smul_apply, smul_eq_mul]
      have hcc : (c : ℂ) * ((c⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hcpos.ne', Complex.ofReal_one]
      rw [← mul_assoc, hcc, one_mul]
    exact ⟨W, c, hW, hWtr, hcpos, hVeq⟩

/-- Theorem 8 (`bell_basis_separable_radii_3x3`): uniform Frobenius separability lower-bound radii `p_min / 3`
(conic) and `p_min / √8` (trace-preserving) around every APPT Bell-diagonal state in `3 × 3`. -/
theorem bell_basis_separable_radii_3x3_proof
    (p : Fin 3 × Fin 3 → ℝ) (p_min : ℝ)
    (hpmin0 : 0 ≤ p_min) (hpmin : ∀ i, p_min ≤ p i)
    (hK : IsDensityMatrix (bellDiagOp3 p)) (hAPPT : IsAbsolutelyPPT (bellDiagOp3 p)) :
    (∀ E : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      E.IsHermitian → (E * E).trace.re ≤ (p_min / 3) ^ 2 →
      IsSeparableCone (bellDiagOp3 p + E)) ∧
    (∀ E : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      E.IsHermitian → E.trace = 0 → (E * E).trace.re ≤ p_min ^ 2 / 8 →
      IsSeparable (bellDiagOp3 p + E)) := by
  constructor
  · intro E hEherm hEnorm
    refine ConeDuality.dual_cone (hK.1.isHermitian.add hEherm) fun V hV => ?_
    rcases bp_normalized hV with rfl | ⟨W, c, hW, hWtr, hVpos, rfl⟩
    · simp
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    refine mul_nonneg hVpos.le ?_
    rw [mul_add, trace_add, Complex.add_re]
    have hWK := Bell3.bell_cost_ge_pmin_div_three hpmin0 hpmin hAPPT hW hWtr
    have hWfrob := bp_frobenius_sq_le_trace_sq W hW
    rw [hWtr, one_pow, Bridge.re_trace_mul_self hW.1] at hWfrob
    rw [Bridge.re_trace_mul_self hEherm] at hEnorm
    have hcs := Bridge.norm_trace_mul_sq_le W E
    have hprod : ‖(W * E).trace‖ ^ 2 ≤ (p_min / 3) ^ 2 :=
      hcs.trans (mul_le_mul hWfrob hEnorm
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        zero_le_one |>.trans (by rw [one_mul]))
    have habs : |(W * E).trace.re| ≤ p_min / 3 := by
      have h1 : ‖(W * E).trace‖ ≤ p_min / 3 := by
        nlinarith [norm_nonneg (W * E).trace]
      exact (Complex.abs_re_le_norm _).trans h1
    linarith [(abs_le.mp habs).1]
  · intro E hEherm hEtr hEnorm
    have htr1 : (bellDiagOp3 p + E).trace = 1 := by rw [trace_add, hK.2, hEtr, add_zero]
    refine Budget.dual (hK.1.isHermitian.add hEherm) htr1 fun V hV => ?_
    rcases bp_normalized hV with rfl | ⟨W, c, hW, hWtr, hVpos, rfl⟩
    · simp
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    refine mul_nonneg hVpos.le ?_
    rw [mul_add, trace_add, Complex.add_re]
    have hWK := Bell3.bell_cost_ge_pmin_div_three hpmin0 hpmin hAPPT hW hWtr
    let W0 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
      W - ((1 / 9 : ℝ) : ℂ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    have hWE : (W * E).trace = (W0 * E).trace := by
      simp only [W0, sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul,
        hEtr, smul_zero, sub_zero]
    have hW0frob : ∑ i, ∑ j, ‖W0 i j‖ ^ 2 ≤ 8 / 9 := by
      have hWfrob := bp_frobenius_sq_le_trace_sq W hW
      rw [hWtr, one_pow, Bridge.re_trace_mul_self hW.1] at hWfrob
      have hs := Bridge.sum_norm_sq_sub_smul_one W (1 / 9)
      have hW0eq : W0 = W - (1 / 9 : ℝ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) := by
        ext i j; simp [W0, Complex.real_smul]
      rw [hW0eq, hs, hWtr]
      simp only [Fintype.card_prod, Fintype.card_fin]
      norm_num at *
      linarith
    rw [Bridge.re_trace_mul_self hEherm] at hEnorm
    have hcs := Bridge.norm_trace_mul_sq_le W0 E
    have hprod : ‖(W * E).trace‖ ^ 2 ≤ (p_min / 3) ^ 2 := by
      rw [hWE]
      refine hcs.trans ?_
      have h1 := mul_le_mul hW0frob hEnorm
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 8 / 9)
      linarith
    have habs : |(W * E).trace.re| ≤ p_min / 3 := by
      have h1 : ‖(W * E).trace‖ ≤ p_min / 3 := by
        nlinarith [norm_nonneg (W * E).trace]
      exact (Complex.abs_re_le_norm _).trans h1
    linarith [(abs_le.mp habs).1]

end OpenQuantumProblem15
end
