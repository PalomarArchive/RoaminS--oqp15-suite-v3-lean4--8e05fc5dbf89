module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.MinorPolar

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.MinorCost
open PurityContact Blocks GurvitsBarnum.Contr
variable {m : ℕ} {u v w : Fin m → ℂ}

theorem boost_diag (X : Sq m) : (X * boost u v w X).trace.re = Q u v w X := by
  rw [trace_boost,Q]
  simp only [Complex.sub_re,Complex.add_re,F2_trace,mul_comm (atPair X u w),
    mul_comm (atPair X v w)]
  ring

theorem boost_bdd (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (hw : star w ⬝ᵥ w = 1) (ho : star u ⬝ᵥ v = 0) (ho' : star u ⬝ᵥ w = 0)
    (X : Sq m) : Bdd (Real.sqrt (Q u v w X)) (boost u v w X) := by
  intro a b
  let T := boost u v w X
  let z := T *ᵥ b
  have he : (vecMulVec b (star z)*T).trace.re = vn z^2 := by
    rw [trace_mul_comm,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,vn_sq]
  have h := discriminant (Q u v w X) (vecMulVec b (star z)*T).trace.re
    (Q u v w (vecMulVec b (star z))) (by
      intro s t
      rw [← q_lin]
      exact q_nn hu hv hw ho ho' _)
  rw [he,q_rank] at h
  have hh : vn z ≤ Real.sqrt (Q u v w X)*vn b := by
    rcases (vn_nonneg z).eq_or_lt with hz|hz
    · rw [← hz]
      exact mul_nonneg (Real.sqrt_nonneg _) (vn_nonneg b)
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (vn_nonneg b))
    rw [mul_pow,Real.sq_sqrt (q_nn hu hv hw ho ho' X)]
    apply le_of_mul_le_mul_right _ (pow_pos hz 2)
    linarith only [h]
  apply (norm_dot_le a z).trans
  rw [mul_comm _ (vn a),mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (vn_nonneg _)

theorem sharp {n : ℕ} {W : State n m} {i j : Fin n} (hm : 0 < m)
    (hW : IsProductPositive W) (hne : i ≠ j)
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (ho : star u ⬝ᵥ v = 0)
    (hz : star u ⬝ᵥ piece W i j *ᵥ u = 0) :
    let X := piece W i j
    F2 X + 2*vn (X *ᵥ u)*vn (Xᴴ *ᵥ u) ≤ blockTr W i * blockTr W j := by
  intro X
  have fl (a b : Fin m → ℂ) : star a ⬝ᵥ b = star (star b ⬝ᵥ a) := by simp [dotProduct,mul_comm]
  have hz' : star u ⬝ᵥ Xᴴ *ᵥ u = 0 := by
    rw [dotProduct_mulVec,← star_mulVec,fl,hz,star_zero]
  obtain ⟨a,ha,ha',ha''⟩ := attain_side hz hv ho
  obtain ⟨b,hb,hb',hb''⟩ := attain_side hz' hv ho
  have e : atPair X u b = (vn (Xᴴ *ᵥ u) : ℂ) := by
    rw [atPair,show star u ⬝ᵥ X *ᵥ b = star (Xᴴ *ᵥ u) ⬝ᵥ b by
      rw [star_mulVec,conjTranspose_conjTranspose,dotProduct_mulVec],fl,hb'',Complex.star_def,Complex.conj_ofReal]
  have eq : Q u a b X = F2 X + 2*vn (X *ᵥ u)*vn (Xᴴ *ᵥ u) := by
    rw [Q,e,show atPair X a u = _ from ha'',show atPair X u u=0 from hz,zero_mul,sub_zero,
      Complex.re_ofReal_mul,Complex.ofReal_re,mul_assoc]
  rw [← eq]
  have hn := q_nn hu ha hb ha' hb' X
  rcases hn.eq_or_lt with h|h
  · rw [← h]
    exact mul_nonneg (blockTr_pos hW i) (blockTr_pos hW j)
  let c := Real.sqrt (Q u a b X)
  have hc : 0 < c := Real.sqrt_pos.mpr h
  have hh := bdd_smul c⁻¹ (inv_nonneg.mpr hc.le) (boost_bdd hu ha hb ha' hb' X)
  rw [inv_mul_cancel₀ hc.ne'] at hh
  have ht := choi_pair hm hW hh hne
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul,boost_diag,
    mul_pow,inv_pow,Real.sq_sqrt hn] at ht
  rwa [sq,← mul_assoc,inv_mul_cancel₀ h.ne',one_mul] at ht

end OpenQuantumProblem15.MinorCost
