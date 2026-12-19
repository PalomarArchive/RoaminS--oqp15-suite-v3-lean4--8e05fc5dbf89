module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Blocks

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.MinorCost
open PurityContact Blocks GurvitsBarnum.Contr
variable {m : ℕ} {u v w : Fin m → ℂ}
theorem py (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (ho : star u ⬝ᵥ v = 0) (a b : ℂ) :
    vn (a • u + b • v)^2 = ‖a‖^2 + ‖b‖^2 := by
  have he : star v ⬝ᵥ u = 0 := by rw [show star v ⬝ᵥ u = star (star u ⬝ᵥ v) by simp [dotProduct,mul_comm],ho,star_zero]
  simp only [vn_sq,star_add,star_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,ho,he,hu,hv,smul_eq_mul,mul_zero,
    mul_one,add_zero,zero_add,Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,
    Complex.add_re,Complex.ofReal_re]

theorem bessel (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (ho : star u ⬝ᵥ v = 0) (w : Fin m → ℂ) :
    ‖star u ⬝ᵥ w‖^2 + ‖star v ⬝ᵥ w‖^2 ≤ vn w^2 := by
  let z := (star u ⬝ᵥ w) • u + (star v ⬝ᵥ w) • v
  have he : vn z^2 = _ := py hu hv ho (star u ⬝ᵥ w) (star v ⬝ᵥ w)
  have hz : (star z ⬝ᵥ w).re = vn z^2 := by
    rw [he]
    simp only [z,star_add,star_smul,add_dotProduct,smul_dotProduct,smul_eq_mul,
      Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.add_re,Complex.ofReal_re]
  have hh := (Complex.re_le_norm _).trans (norm_dot_le z w)
  rw [hz] at hh
  rw [← he]
  nlinarith only [hh,sq_nonneg (vn z-vn w)]

theorem dy_action (x y z : Fin m → ℂ) :
    vecMulVec x (star y) *ᵥ z = (star y ⬝ᵥ z) • x := by
  funext i
  simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring



theorem attain_side (hv : star u ⬝ᵥ v = 0) (hw' : star w ⬝ᵥ w = 1)
    (hw : star u ⬝ᵥ w = 0) :
    ∃ a : Fin m → ℂ, star a ⬝ᵥ a = 1 ∧ star u ⬝ᵥ a = 0 ∧ star a ⬝ᵥ v = (vn v:ℂ) := by
  by_cases hz : v = 0
  · exact ⟨_,hw',hw,by simp [hz,vn]⟩
  have hn : vn v ≠ 0 := by unfold vn; simpa using hz
  refine ⟨(vn v:ℂ)⁻¹ • v,?_,?_,?_⟩
  · rw [star_dot_self_eq,vn_smul]
    simp [Real.norm_of_nonneg (vn_nonneg _),hn]
  · rw [dotProduct_smul,hv,smul_zero]
  · rw [star_smul,smul_dotProduct,star_dot_self_eq,smul_eq_mul,star_inv₀,
      Complex.star_def,Complex.conj_ofReal,Complex.ofReal_pow]
    have hn' := Complex.ofReal_ne_zero.mpr hn
    field_simp


noncomputable def atPair (X : Sq m) (u v : Fin m → ℂ) := star u ⬝ᵥ X *ᵥ v

theorem pair_bound (X : Sq m) (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (ho : star u ⬝ᵥ v = 0) :
    vn (X *ᵥ u)^2 + vn (X *ᵥ v)^2 ≤ F2 X := by
  have he (z : Fin m → ℂ) : vn z^2 = ∑ i, ‖z i‖^2 := by
    simp only [vn_sq,dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_mul',
      ← Complex.ofReal_pow,Complex.re_sum,Complex.ofReal_re]
  rw [he,he,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := bessel hu hv ho (star (X i))
  rw [he] at h
  have e (z : Fin m → ℂ) : star z ⬝ᵥ star (X i) = star ((X *ᵥ z) i) := by
    simp [mulVec,dotProduct,mul_comm]
  simpa only [e,Pi.star_apply,norm_star] using h

noncomputable def Q (u v w : Fin m → ℂ) (X : Sq m) :=
  F2 X + 2*(atPair X v u*atPair X u w-atPair X u u*atPair X v w).re

theorem q_nn (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1)
    (hw : star w ⬝ᵥ w = 1) (ho : star u ⬝ᵥ v = 0) (ho' : star u ⬝ᵥ w = 0)
    (X : Sq m) : 0 ≤ Q u v w X := by
  have c (z t : ℂ) : 2*|(z*t).re| ≤ ‖z‖^2+‖t‖^2 := by
    have h := Complex.abs_re_le_norm (z*t)
    rw [norm_mul] at h
    linarith only [h,sq_nonneg (‖z‖-‖t‖)]
  have l := c (atPair X v u) (atPair X u w)
  have r := c (atPair X u u) (atPair X v w)
  unfold Q atPair
  rw [Complex.sub_re]
  unfold atPair at l r
  linarith only [l,r,bessel hu hv ho (X *ᵥ u),bessel hu hv ho (X *ᵥ w),pair_bound X hu hw ho',
    neg_le_abs ((star v ⬝ᵥ X *ᵥ u)*(star u ⬝ᵥ X *ᵥ w)).re,
    le_abs_self ((star u ⬝ᵥ X *ᵥ u)*(star v ⬝ᵥ X *ᵥ w)).re]

end OpenQuantumProblem15.MinorCost
