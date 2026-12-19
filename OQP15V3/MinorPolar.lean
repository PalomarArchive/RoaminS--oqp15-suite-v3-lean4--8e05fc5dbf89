module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.MinorSquare

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.MinorCost
open PurityContact Blocks GurvitsBarnum.Contr
variable {m : ℕ} {u v w : Fin m → ℂ}

noncomputable def boost (u v w : Fin m → ℂ) (X : Sq m) := Xᴴ +
    atPair X v u • vecMulVec w (star u) + atPair X u w • vecMulVec u (star v) -
    atPair X u u • vecMulVec w (star v) - atPair X v w • vecMulVec u (star u)

theorem trace_boost (X Y : Sq m) :
    (Y * boost u v w X).trace =
      (Y*Xᴴ).trace + atPair X v u*atPair Y u w + atPair X u w*atPair Y v u -
      atPair X u u*atPair Y v w - atPair X v w*atPair Y u u := by
  simp only [boost,mul_add,mul_sub,Matrix.mul_smul,mul_vecMulVec,trace_sub,trace_add,
    trace_smul,smul_eq_mul,trace_vecMulVec,atPair]
  simp only [dotProduct_comm (Y *ᵥ w),dotProduct_comm (Y *ᵥ u)]

theorem pair_lin (X Y : Sq m) (a b : Fin m → ℂ) (s t : ℝ) :
    atPair (s • X+t • Y) a b = s*atPair X a b + t*atPair Y a b := by
  simp only [atPair,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,Complex.real_smul]

theorem frob_lin (X Y : Sq m) (s t : ℝ) :
    F2 (s • X+t • Y) = s^2*F2 X + 2*s*t*(Y*Xᴴ).trace.re+t^2*F2 Y := by
  have e : (X*Yᴴ).trace.re = (Y*Xᴴ).trace.re := by
    have h := trace_conjTranspose (Y*Xᴴ)
    rw [conjTranspose_mul,conjTranspose_conjTranspose] at h
    rw [h,Complex.star_def,Complex.conj_re]
  rw [← F2_trace,conjTranspose_add,conjTranspose_smul,conjTranspose_smul,
    star_trivial s,star_trivial t]
  simp only [add_mul,mul_add,Matrix.mul_smul,Matrix.smul_mul,trace_add,trace_smul,
    Complex.real_smul,Complex.add_re,Complex.re_ofReal_mul,F2_trace,e]
  ring

theorem q_lin (X Y : Sq m) (s t : ℝ) :
    Q u v w (s • X+t • Y) =
      s^2*Q u v w X + 2*s*t*(Y * boost u v w X).trace.re + t^2*Q u v w Y := by
  simp only [Q,trace_boost,pair_lin,frob_lin,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem q_rank (a b : Fin m → ℂ) :
    Q u v w (vecMulVec a (star b)) = vn a^2 * vn b^2 := by
  have h (x y : Fin m → ℂ) : atPair (vecMulVec a (star b)) x y =
      (star b ⬝ᵥ y)*(star x ⬝ᵥ a) := by rw [atPair,dy_action,dotProduct_smul,smul_eq_mul]
  have e : F2 (vecMulVec a (star b)) = vn a^2*vn b^2 := by
    simp only [F2,vecMulVec_apply,norm_mul,Pi.star_apply,Complex.norm_conj,mul_pow,← Finset.mul_sum,
      ← Finset.sum_mul,vn_sq,dotProduct,Complex.star_def,Complex.conj_mul',
      ← Complex.ofReal_pow,Complex.re_sum,Complex.ofReal_re]
  rw [Q,e,h,h,h,h]
  rw [show (star b ⬝ᵥ u)*(star v ⬝ᵥ a)*((star b ⬝ᵥ w)*(star u ⬝ᵥ a)) -
      (star b ⬝ᵥ u)*(star u ⬝ᵥ a)*((star b ⬝ᵥ w)*(star v ⬝ᵥ a)) = 0 by ring]
  simp

end OpenQuantumProblem15.MinorCost
