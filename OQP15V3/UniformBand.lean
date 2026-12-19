module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Frobenius

@[expose] public section
open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.ConditionalCone
variable {ι : Type} [Fintype ι]
theorem square_nonneg (X : Matrix ι ι ℂ) (hx : X.IsHermitian) :
    0 ≤ (X*X).trace.re := by
  rw [Bridge.re_trace_mul_self hx]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _


end OpenQuantumProblem15.ConditionalCone

namespace OpenQuantumProblem15.PurityLift
theorem absorption (D e Y : ℝ) (hd : 0 < D) (he : 0 ≤ e)
    (hu : e ≤ D) (hy : 0 ≤ Y) (hc : 4*D*Y ≤ e^2) :
    4*(D-e)*Y ≤ (e-Y)^2 ∧ 0 ≤ e-Y := by
  have h : Y ≤ e := by
    apply le_of_mul_le_mul_left _ hd
    nlinarith
  exact ⟨by linarith only [hc,mul_nonneg he hy,sq_nonneg Y],sub_nonneg.mpr h⟩


theorem coarse_ratio (a b u v w : ℝ)
    (h : 999/1000*w+844/1000 < 2*(a*v+b*u))
    (h1 : a^2+b^2 ≤ 1) (h2 : u^2+v^2 ≤ 128/100*w) :
    w < 33/10 := by
  linarith only [h,h1,h2,sq_nonneg (197*a-100*v),sq_nonneg (197*b-100*u),
    show 0 ≤ w by nlinarith]

theorem alignment (a b u v w e : ℝ)
    (h : 999/1000*w+957/1000 < 2*(a*v+b*u))
    (h1 : a^2+b^2 ≤ 1-e/2) (h2 : u^2+v^2 ≤ 108/100*w)
    (he : 0 ≤ e) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : b ≤ a)
    (hf : 4*a*b ≤ e) :
    w < 2 ∧ e < 24/100 ∧ 90/100 < a ∧ u ≤ 60/100*a := by
  have hw : w < 2 := by
    linarith only [h,h1,h2,he,sq_nonneg (144*a-100*v),sq_nonneg (144*b-100*u),
      show 0 ≤ w by nlinarith]
  have h3 : 88/100 < a^2+b^2 := by
    linarith only [h,h2,sq_nonneg (1082*a-1000*v),sq_nonneg (1082*b-1000*u),
      show 0 ≤ w by nlinarith]
  have h4 : e < 24/100 := by linarith
  have h5 : 90/100 < a := by nlinarith
  have h6 : b < 67/1000 := by nlinarith
  have hu : (u-b)^2 < 205/1000 := by
    linarith only [h,h1,h2,he,hw,sq_nonneg (a-v)]
  exact ⟨hw,h4,h5,by nlinarith [sq_nonneg (u-b-46/100)]⟩


end OpenQuantumProblem15.PurityLift

namespace OpenQuantumProblem15.UniformBand

set_option maxHeartbeats 1200000

theorem fourier (a b g l : ℝ) (hg : 0 ≤ g) (hn : 0 ≤ a+b+g)
    (hf : 6*l ≤ (16*a+4*b+g)+2*(a+b+g)) :
    l ≤ 2*(2*a+b+g) := by
  linarith

theorem correction (u v c s H t : ℝ) (hs : 0 < s)
    (ht : t^2 ≤ c*H) (hu : 0 ≤ u) (hv : u ≤ t+v) :
    u^2 ≤ (1+s)*c*H+(1+1/s)*v^2 := by
  have ha := pow_le_pow_left₀ hu hv 2
  apply le_of_mul_le_mul_left _ hs
  have h : s*(1+1/s)*v^2=(s+1)*v^2 := by field_simp
  rw [mul_add, ← mul_assoc s (1+1/s), h]
  linarith only [mul_le_mul_of_nonneg_left ha hs.le,
    mul_le_mul_of_nonneg_left ht (show 0 ≤ s*(1+s) by positivity),sq_nonneg (s*t-v)]

theorem residual (c s d e y : ℝ) (hu : c ≤ 1) (hs : 0 ≤ s)
    (he : 0 ≤ e) (hs' : s ≤ 2*e) (hd : c*d ≤ 3*e/4)
    (hy : c*y ≤ c*d + 2*c*s + s + 6*e) : c*y ≤ 13*e := by
  linarith only [he,hs',hd,hy,mul_le_mul_of_nonneg_right hu hs]

theorem large (n D e T X Q : ℝ) (hd : 0 ≤ D) (hx : 0 ≤ X)
    (ht : D ≤ T) (hk : 16*T*X ≤ e^2) (hn : 40000*n^2*D ≤ 1)
    (hq : Q ≤ (26*n*e)^2+2*X) : 4*D*Q ≤ e^2 := by
  linarith only [hk,mul_le_mul_of_nonneg_right hn (sq_nonneg e),
    mul_le_mul_of_nonneg_right ht hx,mul_le_mul_of_nonneg_left hq hd,sq_nonneg e]

theorem small (e d Y u t x : ℝ)
    (he : 0 ≤ e) (hy : Y ≤ 14*e) (hd : 49/100*e ≤ d)
    (hu : u ≤ 60/100*t) (hx : 0 ≤ x) (ht : 4*t*x ≤ e) :
    0 ≤ d-1/100*Y-2*x*u := by
  linarith only [he,hy,hd,ht,mul_le_mul_of_nonneg_left hu hx]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem distance (W R : Matrix ι ι ℂ) (t : ℝ) (hn : (Fintype.card ι : ℝ) = t+1)
    (hr : R.trace.re=t) :
    let A := W + R - (1:Matrix ι ι ℂ)
    (A*A).trace.re = (W*W).trace.re + (R*R).trace.re +
      2*(W*R).trace.re - 2*W.trace.re + 1-t := by
  dsimp only
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one,
    trace_add,trace_sub,trace_one,Matrix.trace_mul_comm R W]
  norm_num
  linarith only [hn, hr]

theorem transport (W B R : Matrix ι ι ℂ) (D e d : ℝ)
    (t : ℝ) (hn : (Fintype.card ι : ℝ) = t+1) (hr : R.IsHermitian) (hrt : R.trace.re=t)
    (hw : W.IsHermitian) (hb : B.IsHermitian)
    (hwt : W.trace.re=1) (hbt : B.trace.re=1-d)
    (hww : (W*W).trace.re=1-e) (hbb : (B*B).trace.re=(1-d)^2)
    (hp : (R*R).trace.re=D+t) (he : 0 ≤ e)
    (hc : 4*D*((W-B)*(W-B)).trace.re ≤ e^2)
    (hbr : 0 ≤ (B*R).trace.re) : 0 ≤ (W*R).trace.re := by
  let A := W + R - (1:Matrix ι ι ℂ)
  have ha : A.IsHermitian :=
    (hw.add hr).sub
      Matrix.isHermitian_one
  have hs := ConditionalCone.square_nonneg _ ha
  have hY := hw.sub hb
  have hy := ConditionalCone.square_nonneg _ hY
  have hid : (A*A).trace.re=D-e+2*(W*R).trace.re := by
    unfold A
    rw [distance W R t hn hrt]
    linarith
  by_contra! h
  have hu : e < D := by linarith
  obtain ⟨hk,hm⟩ := PurityLift.absorption _ _ _ (he.trans_lt hu) he hu.le hy hc
  have hi := Bridge.norm_trace_mul_sq_le (W-B) A
  rw [← Bridge.re_trace_mul_self hY,← Bridge.re_trace_mul_self ha] at hi
  have hl := (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm
    (((W-B)*A).trace)) 2).trans hi
  rw [sq_abs] at hl
  have hlow : -(e-((W-B)*(W-B)).trace.re) ≤ 2*((W-B)*A).trace.re := by
    nlinarith only [hm,hl,hk,mul_le_mul_of_nonneg_left
      (show (A*A).trace.re ≤ D-e by linarith) hy]
  unfold A at hlow
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_add,
    Matrix.mul_one,trace_add,trace_sub,Matrix.trace_mul_comm B W] at hlow
  simp only [Complex.sub_re,Complex.add_re,hwt,hbt,hww,hbb] at hlow
  linarith only [hlow,hbr,h,sq_nonneg d]


end OpenQuantumProblem15.UniformBand
