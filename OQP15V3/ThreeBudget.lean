module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section
open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.ThreeBudget

set_option maxHeartbeats 2400000

theorem massBound (x T m : ℝ) (ht : 0 < T)
    (hm : 0 ≤ m) (h : (T+x^2)*m ≤ T) : m ≤ 1 := by
  apply le_of_mul_le_mul_left _ ht
  linarith only [h,mul_nonneg (sq_nonneg x) hm]

theorem cross (m p V H T : ℝ) (hm : m ≤ 1)
    (hp : m^2 ≤ 3*p) (hh : 0 ≤ H) (ht : 0 ≤ T)
    (hv : V^2 ≤ H*T*(m-p)) : 3*V^2 ≤ 2*H*T := by
  have he : 3*(m-p) ≤ 2 := by linarith only [hp,hm,sq_nonneg (1-m)]
  linarith only [hv,mul_le_mul_of_nonneg_left he (mul_nonneg hh ht)]

theorem bounds (x T J : ℝ) (hx : 0 ≤ x) (hj : 0 ≤ J)
    (hu : T ≤ 1+x-x^2)
    (hl : 3*(1+x+x^2+J)^2 ≤ 2*((1+x)^2+1)*T) :
    3/4*(1+x)+9/8*x^2 ≤ T ∧ x < 1/2 ∧ J ≤ 1/4 := by
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+x+x^2)
    (show 1+x+x^2 ≤ 1+x+x^2+J by linarith) 2
  have h1 : 3/4*(1+x)+9/8*x^2 ≤ T := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+x)^2+1)
    linarith only [hp,hl,sq_nonneg (x^2)]
  have h2 : x < 1/2 := by
    by_contra! h
    nlinarith
  have h3 : 1+x+x^2+J ≤ ((1+x)^2+1)/3+T/2 := by
    have hc : 0 ≤ ((1+x)^2+1)/3+T/2 := by
      have ht : 0 ≤ T := le_trans (by positivity) h1
      positivity
    have hr : (1+x+x^2+J)^2 ≤ (((1+x)^2+1)/3+T/2)^2 := by
      linarith only [hl,sq_nonneg (((1+x)^2+1)/3-T/2)]
    nlinarith only [hr,hc]
  exact ⟨h1,h2,by linarith only [hu,h2,h3,sq_nonneg x]⟩

theorem lowerThird (x T D : ℝ) (hx : 0 ≤ x) (hl : 3/4*(1+x)+9/8*x^2 ≤ T)
    (hd : D ≤ T) : 3*(1+x) < (1+x)^2+1+3*T-D := by
  linarith only [hl,hd,hx,sq_nonneg (x-1/4),sq_nonneg x,show (0:ℝ) ≤ 1 by norm_num]

theorem flatTest (x y z J d K D T : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < 1-y)
    (ht : T=(1-y)^2+z) (hd : D=1+x+x^2+J-T)
    (h1 : (1+x)^2*d ≤ J) (h2 : (1+x)*(K-(1+x)+1/2) ≤ J)
    (he : (1+x)^2+1+T-2*x*(1+x)+2*T*(y/(1-y))-d*x^2
      -D*(y/(1-y))^2-2*x*(y/(1-y))*K ≤ 3) :
    (1+x)^2*(z-(x^2+x*y+y^2)) ≤ J*(x+y)^2 := by
  have ha : 0 < 1+x := by linarith
  field_simp at he
  rw [hd,ht] at he
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (1+x)),
    mul_le_mul_of_nonneg_right h1 (sq_nonneg (x*(1-y))),
    mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2*x*y*(1-y)*(1+x) by positivity)]

theorem region (x y : ℝ) (hx : 0 ≤ x) (hu : x < 1/2) (hy : 0 ≤ y) (hv : y < 1/2)
    (hp : 0 < 21/10-6*x-16*y+x^2+12*x*y+18*y^2) : x+y < 2/5 := by
  by_contra! h
  have hb : 21/10-6*x-16*(1/2)+x^2+12*x*(1/2)+18*(1/2)^2 ≤ 0 := by nlinarith
  by_cases ha : 2/5 ≤ x
  · have hh : 21/10-6*x+x^2 ≤ 0 := by nlinarith
    linarith only [hp,mul_nonpos_of_nonneg_of_nonpos hy hb,
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1/2-y by linarith) hh,
      mul_nonneg hy (show 0 ≤ 1/2-y by linarith)]
  · have hh : 21/10-6*x-16*(2/5-x)+x^2+12*x*(2/5-x)+18*(2/5-x)^2 ≤ 0 := by
      nlinarith
    have ht : 0 < 1/2-(2/5-x) := by linarith
    have hL : 0 ≤ y-(2/5-x) := by linarith
    have hR : 0 ≤ 1/2-y := by linarith
    linarith only [mul_pos ht hp,mul_nonpos_of_nonneg_of_nonpos hL hb,
      mul_nonpos_of_nonneg_of_nonpos hR hh,
      mul_nonneg ht.le (mul_nonneg hL hR)]

theorem tailBound (x y z J : ℝ) (hx : 0 ≤ x) (hj : 0 ≤ J)
    (h : (1+x)^2*(z-(x^2+x*y+y^2)) ≤ J*(x+y)^2) :
    z ≤ x^2+x*y+y^2+J*(x+y)^2 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+x)^2)
  linarith only [h,mul_nonneg (show 0 ≤ (1+x)^2-1 by nlinarith)
    (mul_nonneg hj (sq_nonneg (x+y)))]

theorem eliminateJ (T z U J S : ℝ) (ht : 0 < T) (hz : z ≤ T)
    (hu : U ≤ T) (hu0 : 0 ≤ U) (hz0 : 0 ≤ z)
    (hj : 0 ≤ J) (hs : S^2 ≤ 1/4) (hl : z ≤ U+J*S^2) :
    4*z*T+2*z^2-2*J*T ≤ 4*U*T+2*U^2 := by
  have h1 : z^2-U^2 ≤ 2*J*S^2*T := by
    linarith only [mul_le_mul_of_nonneg_right hl (add_nonneg hz0 hu0),
      mul_le_mul_of_nonneg_left (show z+U ≤ 2*T by linarith) (mul_nonneg hj (sq_nonneg S))]
  linarith only [h1,mul_le_mul_of_nonneg_right hl ht.le,
    mul_le_mul_of_nonneg_left hs (mul_nonneg hj ht.le)]

theorem finalGap (x y T U : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 3/4 ≤ T) (hs : x+y < 2/5) (he : U=x^2+x*y+y^2) (hp' : 0 < x+y) :
    4*U*T+2*U^2 < (x+2*y+2*x^2+x*y)*T := by
  subst U
  have hh : 0 ≤ 1-2*(x+y) := by linarith
  have hp : (x+y)^3 ≤ (2/5)^3 := pow_le_pow_left₀ (by positivity) hs.le 3
  have hj : 2*(x+y)^3 < (1-2*(x+y))*T := by
    linarith only [hp,mul_le_mul_of_nonneg_left ht hh,hs]
  have hk : (x^2+x*y+y^2)^2 ≤ ((x+y)^2)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    nlinarith
  have hm : 0 ≤ y*(1-2*(x+y))+3*x*y := by
    exact add_nonneg (mul_nonneg hy hh) (by positivity)
  linarith only [hk,mul_lt_mul_of_pos_left hj hp',
    mul_nonneg hm (show 0 ≤ T by linarith)]

theorem contradiction (x y T z J : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hv : y < 1/2)
    (hj : 0 ≤ J) (hz : 0 ≤ z)
    (ht : T=(1-y)^2+z) (hu : T ≤ 1+x-x^2)
    (hl : 3*(1+x+x^2+J)^2 ≤ 2*((1+x)^2+1)*T)
    (hf : (1+x)^2*(z-(x^2+x*y+y^2)) ≤ J*(x+y)^2)
    (hd : (x+2*y+2*x^2+x*y+2*J)*T ≤ 4*z*T+2*z^2) : x=0 ∧ y=0 ∧ z=0 := by
  obtain ⟨hb,ha,hk⟩ := bounds x T J hx hj hu hl
  have ht' : 3/4 ≤ T := by nlinarith
  have hc := tailBound x y z J hx hj hf
  have hs := region x y hx ha hy hv (by
    linarith only [hb,hc,ht,mul_le_mul_of_nonneg_right hk (sq_nonneg (x+y))])
  have he := eliminateJ T z (x^2+x*y+y^2) J (x+y) (by linarith)
    (by nlinarith) (by nlinarith) (by positivity) hz hj (by nlinarith) hc
  by_cases hp : 0 < x+y
  · have hg := finalGap x y T (x^2+x*y+y^2) hx hy ht' hs rfl hp
    exfalso; linarith only [hd,he,hg]
  have hx0 : x=0 := by linarith
  have hy0 : y=0 := by linarith
  exact ⟨hx0,hy0,by rw [hx0,hy0] at hc; linarith⟩

theorem stationarity (a b : ℝ) (h : ∀ t : ℝ, 0 ≤ a*t^2+2*b*t) : b=0 := by
  have hp : 0 < |a|+1 := by positivity
  have hb := h (-b/(|a|+1))
  field_simp at hb
  by_contra he
  have hn := sq_pos_of_ne_zero he
  linarith only [hb,mul_le_mul_of_nonneg_right (le_abs_self a) hn.le,hn,
    mul_nonneg (abs_nonneg a) hn.le]

theorem combine (x y T z J D d K m p v r g : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < 1-y)
    (hj : 0 ≤ J) (hz : 0 ≤ z)
    (ht : T=(1-y)^2+z) (hu : T ≤ 1+x-x^2)
    (hd : D=1+x+x^2+J-T)
    (hm : 0 ≤ m) (hm' : (T+x^2)*m ≤ T)
    (hp : m^2 ≤ 3*p) (hf : (T+D)^2 ≤ ((1+x)^2+1)*T*(m-p))
    (h2 : 1/2 ≤ y → (1+x)^2+1+3*T-D ≤ 3*(1+x))
    (h1 : (1+x)^2*d ≤ J) (hk : (1+x)*(K-(1+x)+1/2) ≤ J)
    (he : (1+x)^2+1+T-2*x*(1+x)+2*T*(y/(1-y))-d*x^2
      -D*(y/(1-y))^2-2*x*(y/(1-y))*K ≤ 3)
    (hr : T*r ≤ z^2) (hg : g ≤ z)
    (h3 : J+v ≤ z+r-(x^2+x*y+y^2)) (h4 : D ≤ v+2*g+r) : x=0 ∧ y=0 ∧ z=0 := by
  have ht' : 0 < T := by rw [ht]; positivity
  have ha := massBound x T m ht' hm hm'
  have hb := cross m p (T+D) ((1+x)^2+1) T ha hp (by positivity) ht'.le hf
  have hh : T+D=1+x+x^2+J := by linarith
  rw [hh] at hb
  have hL := (bounds x T J hx hj hu hb).1
  have hv : y < 1/2 := by
    by_contra! h
    have hdt : D ≤ T := by
      have hh' := (bounds x T J hx hj hu hb).2.2
      nlinarith
    exact (not_le.mpr (lowerThird x T D hx hL hdt)) (h2 h)
  have hc' := flatTest x y z J d K D T hx hy hc ht hd h1 hk he
  apply contradiction x y T z J hx hy hv hj hz ht hu hb hc'
  have ha' : x+2*y+2*x^2+x*y+2*J ≤ 4*z+2*r := by
    linarith only [ht,hd,h3,h4,hg]
  linarith only [mul_le_mul_of_nonneg_right ha' ht'.le,hr]

theorem rankThreeTransfer (q x c t : ℝ) (hq : q ≤ t) (ht : 0 ≤ t)
    (hx : 0 ≤ x) (hu : x ≤ 1) (hc : -q ≤ c) :
    0 ≤ t+x*c := by
  linarith only [mul_le_mul_of_nonneg_left hc hx,
    mul_le_mul_of_nonneg_left hq hx,mul_le_mul_of_nonneg_right hu ht]

end OpenQuantumProblem15.ThreeBudget
