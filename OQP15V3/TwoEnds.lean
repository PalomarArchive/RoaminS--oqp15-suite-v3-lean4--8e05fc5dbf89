module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section
namespace OpenQuantumProblem15.TwoEnds
set_option maxHeartbeats 1500000

theorem eliminate (A B C T m x : ℝ)
    (hx : x < 1) (hT : T < C) (hD : C < 1 + T)
    (hE : 1 + x * T ≤ C)
    (e : 1 + x * T < A + m * C + x * B)
    (d : 1 + T < A + m * C + B)
    (g : T < m * C + B) :
    T * ((1 - m) * C - A) < B * (C - 1) ∧ (1 - m) * C < A * (C - T) + B := by
  constructor
  · apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hx.le)
    linarith only [mul_lt_mul_of_pos_left e (sub_pos.mpr hD),
      mul_le_mul_of_nonneg_left d.le (sub_nonneg.mpr hE)]
  linarith only [mul_lt_mul_of_pos_left d (sub_pos.mpr hT),
    mul_lt_mul_of_pos_left g (sub_pos.mpr hD)]

theorem reduction (t x y u b v z h q m : ℝ)
    (ht : 0 < t) (hb : 0 < b) (hv : 0 < v) (hz : z ≤ b)
    (hh : 0 < h) (hq : 0 < q)
    (hu : u = 2 * y ^ 2 - 1) (hv2 : v ^ 2 = 1 + t ^ 2 * u) (hb2 : b ^ 2 = 1 + t ^ 2)
    (h1 : h + q * x ^ 2 = 1 - m) (h2 : h * y ^ 2 + q = 1 - m)
    (d : t * y * ((1 - m) * (b * v) - h * v ^ 2) < q * v * z * (b * v - 1))
    (g : (1 - m) * (b * v) < h * v ^ 2 * (b * v - t * y) + q * v * z) :
    y * (2 * t ^ 2 + x ^ 2 * (b * v + 1 - t ^ 2)) < t * z * (v + b * u) ∧
    v * t * y < b * t ^ 2 * u + (1 - y ^ 2) * z := by
  have K : (b * v - 1) * (b + v) = t ^ 2 * (v + b * u) := by
    linarith only [congrArg (fun w : ℝ => b * w) hv2, congrArg (fun w : ℝ => v * w) hb2]
  have F : ((1 - m) * b - h * v) * (b + v) = q * (2 * t ^ 2 + x ^ 2 * (b * v + 1 - t ^ 2)) := by
    linarith only [congrArg (fun w : ℝ => h * t ^ 2 * w) hu, congrArg (fun w : ℝ => h * w) hv2,
      congrArg (fun w : ℝ => (1 - m) * w) hb2, congrArg (fun w : ℝ => b * v * w) h1,
      congrArg (fun w : ℝ => (1 - t ^ 2) * w) h1, congrArg (fun w : ℝ => 2 * t ^ 2 * w) h2]
  constructor
  · apply lt_of_mul_lt_mul_left _ (show 0 ≤ t * q * v by positivity)
    linarith only [mul_lt_mul_of_pos_right d (add_pos hb hv),
      congrArg (fun w : ℝ => t * y * v * w) F, congrArg (fun w : ℝ => q * v * z * w) K]
  apply lt_of_mul_lt_mul_left _ (mul_nonneg hh.le hv.le)
  linarith only [g, congrArg (fun w : ℝ => h * v * b * w) hv2,
    congrArg (fun w : ℝ => v * b * w) h1, congrArg (fun w : ℝ => v * z * w) h1,
    congrArg (fun w : ℝ => v * z * w) h2, mul_le_mul_of_nonneg_left hz
      (show 0 ≤ q * v * x ^ 2 by positivity)]

theorem force_positive (t x y u b v z s : ℝ)
    (ht : 0 < t) (ht' : t < 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hb : 1 ≤ b) (hv : 0 < v) (hz : 0 ≤ z)
    (hs : 0 < s) (hs2 : s ^ 2 = 2)
    (hu : u = 2 * y ^ 2 - 1) (hv2 : v ^ 2 = 1 + t ^ 2 * u) (hb2 : b ^ 2 = 1 + t ^ 2)
    (hz2 : z ^ 2 = 2 * t ^ 2 + (1 - t ^ 2) * x ^ 2)
    (d : y * (2 * t ^ 2 + x ^ 2 * (b * v + 1 - t ^ 2)) < t * z * (v + b * u)) :
    0 < u ∧ x ^ 2 < 2 * t ^ 2 * u := by
  have ha : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hb' : b ≤ s := by nlinarith
  have hs' : 1 ≤ s := by nlinarith
  have hby : b * y ≤ s := by nlinarith
  have hsy : (s * y) ^ 2 = 1 + u := by rw [mul_pow, hs2]; linarith
  have hz' : 2 * s * t * z ≤ 4 * t ^ 2 + (1 - t ^ 2) * x ^ 2 := by
    linarith only [hz2, sq_nonneg (z - s * t), congrArg (fun w : ℝ => w * t ^ 2) hs2]
  have hJ : 0 < v + b * u := by
    have H : 0 ≤ y * (2 * t ^ 2 + x ^ 2 * (b * v + 1 - t ^ 2)) :=
      mul_nonneg hy (add_nonneg (by positivity) (mul_nonneg (sq_nonneg x) (by nlinarith)))
    exact pos_of_mul_pos_right (H.trans_lt d) (mul_nonneg ht.le hz)
  have he : 2 * s * y * (2 * t ^ 2 + x ^ 2 * (b * v + 1 - t ^ 2)) <
      (4 * t ^ 2 + (1 - t ^ 2) * x ^ 2) * (v + b * u) := by
    linarith only [mul_lt_mul_of_pos_left d (show 0 < 2 * s by positivity),
      mul_le_mul_of_nonneg_right hz' hJ.le]
  have hpos : 0 < u := by
    by_contra! h
    have hv' : 1 - t ^ 2 ≤ v := by
      have hh : 1 - t ^ 2 ≤ v ^ 2 := by nlinarith [sq_nonneg (t * y), congrArg (fun w : ℝ => t ^ 2 * w) hu]
      nlinarith
    have hh : v + b * u ≤ s * y := by
      apply le_of_mul_le_mul_right _ (show 0 < v + s * y by positivity)
      linarith only [hsy, hv2, mul_nonpos_of_nonpos_of_nonneg h
        (show 0 ≤ b * (v + s * y) - (1 - t ^ 2) by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg hs.le hy)])]
    have hn : 0 ≤ s * y * x ^ 2 * (2 * b * v + 1 - t ^ 2) := by
      apply mul_nonneg (by positivity)
      nlinarith
    linarith only [he, hn, mul_le_mul_of_nonneg_left hh
      (show 0 ≤ 4 * t ^ 2 + (1 - t ^ 2) * x ^ 2 by positivity)]
  have hv1 : 1 ≤ v := by nlinarith [mul_nonneg (sq_nonneg t) hpos.le]
  have hvy : v ≤ s * y := by nlinarith [mul_nonneg ha hpos.le, mul_nonneg hs.le hy]
  have hj : v + b * u ≤ 2 * s * y := by
    have h : v ≤ b := by nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - u by nlinarith)]
    linarith only [h, congrArg (fun w : ℝ => b * w) hu, mul_le_mul_of_nonneg_right hby hy]
  have hsy' : 1 ≤ s * y * v := by nlinarith
  refine ⟨hpos, ?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * b by linarith)
  linarith only [he, mul_le_mul_of_nonneg_left hj (mul_nonneg ha (sq_nonneg x)),
    mul_le_mul_of_nonneg_left hvy (sq_nonneg t),
    mul_le_mul_of_nonneg_left hsy' (show 0 ≤ b * x ^ 2 from mul_nonneg (by linarith) (sq_nonneg x))]

theorem incompatible (t x y u b v z s : ℝ)
    (ht : 0 < t) (ht' : t < 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hb : 1 ≤ b) (hv : 0 < v) (hz : 0 ≤ z)
    (hs : 0 < s) (hs2 : s ^ 2 = 2)
    (hu : u = 2 * y ^ 2 - 1) (hv2 : v ^ 2 = 1 + t ^ 2 * u) (hb2 : b ^ 2 = 1 + t ^ 2)
    (hz2 : z ^ 2 = 2 * t ^ 2 + (1 - t ^ 2) * x ^ 2)
    (d : y * (2 * t ^ 2 + x ^ 2 * (b * v + 1 - t ^ 2)) < t * z * (v + b * u))
    (g : v * t * y < b * t ^ 2 * u + (1 - y ^ 2) * z) : False := by
  obtain ⟨hu0, hx⟩ := force_positive t x y u b v z s ht ht' hy hy' hb hv hz hs hs2 hu hv2 hb2 hz2 d
  have h1 : 1 + t * u ≤ s * y * v := by
    have he : (s * y * v) ^ 2 = (1 + u) * (1 + t ^ 2 * u) := by
      rw [mul_pow, mul_pow, hs2, hv2, show 2 * y ^ 2 = 1 + u by linarith]
    nlinarith [mul_nonneg hu0.le (sq_nonneg (1 - t)), show 0 ≤ s * y * v by positivity,
      mul_nonneg ht.le hu0.le]
  have h2 : 2 * s * t * z ≤ 4 * t ^ 2 + (1 - t ^ 2) * x ^ 2 := by
    linarith only [hz2, sq_nonneg (z - s * t), congrArg (fun w : ℝ => w * t ^ 2) hs2]
  have h3 : 2 * s * t * z ≤ 4 * t ^ 2 + 4 * (1 - t) * t ^ 2 * u := by
    linarith only [h2, mul_le_mul_of_nonneg_left hx.le (show 0 ≤ 1 - t ^ 2 by nlinarith),
      mul_nonneg (sq_nonneg (1 - t)) (mul_nonneg (sq_nonneg t) hu0.le)]
  have h4 : s * b ≤ 2 := by nlinarith [sq_nonneg (s - b)]
  linarith only [mul_lt_mul_of_pos_left g (show 0 < 2 * s * t by positivity),
    mul_le_mul_of_nonneg_left h1 (sq_nonneg t),
    mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1 - y ^ 2 by nlinarith),
    mul_le_mul_of_nonneg_right h4 (show 0 ≤ t ^ 3 * u by positivity),
    congrArg (fun w : ℝ => 2 * t ^ 2 * w) hu,
    mul_nonneg (show 0 ≤ 2 * y ^ 2 - 1 by linarith) (show 0 ≤ (1 - t) * t ^ 2 * u by
      have h : 0 ≤ 1 - t := by linarith
      positivity)]

theorem rows (t x y u b v z h q m : ℝ)
    (ht : 0 < t) (ht' : t < 1) (hx : 0 ≤ x) (hx' : x < 1)
    (hy : 0 ≤ y) (hy' : y < 1)
    (hb : 1 ≤ b) (hv : 0 < v) (hz : 0 ≤ z)
    (hh : 0 < h) (hq : 0 < q)
    (hu : u = 2 * y ^ 2 - 1) (hv2 : v ^ 2 = 1 + t ^ 2 * u) (hb2 : b ^ 2 = 1 + t ^ 2)
    (hz2 : z ^ 2 = 2 * t ^ 2 + (1 - t ^ 2) * x ^ 2)
    (h1 : h + q * x ^ 2 = 1 - m) (h2 : h * y ^ 2 + q = 1 - m)
    (e : 1 + x * (t * y) < h * v ^ 2 + m * (b * v) + x * (q * v * z))
    (d : 1 + t * y < h * v ^ 2 + m * (b * v) + q * v * z)
    (g : t * y < m * (b * v) + q * v * z) : False := by
  have hb0 : 0 < b := by linarith
  have ha : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hzb : z ≤ b := by
    nlinarith [mul_nonneg ha (show 0 ≤ 1 - x ^ 2 by nlinarith)]
  have he : h * v ^ 2 + q * z ^ 2 = (1 - m) * b ^ 2 := by
    linarith only [congrArg (fun w : ℝ => h * w) hv2, congrArg (fun w : ℝ => q * w) hz2,
      congrArg (fun w : ℝ => h * t ^ 2 * w) hu, congrArg (fun w : ℝ => (1 - m) * w) hb2,
      congrArg (fun w : ℝ => (1 - t ^ 2) * w) h1, congrArg (fun w : ℝ => 2 * t ^ 2 * w) h2]
  have hc : h * v + q * x * z ≤ (1 - m) * b := by
    apply le_of_mul_le_mul_left _ hb0
    linarith only [mul_nonneg hh.le (sq_nonneg (v - b)), mul_nonneg hq.le (sq_nonneg (z - b * x)),
      he, congrArg (fun w : ℝ => b ^ 2 * w) h1]
  have hE : 1 + x * (t * y) ≤ b * v := by
    linarith only [e, mul_le_mul_of_nonneg_right hc hv.le]
  have hT : t * y < b * v := by
    nlinarith [mul_nonneg hx (mul_nonneg ht.le hy)]
  have hD : b * v < 1 + t * y := by
    have H : b * v ≤ 1 + (t * y) ^ 2 := by
      have hh' : (b * v) ^ 2 ≤ (1 + (t * y) ^ 2) ^ 2 := by
        rw [mul_pow, hb2, hv2, hu]
        linarith only [sq_nonneg (t ^ 2 * (1 - y ^ 2))]
      nlinarith
    have : 0 < t * y := by
      by_contra! h
      have eq := le_antisymm h (mul_nonneg ht.le hy)
      have ey := (mul_eq_zero.mp eq).resolve_left ht.ne'
      rw [ey] at hu
      have hsq : (b * v) ^ 2 = 1 - t ^ 4 := by rw [mul_pow, hb2, hv2, hu]; ring
      rw [eq] at hE
      nlinarith [pow_pos ht 4]
    nlinarith [show t * y < 1 by nlinarith]
  obtain ⟨hd, hg⟩ := eliminate _ _ _ _ _ _ hx' hT hD hE e d g
  obtain ⟨hd', hg'⟩ := reduction _ _ _ _ _ _ _ _ _ _ ht hb0 hv hzb hh hq hu hv2 hb2 h1 h2 hd hg
  exact incompatible _ _ _ _ _ _ _ (Real.sqrt 2) ht ht' hy hy'.le hb hv hz
    (by positivity) (Real.sq_sqrt (by norm_num)) hu hv2 hb2 hz2 hd' hg'

theorem beyond (a r w : ℝ) (hw : a ≤ w) (h : (r + a) * w ≤ r) (ha : r ≤ a)
    (hr : 0 ≤ r) : a ^ 2 ≤ r * (1 - r) := by
  nlinarith

end OpenQuantumProblem15.TwoEnds
