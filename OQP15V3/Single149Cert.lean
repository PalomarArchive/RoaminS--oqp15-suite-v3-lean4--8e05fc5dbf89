module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

namespace OpenQuantumProblem15
namespace Single149Cert

/-- Exact tangent upper bound for `√(w * (B - d) / C)` (`PROOF_v149 §4`). -/
private lemma sqrt_tangent_149 {t w d B h : ℝ}
    (ht : 0 < t) (hw : 0 ≤ w) (hd : d ≤ B) (hh : 0 < h) :
    Real.sqrt (w * (B - d) / (t ^ 2 + 2 * t)) ≤
      h * (B - d) / t ^ 2 + t * w / (4 * h * (t + 2)) := by
  have hp : 0 ≤ h * (B - d) / t ^ 2 := div_nonneg (mul_nonneg hh.le (sub_nonneg.mpr hd)) (sq_nonneg _)
  have hq : 0 ≤ t * w / (4 * h * (t + 2)) := div_nonneg (mul_nonneg ht.le hw) (by positivity)
  have h4pq : 4 * (h * (B - d) / t ^ 2) * (t * w / (4 * h * (t + 2))) =
      w * (B - d) / (t ^ 2 + 2 * t) := by
    have hfac : t ^ 2 + 2 * t = t * (t + 2) := by ring
    rw [hfac]
    field_simp [ht.ne', hh.ne', (show (0 : ℝ) < t + 2 by linarith).ne']
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg hp hq, ?_⟩
  nlinarith [sq_nonneg (h * (B - d) / t ^ 2 - t * w / (4 * h * (t + 2))), h4pq]

private lemma leaf_tan {v vL vR t tL tR w d rR rZ0 rLam_hi rLam_lo h : ℝ}
    (hvL : vL ≤ v) (hvR : v ≤ vR) (htL : tL ≤ t) (htR : t ≤ tR)
    (hw0 : 0 ≤ w) (hd0 : 0 ≤ d)
    (hdB : d ≤ 2 * t * v * (w + v) / (1 - v))
    (h1 : 1 + w ≤ Real.sqrt ((1 - v) / v) *
      (Real.sqrt (w * (2 * t * v * (w + v) / (1 - v) - d) / (t ^ 2 + 2 * t)) + d / t ^ 2))
    (h2 : w + (1 - Real.sqrt (2 * v / (1 - v)) -
      t * v * (t + 1 / t - 2 / (1 - v) + v) / (2 * (1 + Real.sqrt (2 * v / (1 - v))) ^ 2)) * d ≤
      t + 1 / t - 2 / (1 - v))
    (hA : 0 < t + 1 / t - 2 / (1 - v))
    (hvL0 : 0 < vL) (hvR1 : vR < 1) (htL0 : 0 < tL) (htR1 : tR ≤ 1)
    (hh_b : 0 < h ∧ h ≤ 1)
    (hrR_b : (1 - vL) / vL ≤ rR ^ 2 ∧ 0 ≤ rR)
    (hrZ0_b : vR / (1 - vR) ≤ rZ0 ^ 2 ∧ 0 ≤ rZ0)
    (hrLh_b : 2 * vR / (1 - vR) ≤ rLam_hi ^ 2 ∧ 0 ≤ rLam_hi)
    (hrLl_b : rLam_lo ^ 2 ≤ 2 * vL / (1 - vL) ∧ 0 ≤ rLam_lo)
    (hA_pos : 0 < tL + 1 / tL - 2 / (1 - vL))
    (hk_pos : 0 < 1 - rLam_hi - tR * vR * (tL + 1 / tL - 2 / (1 - vL) + vR) / (2 * (1 + rLam_lo) ^ 2))
    (hend0 : h * (2 * rZ0 / tL) * vR + (1 - h) * rR * (tL + 1 / tL - 2 / (1 - vL)) /
      ((1 - rLam_hi - tR * vR * (tL + 1 / tL - 2 / (1 - vL) + vR) / (2 * (1 + rLam_lo) ^ 2)) * tL ^ 2) < 1)
    (hendA : h * (2 * rZ0 / tL) * vR +
      (h * (2 * rZ0 / tL) + rR * tR / (4 * h * (tR + 2)) - 1) * (tL + 1 / tL - 2 / (1 - vL)) < 1) :
    False := by
  have hv_pos : 0 < v := lt_of_lt_of_le hvL0 hvL
  have hv_lt1 : v < 1 := lt_of_le_of_lt hvR hvR1
  have ht_pos : 0 < t := lt_of_lt_of_le htL0 htL
  have ht_le1 : t ≤ 1 := htR.trans htR1
  let A_loc : ℝ := t + 1 / t - 2 / (1 - v)
  let A_hi : ℝ := tL + 1 / tL - 2 / (1 - vL)
  have hA_le : A_loc ≤ A_hi := by
    have ht_dec : t + 1 / t ≤ tL + 1 / tL := by
      have : (tL + 1 / tL) - (t + 1 / t) = (t - tL) * (1 - t * tL) / (t * tL) := by
        field_simp [ht_pos.ne', htL0.ne']; ring
      have h1' : 0 ≤ (t - tL) * (1 - t * tL) :=
        mul_nonneg (sub_nonneg.mpr htL) (by nlinarith only [ht_le1, htL, htR, htR1, htL0])
      linarith only [this, div_nonneg h1' (mul_pos ht_pos htL0).le]
    have hv_inc : 2 / (1 - vL) ≤ 2 / (1 - v) :=
      div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hv_lt1) (by linarith only [hvL])
    dsimp only [A_loc, A_hi]; linarith only [ht_dec, hv_inc]
  have hR_le : Real.sqrt ((1 - v) / v) ≤ rR := by
    have h1' : (1 - v) / v ≤ (1 - vL) / vL := by
      rw [div_le_div_iff₀ hv_pos hvL0]; nlinarith only [hvL]
    exact Real.sqrt_le_iff.mpr ⟨hrR_b.2, h1'.trans hrR_b.1⟩
  have hZ0_le : Real.sqrt (v / (1 - v)) ≤ rZ0 := by
    have h1' : v / (1 - v) ≤ vR / (1 - vR) := by
      rw [div_le_div_iff₀ (sub_pos.mpr hv_lt1) (sub_pos.mpr hvR1)]; nlinarith only [hvR]
    exact Real.sqrt_le_iff.mpr ⟨hrZ0_b.2, h1'.trans hrZ0_b.1⟩
  have hLh_le : Real.sqrt (2 * v / (1 - v)) ≤ rLam_hi := by
    have h1' : 2 * v / (1 - v) ≤ 2 * vR / (1 - vR) := by
      rw [div_le_div_iff₀ (sub_pos.mpr hv_lt1) (sub_pos.mpr hvR1)]; nlinarith only [hvR]
    exact Real.sqrt_le_iff.mpr ⟨hrLh_b.2, h1'.trans hrLh_b.1⟩
  have hLl_le : rLam_lo ≤ Real.sqrt (2 * v / (1 - v)) := by
    have h1' : 2 * vL / (1 - vL) ≤ 2 * v / (1 - v) := by
      rw [div_le_div_iff₀ (sub_pos.mpr (lt_of_le_of_lt (hvL.trans hvR) hvR1)) (sub_pos.mpr hv_lt1)]
      nlinarith only [hvL]
    exact Real.le_sqrt_of_sq_le (hrLl_b.1.trans h1')
  let k_loc : ℝ := 1 - Real.sqrt (2 * v / (1 - v)) -
    t * v * (A_loc + v) / (2 * (1 + Real.sqrt (2 * v / (1 - v))) ^ 2)
  let k_lo : ℝ := 1 - rLam_hi - tR * vR * (A_hi + vR) / (2 * (1 + rLam_lo) ^ 2)
  have hA_loc_pos : 0 < A_loc := hA
  have hA_hi_pos : 0 < A_hi := hA_pos
  have hk_ge : k_lo ≤ k_loc := by
    have hnum : t * v * (A_loc + v) ≤ tR * vR * (A_hi + vR) := by
      have htv : t * v ≤ tR * vR := mul_le_mul htR hvR hv_pos.le (htL0.le.trans (htL.trans htR))
      exact mul_le_mul htv (by linarith only [hA_le, hvR]) (by linarith only [hA_loc_pos, hv_pos])
        (mul_nonneg (htL0.le.trans (htL.trans htR)) (hvL0.le.trans (hvL.trans hvR)))
    have hden : 2 * (1 + rLam_lo) ^ 2 ≤ 2 * (1 + Real.sqrt (2 * v / (1 - v))) ^ 2 := by
      have hsq : (1 + rLam_lo) ^ 2 ≤ (1 + Real.sqrt (2 * v / (1 - v))) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hrLl_b.2]) (by linarith only [hLl_le]) 2
      linarith only [hsq]
    have hdiv : t * v * (A_loc + v) / (2 * (1 + Real.sqrt (2 * v / (1 - v))) ^ 2) ≤
        tR * vR * (A_hi + vR) / (2 * (1 + rLam_lo) ^ 2) :=
      div_le_div₀ (mul_nonneg (mul_nonneg (htL0.le.trans (htL.trans htR)) (hvL0.le.trans (hvL.trans hvR)))
        (by linarith only [hA_hi_pos, hvL0, hvL, hvR])) hnum
        (mul_pos (by norm_num) (sq_pos_of_pos (by linarith only [hrLl_b.2]))) hden
    dsimp only [k_loc, k_lo]; linarith only [hLh_le, hdiv]
  have hk_loc_pos : 0 < k_loc := lt_of_lt_of_le hk_pos hk_ge
  have hw_le_A : w ≤ A_hi := by
    have hkd : 0 ≤ k_loc * d := mul_nonneg hk_loc_pos.le hd0
    linarith only [h2, hA_le, hkd]
  have hd_le_Aw : d ≤ (A_hi - w) / k_lo := by
    have h1' : k_lo * d ≤ A_hi - w := by
      have hkm := mul_le_mul_of_nonneg_right hk_ge hd0
      linarith only [h2, hA_le, hkm]
    exact (le_div_iff₀' hk_pos).mpr h1'
  -- Apply `sqrt_tangent_149` and distribute `√((1 - v) / v)`.
  have htan := sqrt_tangent_149 ht_pos hw0 hdB hh_b.1
  have h1' : 1 + w ≤ Real.sqrt ((1 - v) / v) *
      (h * (2 * t * v * (w + v) / (1 - v)) / t ^ 2 +
        t * w / (4 * h * (t + 2)) + (1 - h) * d / t ^ 2) := by
    have hlin : h * (2 * t * v * (w + v) / (1 - v) - d) / t ^ 2 +
        t * w / (4 * h * (t + 2)) + d / t ^ 2 =
        h * (2 * t * v * (w + v) / (1 - v)) / t ^ 2 +
        t * w / (4 * h * (t + 2)) + (1 - h) * d / t ^ 2 := by ring
    have hmul := mul_le_mul_of_nonneg_left (show
        Real.sqrt (w * (2 * t * v * (w + v) / (1 - v) - d) / (t ^ 2 + 2 * t)) + d / t ^ 2 ≤
        h * (2 * t * v * (w + v) / (1 - v)) / t ^ 2 + t * w / (4 * h * (t + 2)) + (1 - h) * d / t ^ 2 by
      linarith only [htan, hlin]) (Real.sqrt_nonneg ((1 - v) / v))
    exact h1.trans hmul
  -- Simplify Term 1: `√((1-v)/v) * (h * 2 t v (w + v) / (1 - v) / t²) = h * (2 √(v/(1-v)) / t) * (w + v)`.
  have hterm1 : Real.sqrt ((1 - v) / v) * (h * (2 * t * v * (w + v) / (1 - v)) / t ^ 2) ≤
      h * (2 * rZ0 / tL) * (w + vR) := by
    have hsq_id : Real.sqrt ((1 - v) / v) * (v / (1 - v)) = Real.sqrt (v / (1 - v)) := by
      have hv1m : 0 < v / (1 - v) := div_pos hv_pos (sub_pos.mpr hv_lt1)
      have hinv : (1 - v) / v = (v / (1 - v))⁻¹ := by field_simp [hv_pos.ne', (sub_pos.mpr hv_lt1).ne']
      rw [hinv, Real.sqrt_inv]
      have hrt_pos : 0 < Real.sqrt (v / (1 - v)) := Real.sqrt_pos.mpr hv1m
      calc (Real.sqrt (v / (1 - v)))⁻¹ * (v / (1 - v))
          = (Real.sqrt (v / (1 - v)))⁻¹ * (Real.sqrt (v / (1 - v)) * Real.sqrt (v / (1 - v))) := by
              rw [Real.mul_self_sqrt hv1m.le]
        _ = Real.sqrt (v / (1 - v)) := inv_mul_cancel_left₀ hrt_pos.ne' _
    have heq : Real.sqrt ((1 - v) / v) * (h * (2 * t * v * (w + v) / (1 - v)) / t ^ 2) =
        h * (2 * Real.sqrt (v / (1 - v)) / t) * (w + v) := by
      calc Real.sqrt ((1 - v) / v) * (h * (2 * t * v * (w + v) / (1 - v)) / t ^ 2)
          = h * (2 * (Real.sqrt ((1 - v) / v) * (v / (1 - v))) / t) * (w + v) := by
              field_simp [ht_pos.ne', (sub_pos.mpr hv_lt1).ne']
        _ = h * (2 * Real.sqrt (v / (1 - v)) / t) * (w + v) := by rw [hsq_id]
    rw [heq]
    have hZ_le : 2 * Real.sqrt (v / (1 - v)) / t ≤ 2 * rZ0 / tL := by
      have hnum : 2 * Real.sqrt (v / (1 - v)) ≤ 2 * rZ0 := by linarith only [hZ0_le]
      exact div_le_div₀ (by linarith only [hrZ0_b.2]) hnum htL0 htL
    have hmul1 : h * (2 * Real.sqrt (v / (1 - v)) / t) ≤ h * (2 * rZ0 / tL) :=
      mul_le_mul_of_nonneg_left hZ_le hh_b.1.le
    exact mul_le_mul hmul1 (by linarith only [hvR]) (by linarith only [hw0, hv_pos])
      (mul_nonneg hh_b.1.le (div_nonneg (by linarith only [hrZ0_b.2]) htL0.le))
  -- Term 2: `√((1-v)/v) * (t w / (4 h (t + 2))) ≤ (rR * tR / (4 h (tR + 2))) * w`.
  have hterm2 : Real.sqrt ((1 - v) / v) * (t * w / (4 * h * (t + 2))) ≤
      (rR * tR / (4 * h * (tR + 2))) * w := by
    have ht_mono : t / (t + 2) ≤ tR / (tR + 2) := by
      rw [div_le_div_iff₀ (by linarith only [ht_pos]) (by linarith only [ht_pos, htR])]; nlinarith only [htR]
    have hcoef : Real.sqrt ((1 - v) / v) * (t / (4 * h * (t + 2))) ≤ rR * tR / (4 * h * (tR + 2)) := by
      have h1'' : t / (4 * h * (t + 2)) ≤ tR / (4 * h * (tR + 2)) := by
        rw [show t / (4 * h * (t + 2)) = (1 / (4 * h)) * (t / (t + 2)) by rw [div_mul_div_comm, one_mul],
          show tR / (4 * h * (tR + 2)) = (1 / (4 * h)) * (tR / (tR + 2)) by rw [div_mul_div_comm, one_mul]]
        exact mul_le_mul_of_nonneg_left ht_mono (div_nonneg zero_le_one (by linarith only [hh_b.1]))
      have hmul := mul_le_mul hR_le h1''
        (div_nonneg ht_pos.le (mul_nonneg (by linarith only [hh_b.1]) (by linarith only [ht_pos]))) hrR_b.2
      have hrew : rR * (tR / (4 * h * (tR + 2))) = rR * tR / (4 * h * (tR + 2)) := by ring
      linarith only [hmul, hrew]
    have heq : Real.sqrt ((1 - v) / v) * (t * w / (4 * h * (t + 2))) =
        (Real.sqrt ((1 - v) / v) * (t / (4 * h * (t + 2)))) * w := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hcoef hw0
  -- Term 3: `√((1-v)/v) * ((1 - h) d / t²) ≤ (1 - h) * rR * (A_hi - w) / (k_lo * tL²)`.
  have hterm3 : Real.sqrt ((1 - v) / v) * ((1 - h) * d / t ^ 2) ≤
      (1 - h) * rR * (A_hi - w) / (k_lo * tL ^ 2) := by
    have h1mh : 0 ≤ 1 - h := sub_nonneg.mpr hh_b.2
    have hd_t2 : d / t ^ 2 ≤ ((A_hi - w) / k_lo) / tL ^ 2 :=
      div_le_div₀ (div_nonneg (sub_nonneg.mpr hw_le_A) hk_pos.le) hd_le_Aw (sq_pos_of_pos htL0)
        (pow_le_pow_left₀ htL0.le htL 2)
    have hmul := mul_le_mul hR_le (mul_le_mul_of_nonneg_left hd_t2 h1mh)
      (mul_nonneg h1mh (div_nonneg hd0 (sq_nonneg t))) hrR_b.2
    have hL : Real.sqrt ((1 - v) / v) * ((1 - h) * (d / t ^ 2)) =
        Real.sqrt ((1 - v) / v) * ((1 - h) * d / t ^ 2) := by ring
    have hR' : rR * ((1 - h) * (((A_hi - w) / k_lo) / tL ^ 2)) =
        (1 - h) * rR * (A_hi - w) / (k_lo * tL ^ 2) := by
      field_simp [hk_pos.ne', htL0.ne']
    linarith only [hmul, hL, hR']
  -- Combine into convex combination on `w ∈ [0, A_hi]`!
  have haff : 1 ≤ h * (2 * rZ0 / tL) * vR +
      (h * (2 * rZ0 / tL) + rR * tR / (4 * h * (tR + 2)) - 1) * w +
      (1 - h) * rR * (A_hi - w) / (k_lo * tL ^ 2) := by
    rw [mul_add, mul_add] at h1'
    linarith only [h1', hterm1, hterm2, hterm3]
  -- Multiply by `A_hi > 0`: RHS is `(A_hi - w) * L0 + w * LA < (A_hi - w) * 1 + w * 1 = A_hi`!
  let L0 : ℝ := h * (2 * rZ0 / tL) * vR + (1 - h) * rR * A_hi / (k_lo * tL ^ 2)
  let LA : ℝ := h * (2 * rZ0 / tL) * vR + (h * (2 * rZ0 / tL) + rR * tR / (4 * h * (tR + 2)) - 1) * A_hi
  have hconv : A_hi * (h * (2 * rZ0 / tL) * vR +
      (h * (2 * rZ0 / tL) + rR * tR / (4 * h * (tR + 2)) - 1) * w +
      (1 - h) * rR * (A_hi - w) / (k_lo * tL ^ 2)) =
      (A_hi - w) * L0 + w * LA := by
    dsimp only [L0, LA]; field_simp [hk_pos.ne', htL0.ne']; ring
  have hlt : (A_hi - w) * L0 + w * LA < A_hi := by
    have hL0_lt : L0 < 1 := hend0
    have hLA_lt : LA < 1 := hendA
    rcases hw0.eq_or_lt with rfl | hw_pos
    · rw [sub_zero, zero_mul, add_zero]; exact (mul_lt_iff_lt_one_right hA_pos).mpr hL0_lt
    · have h1'' : (A_hi - w) * L0 ≤ (A_hi - w) * 1 := mul_le_mul_of_nonneg_left hL0_lt.le (sub_nonneg.mpr hw_le_A)
      have h2'' : w * LA < w * 1 := mul_lt_mul_of_pos_left hLA_lt hw_pos
      linarith only [h1'', h2'']
  have hge := mul_le_mul_of_nonneg_left haff hA_pos.le
  rw [mul_one, hconv] at hge
  linarith only [hge, hlt]

/-- Small-`v` analytic bound (`PROOF_v149 §4`, `0 < v ≤ 3/40`): elementary algebra, zero boxes! -/
private lemma small_v_cert {v t w d : ℝ}
    (hv0 : 0 < v) (hv340 : v ≤ 3 / 40)
    (htlo : Real.sqrt 2 - 1 ≤ t) (_ht1 : t ≤ 1)
    (hw0 : 0 ≤ w) (hd0 : 0 ≤ d)
    (hw_le : w ≤ 2 * v / t)
    (hdB : d ≤ 2 * t * v * (w + v) / (1 - v))
    (h1 : 1 + w ≤ Real.sqrt ((1 - v) / v) *
      (Real.sqrt (w * (2 * t * v * (w + v) / (1 - v) - d) / (t ^ 2 + 2 * t)) + d / t ^ 2)) :
    False := by
  have ht_lo_num : (41421 / 100000 : ℝ) ≤ t := by
    have : (141421 / 100000 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have ht_pos : 0 < t := by linarith
  have hv_lt1 : v < 1 := by linarith
  -- First term: `√((1-v)/v) * √(w (B - d) / C) ≤ √(w (w + v)) ≤ w + v / 2`!
  have hterm1 : Real.sqrt ((1 - v) / v) *
      Real.sqrt (w * (2 * t * v * (w + v) / (1 - v) - d) / (t ^ 2 + 2 * t)) ≤ w + v / 2 := by
    have hinner : w * (2 * t * v * (w + v) / (1 - v) - d) / (t ^ 2 + 2 * t) ≤
        w * (v / (1 - v)) * (w + v) := by
      have h1' : w * (2 * t * v * (w + v) / (1 - v) - d) ≤ w * (2 * t * v * (w + v) / (1 - v)) :=
        mul_le_mul_of_nonneg_left (by linarith) hw0
      have h2' : w * (2 * t * v * (w + v) / (1 - v)) / (t ^ 2 + 2 * t) ≤
          w * (2 * t * v * (w + v) / (1 - v)) / (2 * t) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      have h3' : w * (2 * t * v * (w + v) / (1 - v)) / (2 * t) = w * (v / (1 - v)) * (w + v) := by
        field_simp [ht_pos.ne', (sub_pos.mpr hv_lt1).ne']
      exact (div_le_div_of_nonneg_right h1' (by positivity)).trans (h2'.trans_eq h3')
    have hprod : Real.sqrt ((1 - v) / v) *
        Real.sqrt (w * (2 * t * v * (w + v) / (1 - v) - d) / (t ^ 2 + 2 * t)) ≤
        Real.sqrt (w * (w + v)) := by
      have hmul : Real.sqrt ((1 - v) / v) *
          Real.sqrt (w * (2 * t * v * (w + v) / (1 - v) - d) / (t ^ 2 + 2 * t)) ≤
          Real.sqrt ((1 - v) / v) * Real.sqrt (w * (v / (1 - v)) * (w + v)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinner) (Real.sqrt_nonneg ((1 - v) / v))
      have heq : (1 - v) / v * (w * (v / (1 - v)) * (w + v)) = w * (w + v) := by
        field_simp [hv0.ne', (sub_pos.mpr hv_lt1).ne']
      have hrhs : Real.sqrt ((1 - v) / v) * Real.sqrt (w * (v / (1 - v)) * (w + v)) =
          Real.sqrt (w * (w + v)) := by
        rw [← Real.sqrt_mul (by positivity), heq]
      exact hmul.trans_eq hrhs
    have hle : Real.sqrt (w * (w + v)) ≤ w + v / 2 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg v]⟩
    exact hprod.trans hle
  -- Second term: `√((1-v)/v) * (d / t²) ≤ (2/t + 4/t²) * v * √(v / (1 - v))`.
  have hterm2 : Real.sqrt ((1 - v) / v) * (d / t ^ 2) ≤ (2 / t + 4 / t ^ 2) * v * Real.sqrt (v / (1 - v)) := by
    have hwv : w + v ≤ (2 / t + 1) * v := by
      have : (2 / t + 1) * v = 2 * v / t + v := by ring
      linarith
    have hd_bound : d / t ^ 2 ≤ (2 / t + 4 / t ^ 2) * v * (v / (1 - v)) := by
      have h1' : 2 * t * v * (w + v) / (1 - v) / t ^ 2 ≤
          2 * t * v * ((2 / t + 1) * v) / (1 - v) / t ^ 2 := by
        refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hwv (by positivity)) (sub_pos.mpr hv_lt1).le) (sq_nonneg _)
      have h2' : 2 * t * v * ((2 / t + 1) * v) / (1 - v) / t ^ 2 =
          (2 / t + 4 / t ^ 2) * v * (v / (1 - v)) := by
        field_simp [ht_pos.ne', (sub_pos.mpr hv_lt1).ne']; ring
      exact (div_le_div_of_nonneg_right hdB (sq_nonneg _)).trans (h1'.trans_eq h2')
    have hsq_id : Real.sqrt ((1 - v) / v) * (v / (1 - v)) = Real.sqrt (v / (1 - v)) := by
      have hv1m : 0 < v / (1 - v) := div_pos hv0 (sub_pos.mpr hv_lt1)
      have hinv : (1 - v) / v = (v / (1 - v))⁻¹ := by field_simp [hv0.ne', (sub_pos.mpr hv_lt1).ne']
      rw [hinv, Real.sqrt_inv]
      have hrt_pos : 0 < Real.sqrt (v / (1 - v)) := Real.sqrt_pos.mpr hv1m
      calc (Real.sqrt (v / (1 - v)))⁻¹ * (v / (1 - v))
          = (Real.sqrt (v / (1 - v)))⁻¹ * (Real.sqrt (v / (1 - v)) * Real.sqrt (v / (1 - v))) := by
              rw [Real.mul_self_sqrt hv1m.le]
        _ = Real.sqrt (v / (1 - v)) := inv_mul_cancel_left₀ hrt_pos.ne' _
    have hmul := mul_le_mul_of_nonneg_left hd_bound (Real.sqrt_nonneg ((1 - v) / v))
    have heq : Real.sqrt ((1 - v) / v) * ((2 / t + 4 / t ^ 2) * v * (v / (1 - v))) =
        (2 / t + 4 / t ^ 2) * v * (Real.sqrt ((1 - v) / v) * (v / (1 - v))) := by ring
    rwa [heq, hsq_id] at hmul
  -- Evaluate numerically at `v ≤ 3/40`, `t ≥ 41421/100000`: `v/2 + (2/t + 4/t²) v √(v/(1-v)) < 1`!
  have h1' : 1 ≤ v / 2 + (2 / t + 4 / t ^ 2) * v * Real.sqrt (v / (1 - v)) := by
    rw [mul_add] at h1; linarith only [h1, hterm1, hterm2]
  have hrt_hi : Real.sqrt (v / (1 - v)) ≤ (285 / 1000 : ℝ) := by
    have h1'' : v / (1 - v) ≤ (3 / 37 : ℝ) := by
      rw [div_le_div_iff₀ (sub_pos.mpr hv_lt1) (by norm_num)]; linarith
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [show (3 / 37 : ℝ) ≤ (285 / 1000) ^ 2 by norm_num]⟩
  have hcoef_hi : 2 / t + 4 / t ^ 2 ≤ (29 : ℝ) := by
    have h1'' : 2 / t ≤ 2 / (41421 / 100000 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht_lo_num
    have h2'' : 4 / t ^ 2 ≤ 4 / (41421 / 100000 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) ht_lo_num 2)
    linarith [show 2 / (41421 / 100000 : ℝ) + 4 / (41421 / 100000 : ℝ) ^ 2 ≤ 29 by norm_num]
  have hmul_hi : (2 / t + 4 / t ^ 2) * v * Real.sqrt (v / (1 - v)) ≤ 29 * (3 / 40) * (285 / 1000) := by
    have hm1 := mul_le_mul hcoef_hi hv340 hv0.le (by norm_num)
    exact mul_le_mul hm1 hrt_hi (Real.sqrt_nonneg _) (by norm_num)
  linarith [show (3 / 40 : ℝ) / 2 + 29 * (3 / 40) * (285 / 1000) < 1 by norm_num]

private theorem s149_box_0 {v t w d : ℝ}
    (hvL : (3 / 40 : ℝ) ≤ v) (hvR : v ≤ (23 / 125 : ℝ)) (htL : (41421 / 100000 : ℝ) ≤ t) (htR : t ≤ (111421 / 200000 : ℝ))
    (hw0 : 0 ≤ w) (hd0 : 0 ≤ d)
    (hdB : d ≤ 2 * t * v * (w + v) / (1 - v))
    (h1 : 1 + w ≤ Real.sqrt ((1 - v) / v) *
      (Real.sqrt (w * (2 * t * v * (w + v) / (1 - v) - d) / (t ^ 2 + 2 * t)) + d / t ^ 2))
    (h2 : w + (1 - Real.sqrt (2 * v / (1 - v)) -
      t * v * (t + 1 / t - 2 / (1 - v) + v) / (2 * (1 + Real.sqrt (2 * v / (1 - v))) ^ 2)) * d ≤
      t + 1 / t - 2 / (1 - v))
    (hA : 0 < t + 1 / t - 2 / (1 - v)) : False := by
  by_cases h_1 : t ≤ (194263 / 400000 : ℝ)
  ·
    by_cases h_2 : v ≤ (259 / 2000 : ℝ)
    ·
      exact leaf_tan (vL := (3 / 40 : ℝ)) (vR := (259 / 2000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (194263 / 400000 : ℝ)) (rR := (230155 / 65536 : ℝ)) (rZ0 := (50555 / 131072 : ℝ)) (rLam_hi := (71495 / 131072 : ℝ)) (rLam_lo := (105563 / 262144 : ℝ)) (h := (1 : ℝ)) hvL h_2 htL h_1 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (259 / 2000 : ℝ) ≤ v := le_of_not_ge h_2
      by_cases h_3 : t ≤ (359947 / 800000 : ℝ)
      ·
        by_cases h_4 : v ≤ (627 / 4000 : ℝ)
        ·
          exact leaf_tan (vL := (259 / 2000 : ℝ)) (vR := (627 / 4000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (359947 / 800000 : ℝ)) (rR := (679657 / 262144 : ℝ)) (rZ0 := (113023 / 262144 : ℝ)) (rLam_hi := (159839 / 262144 : ℝ)) (rLam_lo := (142989 / 262144 : ℝ)) (h := (1 : ℝ)) h_2' h_4 htL h_3 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (627 / 4000 : ℝ) ≤ v := le_of_not_ge h_4
          by_cases h_5 : t ≤ (138263 / 320000 : ℝ)
          ·
            by_cases h_6 : v ≤ (1363 / 8000 : ℝ)
            ·
              exact leaf_tan (vL := (627 / 4000 : ℝ)) (vR := (1363 / 8000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (138263 / 320000 : ℝ)) (rR := (38001 / 16384 : ℝ)) (rZ0 := (118797 / 262144 : ℝ)) (rLam_hi := (168003 / 262144 : ℝ)) (rLam_lo := (79919 / 131072 : ℝ)) (h := (1 : ℝ)) h_4' h_6 htL h_5 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (1363 / 8000 : ℝ) ≤ v := le_of_not_ge h_6
              exact leaf_tan (vL := (1363 / 8000 : ℝ)) (vR := (23 / 125 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (138263 / 320000 : ℝ)) (rR := (578467 / 262144 : ℝ)) (rZ0 := (62241 / 131072 : ℝ)) (rLam_hi := (176043 / 262144 : ℝ)) (rLam_lo := (84001 / 131072 : ℝ)) (h := (99 / 100 : ℝ)) h_6' hvR htL h_5 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (138263 / 320000 : ℝ) ≤ t := le_of_not_ge h_5
            exact leaf_tan (vL := (627 / 4000 : ℝ)) (vR := (23 / 125 : ℝ)) (tL := (138263 / 320000 : ℝ)) (tR := (359947 / 800000 : ℝ)) (rR := (38001 / 16384 : ℝ)) (rZ0 := (62241 / 131072 : ℝ)) (rLam_hi := (176043 / 262144 : ℝ)) (rLam_lo := (79919 / 131072 : ℝ)) (h := (1 : ℝ)) h_4' hvR h_5' h_3 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (359947 / 800000 : ℝ) ≤ t := le_of_not_ge h_3
        exact leaf_tan (vL := (259 / 2000 : ℝ)) (vR := (23 / 125 : ℝ)) (tL := (359947 / 800000 : ℝ)) (tR := (194263 / 400000 : ℝ)) (rR := (679657 / 262144 : ℝ)) (rZ0 := (62241 / 131072 : ℝ)) (rLam_hi := (176043 / 262144 : ℝ)) (rLam_lo := (142989 / 262144 : ℝ)) (h := (1 : ℝ)) h_2' hvR h_3' h_1 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (194263 / 400000 : ℝ) ≤ t := le_of_not_ge h_1
    exact leaf_tan (vL := (3 / 40 : ℝ)) (vR := (23 / 125 : ℝ)) (tL := (194263 / 400000 : ℝ)) (tR := (111421 / 200000 : ℝ)) (rR := (230155 / 65536 : ℝ)) (rZ0 := (62241 / 131072 : ℝ)) (rLam_hi := (176043 / 262144 : ℝ)) (rLam_lo := (105563 / 262144 : ℝ)) (h := (1 : ℝ)) hvL hvR h_1' htR hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem s149_box_1 {v t w d : ℝ}
    (hvL : (23 / 125 : ℝ) ≤ v) (hvR : v ≤ (477 / 2000 : ℝ)) (htL : (41421 / 100000 : ℝ) ≤ t) (htR : t ≤ (194263 / 400000 : ℝ))
    (hw0 : 0 ≤ w) (hd0 : 0 ≤ d)
    (hdB : d ≤ 2 * t * v * (w + v) / (1 - v))
    (h1 : 1 + w ≤ Real.sqrt ((1 - v) / v) *
      (Real.sqrt (w * (2 * t * v * (w + v) / (1 - v) - d) / (t ^ 2 + 2 * t)) + d / t ^ 2))
    (h2 : w + (1 - Real.sqrt (2 * v / (1 - v)) -
      t * v * (t + 1 / t - 2 / (1 - v) + v) / (2 * (1 + Real.sqrt (2 * v / (1 - v))) ^ 2)) * d ≤
      t + 1 / t - 2 / (1 - v))
    (hA : 0 < t + 1 / t - 2 / (1 - v)) : False := by
  by_cases h_1 : t ≤ (359947 / 800000 : ℝ)
  ·
    by_cases h_2 : v ≤ (169 / 800 : ℝ)
    ·
      by_cases h_3 : t ≤ (138263 / 320000 : ℝ)
      ·
        by_cases h_4 : v ≤ (1581 / 8000 : ℝ)
        ·
          exact leaf_tan (vL := (23 / 125 : ℝ)) (vR := (1581 / 8000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (138263 / 320000 : ℝ)) (rR := (34503 / 16384 : ℝ)) (rZ0 := (130099 / 262144 : ℝ)) (rLam_hi := (45997 / 65536 : ℝ)) (rLam_lo := (88021 / 131072 : ℝ)) (h := (97 / 100 : ℝ)) hvL h_4 htL h_3 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (1581 / 8000 : ℝ) ≤ v := le_of_not_ge h_4
          by_cases h_5 : t ≤ (1354051 / 3200000 : ℝ)
          ·
            by_cases h_6 : v ≤ (3271 / 16000 : ℝ)
            ·
              exact leaf_tan (vL := (1581 / 8000 : ℝ)) (vR := (3271 / 16000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (1354051 / 3200000 : ℝ)) (rR := (132053 / 65536 : ℝ)) (rZ0 := (16611 / 32768 : ℝ)) (rLam_hi := (187931 / 262144 : ℝ)) (rLam_lo := (183987 / 262144 : ℝ)) (h := (49 / 50 : ℝ)) h_4' h_6 htL h_5 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (3271 / 16000 : ℝ) ≤ v := le_of_not_ge h_6
              exact leaf_tan (vL := (3271 / 16000 : ℝ)) (vR := (169 / 800 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (1354051 / 3200000 : ℝ)) (rR := (517127 / 262144 : ℝ)) (rZ0 := (67833 / 131072 : ℝ)) (rLam_hi := (47965 / 65536 : ℝ)) (rLam_lo := (93965 / 131072 : ℝ)) (h := (97 / 100 : ℝ)) h_6' h_2 htL h_5 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (1354051 / 3200000 : ℝ) ≤ t := le_of_not_ge h_5
            exact leaf_tan (vL := (1581 / 8000 : ℝ)) (vR := (169 / 800 : ℝ)) (tL := (1354051 / 3200000 : ℝ)) (tR := (138263 / 320000 : ℝ)) (rR := (132053 / 65536 : ℝ)) (rZ0 := (67833 / 131072 : ℝ)) (rLam_hi := (47965 / 65536 : ℝ)) (rLam_lo := (183987 / 262144 : ℝ)) (h := (1 : ℝ)) h_4' h_2 h_5' h_3 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (138263 / 320000 : ℝ) ≤ t := le_of_not_ge h_3
        exact leaf_tan (vL := (23 / 125 : ℝ)) (vR := (169 / 800 : ℝ)) (tL := (138263 / 320000 : ℝ)) (tR := (359947 / 800000 : ℝ)) (rR := (34503 / 16384 : ℝ)) (rZ0 := (67833 / 131072 : ℝ)) (rLam_hi := (47965 / 65536 : ℝ)) (rLam_lo := (88021 / 131072 : ℝ)) (h := (1 : ℝ)) hvL h_2 h_3' h_1 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (169 / 800 : ℝ) ≤ v := le_of_not_ge h_2
      by_cases h_3 : t ≤ (138263 / 320000 : ℝ)
      ·
        by_cases h_4 : v ≤ (1799 / 8000 : ℝ)
        ·
          by_cases h_5 : t ≤ (1354051 / 3200000 : ℝ)
          ·
            by_cases h_6 : v ≤ (3489 / 16000 : ℝ)
            ·
              exact leaf_tan (vL := (169 / 800 : ℝ)) (vR := (3489 / 16000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (1354051 / 3200000 : ℝ)) (rR := (253269 / 131072 : ℝ)) (rZ0 := (138435 / 262144 : ℝ)) (rLam_hi := (3059 / 4096 : ℝ)) (rLam_lo := (191859 / 262144 : ℝ)) (h := (97 / 100 : ℝ)) h_2' h_6 htL h_5 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (3489 / 16000 : ℝ) ≤ v := le_of_not_ge h_6
              by_cases h_7 : t ≤ (2679523 / 6400000 : ℝ)
              ·
                by_cases h_8 : v ≤ (7087 / 32000 : ℝ)
                ·
                  exact leaf_tan (vL := (3489 / 16000 : ℝ)) (vR := (7087 / 32000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (2679523 / 6400000 : ℝ)) (rR := (496405 / 262144 : ℝ)) (rZ0 := (139817 / 262144 : ℝ)) (rLam_hi := (197731 / 262144 : ℝ)) (rLam_lo := (195775 / 262144 : ℝ)) (h := (49 / 50 : ℝ)) h_6' h_8 htL h_7 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                · have h_8' : (7087 / 32000 : ℝ) ≤ v := le_of_not_ge h_8
                  exact leaf_tan (vL := (7087 / 32000 : ℝ)) (vR := (1799 / 8000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (2679523 / 6400000 : ℝ)) (rR := (245749 / 131072 : ℝ)) (rZ0 := (141197 / 262144 : ℝ)) (rLam_hi := (199683 / 262144 : ℝ)) (rLam_lo := (98865 / 131072 : ℝ)) (h := (49 / 50 : ℝ)) h_8' h_4 htL h_7 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              · have h_7' : (2679523 / 6400000 : ℝ) ≤ t := le_of_not_ge h_7
                exact leaf_tan (vL := (3489 / 16000 : ℝ)) (vR := (1799 / 8000 : ℝ)) (tL := (2679523 / 6400000 : ℝ)) (tR := (1354051 / 3200000 : ℝ)) (rR := (496405 / 262144 : ℝ)) (rZ0 := (141197 / 262144 : ℝ)) (rLam_hi := (199683 / 262144 : ℝ)) (rLam_lo := (195775 / 262144 : ℝ)) (h := (1 : ℝ)) h_6' h_4 h_7' h_5 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (1354051 / 3200000 : ℝ) ≤ t := le_of_not_ge h_5
            exact leaf_tan (vL := (169 / 800 : ℝ)) (vR := (1799 / 8000 : ℝ)) (tL := (1354051 / 3200000 : ℝ)) (tR := (138263 / 320000 : ℝ)) (rR := (253269 / 131072 : ℝ)) (rZ0 := (141197 / 262144 : ℝ)) (rLam_hi := (199683 / 262144 : ℝ)) (rLam_lo := (191859 / 262144 : ℝ)) (h := (1 : ℝ)) h_2' h_4 h_5' h_3 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (1799 / 8000 : ℝ) ≤ v := le_of_not_ge h_4
          by_cases h_5 : t ≤ (1354051 / 3200000 : ℝ)
          ·
            by_cases h_6 : v ≤ (3707 / 16000 : ℝ)
            ·
              by_cases h_7 : t ≤ (2679523 / 6400000 : ℝ)
              ·
                by_cases h_8 : v ≤ (1461 / 6400 : ℝ)
                ·
                  exact leaf_tan (vL := (1799 / 8000 : ℝ)) (vR := (1461 / 6400 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (2679523 / 6400000 : ℝ)) (rR := (243347 / 131072 : ℝ)) (rZ0 := (8911 / 16384 : ℝ)) (rLam_hi := (201633 / 262144 : ℝ)) (rLam_lo := (99841 / 131072 : ℝ)) (h := (49 / 50 : ℝ)) h_4' h_8 htL h_7 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                · have h_8' : (1461 / 6400 : ℝ) ≤ v := le_of_not_ge h_8
                  exact leaf_tan (vL := (1461 / 6400 : ℝ)) (vR := (3707 / 16000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (2679523 / 6400000 : ℝ)) (rR := (240993 / 131072 : ℝ)) (rZ0 := (71977 / 131072 : ℝ)) (rLam_hi := (101791 / 131072 : ℝ)) (rLam_lo := (6301 / 8192 : ℝ)) (h := (49 / 50 : ℝ)) h_8' h_6 htL h_7 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              · have h_7' : (2679523 / 6400000 : ℝ) ≤ t := le_of_not_ge h_7
                exact leaf_tan (vL := (1799 / 8000 : ℝ)) (vR := (3707 / 16000 : ℝ)) (tL := (2679523 / 6400000 : ℝ)) (tR := (1354051 / 3200000 : ℝ)) (rR := (243347 / 131072 : ℝ)) (rZ0 := (71977 / 131072 : ℝ)) (rLam_hi := (101791 / 131072 : ℝ)) (rLam_lo := (99841 / 131072 : ℝ)) (h := (1 : ℝ)) h_4' h_6 h_7' h_5 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (3707 / 16000 : ℝ) ≤ v := le_of_not_ge h_6
              by_cases h_7 : t ≤ (2679523 / 6400000 : ℝ)
              ·
                by_cases h_8 : v ≤ (7523 / 32000 : ℝ)
                ·
                  exact leaf_tan (vL := (3707 / 16000 : ℝ)) (vR := (7523 / 32000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (2679523 / 6400000 : ℝ)) (rR := (477373 / 262144 : ℝ)) (rZ0 := (145331 / 262144 : ℝ)) (rLam_hi := (205529 / 262144 : ℝ)) (rLam_lo := (203581 / 262144 : ℝ)) (h := (97 / 100 : ℝ)) h_6' h_8 htL h_7 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                · have h_8' : (7523 / 32000 : ℝ) ≤ v := le_of_not_ge h_8
                  exact leaf_tan (vL := (7523 / 32000 : ℝ)) (vR := (477 / 2000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (2679523 / 6400000 : ℝ)) (rR := (472851 / 262144 : ℝ)) (rZ0 := (146707 / 262144 : ℝ)) (rLam_hi := (207475 / 262144 : ℝ)) (rLam_lo := (25691 / 32768 : ℝ)) (h := (97 / 100 : ℝ)) h_8' hvR htL h_7 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              · have h_7' : (2679523 / 6400000 : ℝ) ≤ t := le_of_not_ge h_7
                exact leaf_tan (vL := (3707 / 16000 : ℝ)) (vR := (477 / 2000 : ℝ)) (tL := (2679523 / 6400000 : ℝ)) (tR := (1354051 / 3200000 : ℝ)) (rR := (477373 / 262144 : ℝ)) (rZ0 := (146707 / 262144 : ℝ)) (rLam_hi := (207475 / 262144 : ℝ)) (rLam_lo := (203581 / 262144 : ℝ)) (h := (1 : ℝ)) h_6' hvR h_7' h_5 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (1354051 / 3200000 : ℝ) ≤ t := le_of_not_ge h_5
            exact leaf_tan (vL := (1799 / 8000 : ℝ)) (vR := (477 / 2000 : ℝ)) (tL := (1354051 / 3200000 : ℝ)) (tR := (138263 / 320000 : ℝ)) (rR := (243347 / 131072 : ℝ)) (rZ0 := (146707 / 262144 : ℝ)) (rLam_hi := (207475 / 262144 : ℝ)) (rLam_lo := (99841 / 131072 : ℝ)) (h := (1 : ℝ)) h_4' hvR h_5' h_3 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (138263 / 320000 : ℝ) ≤ t := le_of_not_ge h_3
        exact leaf_tan (vL := (169 / 800 : ℝ)) (vR := (477 / 2000 : ℝ)) (tL := (138263 / 320000 : ℝ)) (tR := (359947 / 800000 : ℝ)) (rR := (253269 / 131072 : ℝ)) (rZ0 := (146707 / 262144 : ℝ)) (rLam_hi := (207475 / 262144 : ℝ)) (rLam_lo := (191859 / 262144 : ℝ)) (h := (1 : ℝ)) h_2' hvR h_3' h_1 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (359947 / 800000 : ℝ) ≤ t := le_of_not_ge h_1
    exact leaf_tan (vL := (23 / 125 : ℝ)) (vR := (477 / 2000 : ℝ)) (tL := (359947 / 800000 : ℝ)) (tR := (194263 / 400000 : ℝ)) (rR := (34503 / 16384 : ℝ)) (rZ0 := (146707 / 262144 : ℝ)) (rLam_hi := (207475 / 262144 : ℝ)) (rLam_lo := (88021 / 131072 : ℝ)) (h := (1 : ℝ)) hvL hvR h_1' htR hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem s149_box_2 {v t w d : ℝ}
    (hvL : (477 / 2000 : ℝ) ≤ v) (hvR : v ≤ (1063 / 4000 : ℝ)) (htL : (41421 / 100000 : ℝ) ≤ t) (htR : t ≤ (359947 / 800000 : ℝ))
    (hw0 : 0 ≤ w) (hd0 : 0 ≤ d)
    (hdB : d ≤ 2 * t * v * (w + v) / (1 - v))
    (h1 : 1 + w ≤ Real.sqrt ((1 - v) / v) *
      (Real.sqrt (w * (2 * t * v * (w + v) / (1 - v) - d) / (t ^ 2 + 2 * t)) + d / t ^ 2))
    (h2 : w + (1 - Real.sqrt (2 * v / (1 - v)) -
      t * v * (t + 1 / t - 2 / (1 - v) + v) / (2 * (1 + Real.sqrt (2 * v / (1 - v))) ^ 2)) * d ≤
      t + 1 / t - 2 / (1 - v))
    (hA : 0 < t + 1 / t - 2 / (1 - v)) : False := by
  by_cases h_1 : t ≤ (138263 / 320000 : ℝ)
  ·
    by_cases h_2 : v ≤ (2017 / 8000 : ℝ)
    ·
      by_cases h_3 : t ≤ (1354051 / 3200000 : ℝ)
      ·
        by_cases h_4 : v ≤ (157 / 640 : ℝ)
        ·
          by_cases h_5 : t ≤ (2679523 / 6400000 : ℝ)
          ·
            by_cases h_6 : v ≤ (7741 / 32000 : ℝ)
            ·
              exact leaf_tan (vL := (477 / 2000 : ℝ)) (vR := (7741 / 32000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (2679523 / 6400000 : ℝ)) (rR := (468415 / 262144 : ℝ)) (rZ0 := (74041 / 131072 : ℝ)) (rLam_hi := (52355 / 65536 : ℝ)) (rLam_lo := (103737 / 131072 : ℝ)) (h := (97 / 100 : ℝ)) hvL h_6 htL h_5 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (7741 / 32000 : ℝ) ≤ v := le_of_not_ge h_6
              exact leaf_tan (vL := (7741 / 32000 : ℝ)) (vR := (157 / 640 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (2679523 / 6400000 : ℝ)) (rR := (7251 / 4096 : ℝ)) (rZ0 := (149457 / 262144 : ℝ)) (rLam_hi := (211365 / 262144 : ℝ)) (rLam_lo := (209419 / 262144 : ℝ)) (h := (49 / 50 : ℝ)) h_6' h_4 htL h_5 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (2679523 / 6400000 : ℝ) ≤ t := le_of_not_ge h_5
            exact leaf_tan (vL := (477 / 2000 : ℝ)) (vR := (157 / 640 : ℝ)) (tL := (2679523 / 6400000 : ℝ)) (tR := (1354051 / 3200000 : ℝ)) (rR := (468415 / 262144 : ℝ)) (rZ0 := (149457 / 262144 : ℝ)) (rLam_hi := (211365 / 262144 : ℝ)) (rLam_lo := (103737 / 131072 : ℝ)) (h := (1 : ℝ)) hvL h_4 h_5' h_3 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (157 / 640 : ℝ) ≤ v := le_of_not_ge h_4
          by_cases h_5 : t ≤ (2679523 / 6400000 : ℝ)
          ·
            by_cases h_6 : v ≤ (7959 / 32000 : ℝ)
            ·
              exact leaf_tan (vL := (157 / 640 : ℝ)) (vR := (7959 / 32000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (2679523 / 6400000 : ℝ)) (rR := (459795 / 262144 : ℝ)) (rZ0 := (9427 / 16384 : ℝ)) (rLam_hi := (213309 / 262144 : ℝ)) (rLam_lo := (52841 / 65536 : ℝ)) (h := (49 / 50 : ℝ)) h_4' h_6 htL h_5 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (7959 / 32000 : ℝ) ≤ v := le_of_not_ge h_6
              exact leaf_tan (vL := (7959 / 32000 : ℝ)) (vR := (2017 / 8000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (2679523 / 6400000 : ℝ)) (rR := (113901 / 65536 : ℝ)) (rZ0 := (152207 / 262144 : ℝ)) (rLam_hi := (215253 / 262144 : ℝ)) (rLam_lo := (53327 / 65536 : ℝ)) (h := (49 / 50 : ℝ)) h_6' h_2 htL h_5 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (2679523 / 6400000 : ℝ) ≤ t := le_of_not_ge h_5
            exact leaf_tan (vL := (157 / 640 : ℝ)) (vR := (2017 / 8000 : ℝ)) (tL := (2679523 / 6400000 : ℝ)) (tR := (1354051 / 3200000 : ℝ)) (rR := (459795 / 262144 : ℝ)) (rZ0 := (152207 / 262144 : ℝ)) (rLam_hi := (215253 / 262144 : ℝ)) (rLam_lo := (52841 / 65536 : ℝ)) (h := (1 : ℝ)) h_4' h_2 h_5' h_3 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (1354051 / 3200000 : ℝ) ≤ t := le_of_not_ge h_3
        exact leaf_tan (vL := (477 / 2000 : ℝ)) (vR := (2017 / 8000 : ℝ)) (tL := (1354051 / 3200000 : ℝ)) (tR := (138263 / 320000 : ℝ)) (rR := (468415 / 262144 : ℝ)) (rZ0 := (152207 / 262144 : ℝ)) (rLam_hi := (215253 / 262144 : ℝ)) (rLam_lo := (103737 / 131072 : ℝ)) (h := (1 : ℝ)) hvL h_2 h_3' h_1 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (2017 / 8000 : ℝ) ≤ v := le_of_not_ge h_2
      by_cases h_3 : t ≤ (1354051 / 3200000 : ℝ)
      ·
        by_cases h_4 : v ≤ (4143 / 16000 : ℝ)
        ·
          by_cases h_5 : t ≤ (2679523 / 6400000 : ℝ)
          ·
            by_cases h_6 : v ≤ (8177 / 32000 : ℝ)
            ·
              exact leaf_tan (vL := (2017 / 8000 : ℝ)) (vR := (8177 / 32000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (2679523 / 6400000 : ℝ)) (rR := (451489 / 262144 : ℝ)) (rZ0 := (76791 / 131072 : ℝ)) (rLam_hi := (217197 / 262144 : ℝ)) (rLam_lo := (53813 / 65536 : ℝ)) (h := (49 / 50 : ℝ)) h_2' h_6 htL h_5 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (8177 / 32000 : ℝ) ≤ v := le_of_not_ge h_6
              exact leaf_tan (vL := (8177 / 32000 : ℝ)) (vR := (4143 / 16000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (2679523 / 6400000 : ℝ)) (rR := (447447 / 262144 : ℝ)) (rZ0 := (154957 / 262144 : ℝ)) (rLam_hi := (109571 / 131072 : ℝ)) (rLam_lo := (54299 / 65536 : ℝ)) (h := (49 / 50 : ℝ)) h_6' h_4 htL h_5 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (2679523 / 6400000 : ℝ) ≤ t := le_of_not_ge h_5
            exact leaf_tan (vL := (2017 / 8000 : ℝ)) (vR := (4143 / 16000 : ℝ)) (tL := (2679523 / 6400000 : ℝ)) (tR := (1354051 / 3200000 : ℝ)) (rR := (451489 / 262144 : ℝ)) (rZ0 := (154957 / 262144 : ℝ)) (rLam_hi := (109571 / 131072 : ℝ)) (rLam_lo := (53813 / 65536 : ℝ)) (h := (1 : ℝ)) h_2' h_4 h_5' h_3 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (4143 / 16000 : ℝ) ≤ v := le_of_not_ge h_4
          by_cases h_5 : t ≤ (2679523 / 6400000 : ℝ)
          ·
            by_cases h_6 : v ≤ (1679 / 6400 : ℝ)
            ·
              exact leaf_tan (vL := (4143 / 16000 : ℝ)) (vR := (1679 / 6400 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (2679523 / 6400000 : ℝ)) (rR := (110869 / 65536 : ℝ)) (rZ0 := (156333 / 262144 : ℝ)) (rLam_hi := (6909 / 8192 : ℝ)) (rLam_lo := (219141 / 262144 : ℝ)) (h := (99 / 100 : ℝ)) h_4' h_6 htL h_5 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (1679 / 6400 : ℝ) ≤ v := le_of_not_ge h_6
              exact leaf_tan (vL := (1679 / 6400 : ℝ)) (vR := (1063 / 4000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (2679523 / 6400000 : ℝ)) (rR := (219787 / 131072 : ℝ)) (rZ0 := (157709 / 262144 : ℝ)) (rLam_hi := (111517 / 131072 : ℝ)) (rLam_lo := (221087 / 262144 : ℝ)) (h := (99 / 100 : ℝ)) h_6' hvR htL h_5 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (2679523 / 6400000 : ℝ) ≤ t := le_of_not_ge h_5
            exact leaf_tan (vL := (4143 / 16000 : ℝ)) (vR := (1063 / 4000 : ℝ)) (tL := (2679523 / 6400000 : ℝ)) (tR := (1354051 / 3200000 : ℝ)) (rR := (110869 / 65536 : ℝ)) (rZ0 := (157709 / 262144 : ℝ)) (rLam_hi := (111517 / 131072 : ℝ)) (rLam_lo := (219141 / 262144 : ℝ)) (h := (1 : ℝ)) h_4' hvR h_5' h_3 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (1354051 / 3200000 : ℝ) ≤ t := le_of_not_ge h_3
        exact leaf_tan (vL := (2017 / 8000 : ℝ)) (vR := (1063 / 4000 : ℝ)) (tL := (1354051 / 3200000 : ℝ)) (tR := (138263 / 320000 : ℝ)) (rR := (451489 / 262144 : ℝ)) (rZ0 := (157709 / 262144 : ℝ)) (rLam_hi := (111517 / 131072 : ℝ)) (rLam_lo := (53813 / 65536 : ℝ)) (h := (1 : ℝ)) h_2' hvR h_3' h_1 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (138263 / 320000 : ℝ) ≤ t := le_of_not_ge h_1
    exact leaf_tan (vL := (477 / 2000 : ℝ)) (vR := (1063 / 4000 : ℝ)) (tL := (138263 / 320000 : ℝ)) (tR := (359947 / 800000 : ℝ)) (rR := (468415 / 262144 : ℝ)) (rZ0 := (157709 / 262144 : ℝ)) (rLam_hi := (111517 / 131072 : ℝ)) (rLam_lo := (103737 / 131072 : ℝ)) (h := (1 : ℝ)) hvL hvR h_1' htR hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem s149_box_3 {v t w d : ℝ}
    (hvL : (1063 / 4000 : ℝ) ≤ v) (hvR : v ≤ (293 / 1000 : ℝ)) (htL : (41421 / 100000 : ℝ) ≤ t) (htR : t ≤ (359947 / 800000 : ℝ))
    (hw0 : 0 ≤ w) (hd0 : 0 ≤ d)
    (hdB : d ≤ 2 * t * v * (w + v) / (1 - v))
    (h1 : 1 + w ≤ Real.sqrt ((1 - v) / v) *
      (Real.sqrt (w * (2 * t * v * (w + v) / (1 - v) - d) / (t ^ 2 + 2 * t)) + d / t ^ 2))
    (h2 : w + (1 - Real.sqrt (2 * v / (1 - v)) -
      t * v * (t + 1 / t - 2 / (1 - v) + v) / (2 * (1 + Real.sqrt (2 * v / (1 - v))) ^ 2)) * d ≤
      t + 1 / t - 2 / (1 - v))
    (hA : 0 < t + 1 / t - 2 / (1 - v)) : False := by
  by_cases h_1 : t ≤ (138263 / 320000 : ℝ)
  ·
    by_cases h_2 : v ≤ (447 / 1600 : ℝ)
    ·
      by_cases h_3 : t ≤ (1354051 / 3200000 : ℝ)
      ·
        by_cases h_4 : v ≤ (4361 / 16000 : ℝ)
        ·
          exact leaf_tan (vL := (1063 / 4000 : ℝ)) (vR := (4361 / 16000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (1354051 / 3200000 : ℝ)) (rR := (217869 / 131072 : ℝ)) (rZ0 := (10029 / 16384 : ℝ)) (rLam_hi := (113465 / 131072 : ℝ)) (rLam_lo := (223033 / 262144 : ℝ)) (h := (49 / 50 : ℝ)) hvL h_4 htL h_3 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (4361 / 16000 : ℝ) ≤ v := le_of_not_ge h_4
          exact leaf_tan (vL := (4361 / 16000 : ℝ)) (vR := (447 / 1600 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (1354051 / 3200000 : ℝ)) (rR := (214129 / 131072 : ℝ)) (rZ0 := (163223 / 262144 : ℝ)) (rLam_hi := (230831 / 262144 : ℝ)) (rLam_lo := (226929 / 262144 : ℝ)) (h := (99 / 100 : ℝ)) h_4' h_2 htL h_3 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (1354051 / 3200000 : ℝ) ≤ t := le_of_not_ge h_3
        exact leaf_tan (vL := (1063 / 4000 : ℝ)) (vR := (447 / 1600 : ℝ)) (tL := (1354051 / 3200000 : ℝ)) (tR := (138263 / 320000 : ℝ)) (rR := (217869 / 131072 : ℝ)) (rZ0 := (163223 / 262144 : ℝ)) (rLam_hi := (230831 / 262144 : ℝ)) (rLam_lo := (223033 / 262144 : ℝ)) (h := (1 : ℝ)) hvL h_2 h_3' h_1 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (447 / 1600 : ℝ) ≤ v := le_of_not_ge h_2
      by_cases h_3 : t ≤ (1354051 / 3200000 : ℝ)
      ·
        by_cases h_4 : v ≤ (4579 / 16000 : ℝ)
        ·
          exact leaf_tan (vL := (447 / 1600 : ℝ)) (vR := (4579 / 16000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (1354051 / 3200000 : ℝ)) (rR := (421019 / 262144 : ℝ)) (rZ0 := (165987 / 262144 : ℝ)) (rLam_hi := (234741 / 262144 : ℝ)) (rLam_lo := (115415 / 131072 : ℝ)) (h := (1 : ℝ)) h_2' h_4 htL h_3 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (4579 / 16000 : ℝ) ≤ v := le_of_not_ge h_4
          exact leaf_tan (vL := (4579 / 16000 : ℝ)) (vR := (293 / 1000 : ℝ)) (tL := (41421 / 100000 : ℝ)) (tR := (1354051 / 3200000 : ℝ)) (rR := (414007 / 262144 : ℝ)) (rZ0 := (84379 / 131072 : ℝ)) (rLam_hi := (59665 / 65536 : ℝ)) (rLam_lo := (58685 / 65536 : ℝ)) (h := (1 : ℝ)) h_4' hvR htL h_3 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (1354051 / 3200000 : ℝ) ≤ t := le_of_not_ge h_3
        exact leaf_tan (vL := (447 / 1600 : ℝ)) (vR := (293 / 1000 : ℝ)) (tL := (1354051 / 3200000 : ℝ)) (tR := (138263 / 320000 : ℝ)) (rR := (421019 / 262144 : ℝ)) (rZ0 := (84379 / 131072 : ℝ)) (rLam_hi := (59665 / 65536 : ℝ)) (rLam_lo := (115415 / 131072 : ℝ)) (h := (1 : ℝ)) h_2' hvR h_3' h_1 hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (138263 / 320000 : ℝ) ≤ t := le_of_not_ge h_1
    exact leaf_tan (vL := (1063 / 4000 : ℝ)) (vR := (293 / 1000 : ℝ)) (tL := (138263 / 320000 : ℝ)) (tR := (359947 / 800000 : ℝ)) (rR := (217869 / 131072 : ℝ)) (rZ0 := (84379 / 131072 : ℝ)) (rLam_hi := (59665 / 65536 : ℝ)) (rLam_lo := (223033 / 262144 : ℝ)) (h := (1 : ℝ)) hvL hvR h_1' htR hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem s149_box_4 {v t w d : ℝ}
    (hvL : (477 / 2000 : ℝ) ≤ v) (hvR : v ≤ (293 / 1000 : ℝ)) (htL : (359947 / 800000 : ℝ) ≤ t) (htR : t ≤ (194263 / 400000 : ℝ))
    (hw0 : 0 ≤ w) (hd0 : 0 ≤ d)
    (hdB : d ≤ 2 * t * v * (w + v) / (1 - v))
    (h1 : 1 + w ≤ Real.sqrt ((1 - v) / v) *
      (Real.sqrt (w * (2 * t * v * (w + v) / (1 - v) - d) / (t ^ 2 + 2 * t)) + d / t ^ 2))
    (h2 : w + (1 - Real.sqrt (2 * v / (1 - v)) -
      t * v * (t + 1 / t - 2 / (1 - v) + v) / (2 * (1 + Real.sqrt (2 * v / (1 - v))) ^ 2)) * d ≤
      t + 1 / t - 2 / (1 - v))
    (hA : 0 < t + 1 / t - 2 / (1 - v)) : False := by
  exact leaf_tan (vL := (477 / 2000 : ℝ)) (vR := (293 / 1000 : ℝ)) (tL := (359947 / 800000 : ℝ)) (tR := (194263 / 400000 : ℝ)) (rR := (468415 / 262144 : ℝ)) (rZ0 := (84379 / 131072 : ℝ)) (rLam_hi := (59665 / 65536 : ℝ)) (rLam_lo := (103737 / 131072 : ℝ)) (h := (1 : ℝ)) hvL hvR htL htR hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem s149_box_5 {v t w d : ℝ}
    (hvL : (23 / 125 : ℝ) ≤ v) (hvR : v ≤ (293 / 1000 : ℝ)) (htL : (194263 / 400000 : ℝ) ≤ t) (htR : t ≤ (111421 / 200000 : ℝ))
    (hw0 : 0 ≤ w) (hd0 : 0 ≤ d)
    (hdB : d ≤ 2 * t * v * (w + v) / (1 - v))
    (h1 : 1 + w ≤ Real.sqrt ((1 - v) / v) *
      (Real.sqrt (w * (2 * t * v * (w + v) / (1 - v) - d) / (t ^ 2 + 2 * t)) + d / t ^ 2))
    (h2 : w + (1 - Real.sqrt (2 * v / (1 - v)) -
      t * v * (t + 1 / t - 2 / (1 - v) + v) / (2 * (1 + Real.sqrt (2 * v / (1 - v))) ^ 2)) * d ≤
      t + 1 / t - 2 / (1 - v))
    (hA : 0 < t + 1 / t - 2 / (1 - v)) : False := by
  exact leaf_tan (vL := (23 / 125 : ℝ)) (vR := (293 / 1000 : ℝ)) (tL := (194263 / 400000 : ℝ)) (tR := (111421 / 200000 : ℝ)) (rR := (34503 / 16384 : ℝ)) (rZ0 := (84379 / 131072 : ℝ)) (rLam_hi := (59665 / 65536 : ℝ)) (rLam_lo := (88021 / 131072 : ℝ)) (h := (1 : ℝ)) hvL hvR htL htR hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem s149_box_6 {v t w d : ℝ}
    (hvL : (3 / 40 : ℝ) ≤ v) (hvR : v ≤ (293 / 1000 : ℝ)) (htL : (111421 / 200000 : ℝ) ≤ t) (htR : t ≤ (7 / 10 : ℝ))
    (hw0 : 0 ≤ w) (hd0 : 0 ≤ d)
    (hdB : d ≤ 2 * t * v * (w + v) / (1 - v))
    (h1 : 1 + w ≤ Real.sqrt ((1 - v) / v) *
      (Real.sqrt (w * (2 * t * v * (w + v) / (1 - v) - d) / (t ^ 2 + 2 * t)) + d / t ^ 2))
    (h2 : w + (1 - Real.sqrt (2 * v / (1 - v)) -
      t * v * (t + 1 / t - 2 / (1 - v) + v) / (2 * (1 + Real.sqrt (2 * v / (1 - v))) ^ 2)) * d ≤
      t + 1 / t - 2 / (1 - v))
    (hA : 0 < t + 1 / t - 2 / (1 - v)) : False := by
  exact leaf_tan (vL := (3 / 40 : ℝ)) (vR := (293 / 1000 : ℝ)) (tL := (111421 / 200000 : ℝ)) (tR := (7 / 10 : ℝ)) (rR := (230155 / 65536 : ℝ)) (rZ0 := (84379 / 131072 : ℝ)) (rLam_hi := (59665 / 65536 : ℝ)) (rLam_lo := (105563 / 262144 : ℝ)) (h := (1 : ℝ)) hvL hvR htL htR hw0 hd0 hdB h1 h2 hA (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Main `PROOF_v149 §4` scalar impossibility certificate across all `(v, t, w, d)`: 
analytic small-`v` proof on `(0, 3/40]` + 51 exact rational tangent leaves on `[3/40, 293/1000] × [41421/100000, 7/10]`. -/
theorem single149_contradiction {v t w d : ℝ}
    (hv0 : 0 < v) (hv1 : v < 1) (htlo : Real.sqrt 2 - 1 ≤ t) (ht1 : t ≤ 1)
    (hw0 : 0 ≤ w) (hd0 : 0 ≤ d)
    (hw_le : w ≤ 2 * v / t)
    (hdB : d ≤ 2 * t * v * (w + v) / (1 - v))
    (h1 : 1 + w ≤ Real.sqrt ((1 - v) / v) *
      (Real.sqrt (w * (2 * t * v * (w + v) / (1 - v) - d) / (t ^ 2 + 2 * t)) + d / t ^ 2))
    (h2 : w + (1 - Real.sqrt (2 * v / (1 - v)) -
      t * v * (t + 1 / t - 2 / (1 - v) + v) / (2 * (1 + Real.sqrt (2 * v / (1 - v))) ^ 2)) * d ≤
      t + 1 / t - 2 / (1 - v))
    (hA : 0 < t + 1 / t - 2 / (1 - v)) : False := by
  by_cases hv_sm : v ≤ (3 / 40 : ℝ)
  · exact small_v_cert hv0 hv_sm htlo ht1 hw0 hd0 hw_le hdB h1
  · have hv_lo : (3 / 40 : ℝ) ≤ v := le_of_not_ge hv_sm
    have ht_lo : (41421 / 100000 : ℝ) ≤ t := by
      have : (141421 / 100000 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    have ht_pos : 0 < t := by linarith
    -- Deduce `v ≤ 293/1000` and `t ≤ 7/10` from `hA : 0 < t + 1/t - 2/(1 - v)`!
    have ht_inv_le : t + 1 / t ≤ (41421 / 100000 : ℝ) + 1 / (41421 / 100000 : ℝ) := by
      have : ((41421 / 100000 : ℝ) + 1 / (41421 / 100000 : ℝ)) - (t + 1 / t) =
          (t - 41421 / 100000) * (1 - t * (41421 / 100000)) / (t * (41421 / 100000)) := by
        field_simp [ht_pos.ne']; ring
      have hnum : 0 ≤ (t - 41421 / 100000) * (1 - t * (41421 / 100000)) :=
        mul_nonneg (sub_nonneg.mpr ht_lo) (by nlinarith)
      linarith [div_nonneg hnum (by positivity : (0 : ℝ) ≤ t * (41421 / 100000))]
    have hv_hi : v ≤ (293 / 1000 : ℝ) := by
      by_contra! hgt
      have h2v : 2 / (1 - (293 / 1000 : ℝ)) ≤ 2 / (1 - v) :=
        div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hv1) (by linarith)
      linarith [show (41421 / 100000 : ℝ) + 1 / (41421 / 100000 : ℝ) < 2 / (1 - (293 / 1000 : ℝ)) by norm_num]
    have ht_hi : t ≤ (7 / 10 : ℝ) := by
      by_contra! hgt
      have ht7 : t + 1 / t ≤ (7 / 10 : ℝ) + 1 / (7 / 10 : ℝ) := by
        have : ((7 / 10 : ℝ) + 1 / (7 / 10 : ℝ)) - (t + 1 / t) =
            (t - 7 / 10) * (1 - t * (7 / 10)) / (t * (7 / 10)) := by
          field_simp [ht_pos.ne']; ring
        have hnum : 0 ≤ (t - 7 / 10) * (1 - t * (7 / 10)) :=
          mul_nonneg (sub_nonneg.mpr hgt.le) (by nlinarith)
        linarith [div_nonneg hnum (by positivity : (0 : ℝ) ≤ t * (7 / 10))]
      have h2v : 2 / (1 - (3 / 40 : ℝ)) ≤ 2 / (1 - v) :=
        div_le_div_of_nonneg_left (by norm_num) (sub_pos.mpr hv1) (by linarith)
      linarith [show (7 / 10 : ℝ) + 1 / (7 / 10 : ℝ) < 2 / (1 - (3 / 40 : ℝ)) by norm_num]
    by_cases h_2 : t ≤ (111421 / 200000 : ℝ)
    ·
      by_cases h_3 : v ≤ (23 / 125 : ℝ)
      ·
        exact s149_box_0 hv_lo h_3 ht_lo h_2 hw0 hd0 hdB h1 h2 hA
      · have h_3' : (23 / 125 : ℝ) ≤ v := le_of_not_ge h_3
        by_cases h_4 : t ≤ (194263 / 400000 : ℝ)
        ·
          by_cases h_5 : v ≤ (477 / 2000 : ℝ)
          ·
            exact s149_box_1 h_3' h_5 ht_lo h_4 hw0 hd0 hdB h1 h2 hA
          · have h_5' : (477 / 2000 : ℝ) ≤ v := le_of_not_ge h_5
            by_cases h_6 : t ≤ (359947 / 800000 : ℝ)
            ·
              by_cases h_7 : v ≤ (1063 / 4000 : ℝ)
              ·
                exact s149_box_2 h_5' h_7 ht_lo h_6 hw0 hd0 hdB h1 h2 hA
              · have h_7' : (1063 / 4000 : ℝ) ≤ v := le_of_not_ge h_7
                exact s149_box_3 h_7' hv_hi ht_lo h_6 hw0 hd0 hdB h1 h2 hA
            · have h_6' : (359947 / 800000 : ℝ) ≤ t := le_of_not_ge h_6
              exact s149_box_4 h_5' hv_hi h_6' h_4 hw0 hd0 hdB h1 h2 hA
        · have h_4' : (194263 / 400000 : ℝ) ≤ t := le_of_not_ge h_4
          exact s149_box_5 h_3' hv_hi h_4' h_2 hw0 hd0 hdB h1 h2 hA
    · have h_2' : (111421 / 200000 : ℝ) ≤ t := le_of_not_ge h_2
      exact s149_box_6 hv_lo hv_hi h_2' ht_hi hw0 hd0 hdB h1 h2 hA

end Single149Cert
end OpenQuantumProblem15
