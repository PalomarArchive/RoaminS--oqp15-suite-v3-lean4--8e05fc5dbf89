module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.TwoLargest2x3

@[expose] public section

namespace OpenQuantumProblem15
namespace Holes146Cert

open TwoLargest2x3

/-- Sharp constant `c = (1 + √2) / 2`. -/
noncomputable def cConst : ℝ := (1 + Real.sqrt 2) / 2

/-- Rational lower bound `c0 = 632871/524288 < (1 + √2) / 2`. -/
noncomputable def c0 : ℝ := (632871 / 524288 : ℝ)

/-- Coupling upper bound `L(d, m) = √m + √((1 - m)(1 - d))`. -/
noncomputable def Lval (d m : ℝ) : ℝ :=
  Real.sqrt m + Real.sqrt ((1 - m) * (1 - d))

private lemma c0_le_cConst : c0 ≤ cConst := by
  have hsq : ((370727 / 262144 : ℝ)) ^ 2 ≤ (2 : ℝ) := by norm_num
  have hrt : (370727 / 262144 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le hsq
  unfold c0 cConst
  linarith

private lemma c0_gt_one : 1 < c0 := by unfold c0; norm_num

/-- Concave tangent bound for `m ↦ √m + √(α (1 - m))` on `[mL, mR]`, ZERO calculus! -/
private lemma Lval_box_le {d dL m mL mR z r1 r2 : ℝ}
    (_hdL0 : 0 ≤ dL) (hdL : dL ≤ d) (hdL1 : dL ≤ 1)
    (hmL0 : 0 ≤ mL) (hmL : mL ≤ m) (hmR : m ≤ mR) (hmR1 : mR ≤ 1)
    (hz_eq : z = min mR (max mL (1 / (2 - dL))))
    (hr1_nn : 0 ≤ r1) (hr2_nn : 0 ≤ r2)
    (hr1_sq : z ≤ r1 ^ 2) (hr2_sq : (1 - z) * (1 - dL) ≤ r2 ^ 2) :
    Lval d m ≤ r1 + r2 := by
  have hα0 : 0 ≤ 1 - dL := sub_nonneg.mpr hdL1
  have hm0 : 0 ≤ m := hmL0.trans hmL
  have hm1 : m ≤ 1 := hmR.trans hmR1
  have h1 : Lval d m ≤ Lval dL m := by
    unfold Lval
    have : (1 - m) * (1 - d) ≤ (1 - m) * (1 - dL) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hm1)
    linarith [Real.sqrt_le_sqrt this]
  have h2 : Lval dL m ≤ Real.sqrt z + Real.sqrt ((1 - z) * (1 - dL)) := by
    let α : ℝ := 1 - dL
    have h1a : 0 < 1 + α := by dsimp only [α]; linarith
    have h2md : 2 - dL = 1 + α := by dsimp only [α]; ring
    rw [h2md] at hz_eq
    by_cases hcase1 : mL ≤ 1 / (1 + α) ∧ 1 / (1 + α) ≤ mR
    · -- Interior maximum `z = 1 / (1 + α)`: Cauchy-Schwarz!
      have hz' : z = 1 / (1 + α) := by
        rw [hz_eq, max_eq_right hcase1.1, min_eq_right hcase1.2]
      have hrhs_eq : Real.sqrt z + Real.sqrt ((1 - z) * α) = Real.sqrt (1 + α) := by
        have hz0 : 0 ≤ z := by rw [hz']; positivity
        have h1mz : 1 - z = α / (1 + α) := by rw [hz']; field_simp [h1a.ne']; ring
        have hsq : (Real.sqrt z + Real.sqrt ((1 - z) * α)) ^ 2 = 1 + α := by
          have hmul : Real.sqrt z * Real.sqrt ((1 - z) * α) = α / (1 + α) := by
            rw [← Real.sqrt_mul hz0, h1mz, hz',
              show 1 / (1 + α) * (α / (1 + α) * α) = (α / (1 + α)) ^ 2 by ring,
              Real.sqrt_sq (div_nonneg hα0 h1a.le)]
          have hs1 : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz0
          have hs2 : Real.sqrt ((1 - z) * α) ^ 2 = (1 - z) * α :=
            Real.sq_sqrt (mul_nonneg (by rw [h1mz]; positivity) hα0)
          rw [add_sq, hs1, hs2, mul_assoc (2 : ℝ), hmul, h1mz, hz']
          field_simp [h1a.ne']; ring
        have := congrArg Real.sqrt hsq
        rwa [Real.sqrt_sq (by positivity)] at this
      rw [hrhs_eq]
      unfold Lval
      have hcs : (Real.sqrt m + Real.sqrt ((1 - m) * α)) ^ 2 ≤ 1 + α := by
        have h1' : (Real.sqrt m * 1 + Real.sqrt (1 - m) * Real.sqrt α) ^ 2 ≤
            (Real.sqrt m ^ 2 + Real.sqrt (1 - m) ^ 2) * (1 ^ 2 + Real.sqrt α ^ 2) := by
          nlinarith [sq_nonneg (Real.sqrt m * Real.sqrt α - Real.sqrt (1 - m) * 1)]
        rw [Real.sq_sqrt hm0, Real.sq_sqrt (sub_nonneg.mpr hm1), Real.sq_sqrt hα0,
          mul_one, ← Real.sqrt_mul (sub_nonneg.mpr hm1)] at h1'
        linarith
      exact Real.le_sqrt_of_sq_le hcs
    · -- Boundary maximum (`z = mR < 1 / (1 + α)` or `z = mL > 1 / (1 + α)`): AM-GM tangent!
      by_cases hR : mR < 1 / (1 + α)
      · have hz' : z = mR := by
          rw [hz_eq, max_eq_right (hmL.trans (hmR.trans hR.le)), min_eq_left hR.le]
        have hmz : m ≤ z := by rw [hz']; exact hmR
        have hz_lt1 : z < 1 := by
          have : 1 / (1 + α) ≤ 1 := (div_le_one h1a).mpr (by linarith)
          linarith [hz'.symm ▸ hR]
        by_cases hz0 : z = 0
        · have hm_eq0 : m = 0 := le_antisymm (by linarith) hm0
          rw [hm_eq0, hz0]; unfold Lval; exact le_rfl
        · have hz_pos : 0 < z := lt_of_le_of_ne (hm0.trans hmz) (Ne.symm hz0)
          have h1mz_pos : 0 < 1 - z := sub_pos.mpr hz_lt1
          have htan1 : Real.sqrt m ≤ Real.sqrt z + (m - z) / (2 * Real.sqrt z) := by
            have hrz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
            have hsq : 0 ≤ (Real.sqrt m - Real.sqrt z) ^ 2 := sq_nonneg _
            have h1' : 2 * Real.sqrt z * Real.sqrt m ≤ m + z := by
              nlinarith [Real.sq_sqrt hm0, Real.sq_sqrt hz_pos.le, hsq]
            rw [← sub_nonneg]
            have h2' : Real.sqrt z + (m - z) / (2 * Real.sqrt z) - Real.sqrt m =
                (m + z - 2 * Real.sqrt z * Real.sqrt m) / (2 * Real.sqrt z) := by
              have hz_sq : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz_pos.le
              field_simp [hrz.ne']; linarith [hz_sq]
            rw [h2']; exact div_nonneg (by linarith) (by positivity)
          have htan2 : Real.sqrt ((1 - m) * α) ≤ Real.sqrt ((1 - z) * α) -
              (m - z) * Real.sqrt α / (2 * Real.sqrt (1 - z)) := by
            have hr1z : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr h1mz_pos
            have hsq : 0 ≤ (Real.sqrt (1 - m) - Real.sqrt (1 - z)) ^ 2 := sq_nonneg _
            have h1' : 2 * Real.sqrt (1 - z) * Real.sqrt (1 - m) ≤ (1 - m) + (1 - z) := by
              nlinarith [Real.sq_sqrt (sub_nonneg.mpr hm1), Real.sq_sqrt h1mz_pos.le, hsq]
            have h2' : Real.sqrt (1 - m) ≤ Real.sqrt (1 - z) - (m - z) / (2 * Real.sqrt (1 - z)) := by
              rw [← sub_nonneg]
              have h3 : Real.sqrt (1 - z) - (m - z) / (2 * Real.sqrt (1 - z)) - Real.sqrt (1 - m) =
                  ((1 - m) + (1 - z) - 2 * Real.sqrt (1 - z) * Real.sqrt (1 - m)) / (2 * Real.sqrt (1 - z)) := by
                have hsqz : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt h1mz_pos.le
                field_simp [hr1z.ne']; linarith [hsqz]
              rw [h3]; exact div_nonneg (by linarith) (by positivity)
            have hmul := mul_le_mul_of_nonneg_right h2' (Real.sqrt_nonneg α)
            rw [← Real.sqrt_mul (sub_nonneg.mpr hm1), sub_mul (Real.sqrt (1 - z)),
              ← Real.sqrt_mul h1mz_pos.le, div_mul_eq_mul_div] at hmul
            exact hmul
          have hslope : 0 ≤ 1 / (2 * Real.sqrt z) - Real.sqrt α / (2 * Real.sqrt (1 - z)) := by
            have h1' : α * z ≤ 1 - z := by
              have hlt : z * (1 + α) ≤ 1 := by
                have := (lt_div_iff₀ h1a).mp (hz'.symm ▸ hR)
                linarith
              linarith
            have hrt_le : Real.sqrt α * Real.sqrt z ≤ Real.sqrt (1 - z) := by
              rw [← Real.sqrt_mul hα0]; exact Real.sqrt_le_sqrt h1'
            have hrz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
            have hr1z : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr h1mz_pos
            rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          have hterm : (m - z) * (1 / (2 * Real.sqrt z) - Real.sqrt α / (2 * Real.sqrt (1 - z))) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith) hslope
          unfold Lval
          have hcomb : (m - z) / (2 * Real.sqrt z) - (m - z) * Real.sqrt α / (2 * Real.sqrt (1 - z)) =
              (m - z) * (1 / (2 * Real.sqrt z) - Real.sqrt α / (2 * Real.sqrt (1 - z))) := by ring
          linarith only [htan1, htan2, hcomb, hterm]
      · push Not at hR
        have hL : 1 / (1 + α) < mL := by
          by_contra! hle; exact hcase1 ⟨hle, hR⟩
        have hz' : z = mL := by
          rw [hz_eq, max_eq_left hL.le, min_eq_right (hmL.trans hmR)]
        have hzm : z ≤ m := by rw [hz']; exact hmL
        have hz_pos : 0 < z := lt_of_lt_of_le (by positivity) (hz'.symm ▸ hL.le)
        by_cases hz1 : z = 1
        · have hm_eq1 : m = 1 := le_antisymm hm1 (by linarith)
          rw [hm_eq1, hz1]; unfold Lval; exact le_rfl
        · have h1mz_pos : 0 < 1 - z := sub_pos.mpr (lt_of_le_of_ne (hzm.trans hm1) hz1)
          have htan1 : Real.sqrt m ≤ Real.sqrt z + (m - z) / (2 * Real.sqrt z) := by
            have hrz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
            have hsq : 0 ≤ (Real.sqrt m - Real.sqrt z) ^ 2 := sq_nonneg _
            have h1' : 2 * Real.sqrt z * Real.sqrt m ≤ m + z := by
              nlinarith [Real.sq_sqrt hm0, Real.sq_sqrt hz_pos.le, hsq]
            rw [← sub_nonneg]
            have h2' : Real.sqrt z + (m - z) / (2 * Real.sqrt z) - Real.sqrt m =
                (m + z - 2 * Real.sqrt z * Real.sqrt m) / (2 * Real.sqrt z) := by
              have hz_sq : Real.sqrt z ^ 2 = z := Real.sq_sqrt hz_pos.le
              field_simp [hrz.ne']; linarith [hz_sq]
            rw [h2']; exact div_nonneg (by linarith) (by positivity)
          have htan2 : Real.sqrt ((1 - m) * α) ≤ Real.sqrt ((1 - z) * α) -
              (m - z) * Real.sqrt α / (2 * Real.sqrt (1 - z)) := by
            have hr1z : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr h1mz_pos
            have hsq : 0 ≤ (Real.sqrt (1 - m) - Real.sqrt (1 - z)) ^ 2 := sq_nonneg _
            have h1' : 2 * Real.sqrt (1 - z) * Real.sqrt (1 - m) ≤ (1 - m) + (1 - z) := by
              nlinarith [Real.sq_sqrt (sub_nonneg.mpr hm1), Real.sq_sqrt h1mz_pos.le, hsq]
            have h2' : Real.sqrt (1 - m) ≤ Real.sqrt (1 - z) - (m - z) / (2 * Real.sqrt (1 - z)) := by
              rw [← sub_nonneg]
              have h3 : Real.sqrt (1 - z) - (m - z) / (2 * Real.sqrt (1 - z)) - Real.sqrt (1 - m) =
                  ((1 - m) + (1 - z) - 2 * Real.sqrt (1 - z) * Real.sqrt (1 - m)) / (2 * Real.sqrt (1 - z)) := by
                have hsqz : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt h1mz_pos.le
                field_simp [hr1z.ne']; linarith [hsqz]
              rw [h3]; exact div_nonneg (by linarith) (by positivity)
            have hmul := mul_le_mul_of_nonneg_right h2' (Real.sqrt_nonneg α)
            rw [← Real.sqrt_mul (sub_nonneg.mpr hm1), sub_mul (Real.sqrt (1 - z)),
              ← Real.sqrt_mul h1mz_pos.le, div_mul_eq_mul_div] at hmul
            exact hmul
          have hslope : 1 / (2 * Real.sqrt z) - Real.sqrt α / (2 * Real.sqrt (1 - z)) ≤ 0 := by
            have h1' : 1 - z ≤ α * z := by
              have hgt : 1 ≤ z * (1 + α) := by
                have := (div_lt_iff₀ h1a).mp (hz'.symm ▸ hL)
                linarith
              linarith
            have hrt_le : Real.sqrt (1 - z) ≤ Real.sqrt α * Real.sqrt z := by
              rw [← Real.sqrt_mul hα0]; exact Real.sqrt_le_sqrt h1'
            have hrz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz_pos
            have hr1z : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr h1mz_pos
            rw [sub_nonpos, div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          have hterm : (m - z) * (1 / (2 * Real.sqrt z) - Real.sqrt α / (2 * Real.sqrt (1 - z))) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) hslope
          unfold Lval
          have hcomb : (m - z) / (2 * Real.sqrt z) - (m - z) * Real.sqrt α / (2 * Real.sqrt (1 - z)) =
              (m - z) * (1 / (2 * Real.sqrt z) - Real.sqrt α / (2 * Real.sqrt (1 - z))) := by ring
          linarith only [htan1, htan2, hcomb, hterm]
  have hr1 : Real.sqrt z ≤ r1 := Real.sqrt_le_iff.mpr ⟨hr1_nn, hr1_sq⟩
  have hr2 : Real.sqrt ((1 - z) * (1 - dL)) ≤ r2 := Real.sqrt_le_iff.mpr ⟨hr2_nn, hr2_sq⟩
  linarith

private lemma leaf_L {d dL m mL mR z r1 r2 S : ℝ}
    (hdL : dL ≤ d) (hmL : mL ≤ m) (hmR : m ≤ mR)
    (hLc : cConst < Lval d m)
    (hdL0 : 0 ≤ dL) (hdL1 : dL ≤ 1) (hmL0 : 0 ≤ mL) (hmR1 : mR ≤ 1)
    (hz_eq : z = min mR (max mL (1 / (2 - dL))))
    (hr1_sq : z ≤ r1 ^ 2 ∧ 0 ≤ r1) (hr2_sq : (1 - z) * (1 - dL) ≤ r2 ^ 2 ∧ 0 ≤ r2)
    (hcut : r1 + r2 ≤ (632871 / 524288 : ℝ)) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  have hL := Lval_box_le hdL0 hdL hdL1 hmL0 hmL hmR hmR1 hz_eq hr1_sq.2 hr2_sq.2 hr1_sq.1 hr2_sq.1
  have hc := c0_le_cConst; unfold c0 at hc
  exfalso; linarith

private lemma leaf_gap {d dL dR m mL mR z r1 r2 b r3 S : ℝ}
    (hdL : dL ≤ d) (hdR : d ≤ dR) (hmL : mL ≤ m) (hmR : m ≤ mR)
    (hS : ∀ b' : ℝ, 0 ≤ b' → b' ≤ 1 / 2 → S - b' * ((2 * m - 1) * d) ≤ aOpt b' d)
    (hLc : cConst < Lval d m)
    (hdL0 : 0 ≤ dL) (hdL1 : dL ≤ 1) (hmL0 : 0 ≤ mL) (hmR1 : mR ≤ 1)
    (hz_eq : z = min mR (max mL (1 / (2 - dL))))
    (hr1_sq : z ≤ r1 ^ 2 ∧ 0 ≤ r1) (hr2_sq : (1 - z) * (1 - dL) ≤ r2 ^ 2 ∧ 0 ≤ r2)
    (hb : 0 ≤ b ∧ b ≤ 1 / 2)
    (_hdR1 : dR ≤ 1)
    (hr3_sq : 1 + 4 * (1 - b) * min dR (1 / (2 + 2 * b)) - 4 * (1 - b ^ 2) * min dR (1 / (2 + 2 * b)) ^ 2 ≤ r3 ^ 2 ∧ 0 ≤ r3)
    (hS_le : b * max ((2 * mR - 1) * dL) ((2 * mR - 1) * dR) + (1 + r3) / 2 ≤ (632871 / 524288 : ℝ))
    (hgap : (r1 + r2 - (632871 / 524288 : ℝ)) ^ 2 ≤
      ((632871 / 524288 : ℝ) - 1) * ((632871 / 524288 : ℝ) - (b * max ((2 * mR - 1) * dL) ((2 * mR - 1) * dR) + (1 + r3) / 2))) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  have hL := Lval_box_le hdL0 hdL hdL1 hmL0 hmL hmR hmR1 hz_eq hr1_sq.2 hr2_sq.2 hr1_sq.1 hr2_sq.1
  have hc := c0_le_cConst; unfold c0 at hc
  have hc1 := c0_gt_one; unfold c0 at hc1
  have hd0 : 0 ≤ d := hdL0.trans hdL
  have hSb := hS b hb.1 hb.2
  have hu_le : (2 * m - 1) * d ≤ max ((2 * mR - 1) * dL) ((2 * mR - 1) * dR) := by
    have h1 : (2 * m - 1) * d ≤ (2 * mR - 1) * d := mul_le_mul_of_nonneg_right (by linarith) hd0
    have h2 : (2 * mR - 1) * d ≤ max ((2 * mR - 1) * dL) ((2 * mR - 1) * dR) := by
      rcases le_total (2 * mR - 1) 0 with hneg | hpos
      · exact (mul_le_mul_of_nonpos_left hdL hneg).trans (le_max_left _ _)
      · exact (mul_le_mul_of_nonneg_left hdR hpos).trans (le_max_right _ _)
    exact h1.trans h2
  have ha_le : aOpt b d ≤ (1 + r3) / 2 := by
    have hFb_le : Fb b (xOpt b d) ≤ Fb b (xOpt b dR) :=
      Fb_le_xOpt hb.1 hb.2 (le_min hd0 (div_nonneg zero_le_one (by linarith [hb.1])))
        ((min_le_left _ _).trans hdR)
    have hrt : Real.sqrt (Fb b (xOpt b d)) ≤ r3 :=
      Real.sqrt_le_iff.mpr ⟨hr3_sq.2, hFb_le.trans hr3_sq.1⟩
    unfold aOpt; linarith
  let Shi : ℝ := b * max ((2 * mR - 1) * dL) ((2 * mR - 1) * dR) + (1 + r3) / 2
  have hShi_le : Shi ≤ (632871 / 524288 : ℝ) := hS_le
  have hgap' : (r1 + r2 - (632871 / 524288 : ℝ)) ^ 2 ≤
      ((632871 / 524288 : ℝ) - 1) * ((632871 / 524288 : ℝ) - Shi) := hgap
  have hS_bound : S ≤ Shi := by
    have hmul := mul_le_mul_of_nonneg_left hu_le hb.1
    dsimp only [Shi]; linarith
  have hL_sq : (Lval d m - cConst) ^ 2 ≤ (r1 + r2 - (632871 / 524288 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hR_le : ((632871 / 524288 : ℝ) - 1) * ((632871 / 524288 : ℝ) - Shi) ≤ (cConst - 1) * (cConst - S) :=
    mul_le_mul (by linarith) (by linarith) (by linarith [hShi_le]) (by linarith)
  linarith [hL_sq, hgap', hR_le]

/-- Analytic small-`d` bound (`PROOF_v146 §3`, `0 ≤ d ≤ 1/100`), ZERO calculus! -/
private theorem small_d_cert {d m S : ℝ}
    (hd0 : 0 ≤ d) (hd : d ≤ 1 / 100) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  -- Evaluate `hS` at `b = 1/2`: `S ≤ 1 + m d`.
  have hS_md : S ≤ 1 + m * d := by
    have h1 := hS (1 / 2) (by norm_num) le_rfl
    have hx0 : xOpt (1 / 2) d = d := by
      unfold xOpt; apply min_eq_left; linarith
    have hFb_sq : Fb (1 / 2) d ≤ (1 + d) ^ 2 := by
      unfold Fb; nlinarith [sq_nonneg d]
    have ha : aOpt (1 / 2) d ≤ 1 + d / 2 := by
      have hrt : Real.sqrt (Fb (1 / 2) (xOpt (1 / 2) d)) ≤ 1 + d := by
        rw [hx0]; exact Real.sqrt_le_iff.mpr ⟨by linarith, hFb_sq⟩
      unfold aOpt; linarith
    linarith
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_lo : (14142 / 10000 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs_hi : Real.sqrt 2 ≤ (14143 / 10000 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hc_def : cConst = (1 + Real.sqrt 2) / 2 := rfl
  by_cases hm35 : m ≤ 3 / 5
  · -- `m ≤ 3/5`: `S ≤ 1 + 3d/5` and `L ≤ √(2 - d)`. Factor out `√2 - √(2 - d) ≥ 0`!
    have hS35 : S ≤ 1 + (3 / 5 : ℝ) * d := by nlinarith
    have hL_le : Lval d m ≤ Real.sqrt (2 - d) := by
      unfold Lval
      have hcs : (Real.sqrt m * 1 + Real.sqrt (1 - m) * Real.sqrt (1 - d)) ^ 2 ≤
          (Real.sqrt m ^ 2 + Real.sqrt (1 - m) ^ 2) * (1 ^ 2 + Real.sqrt (1 - d) ^ 2) := by
        nlinarith [sq_nonneg (Real.sqrt m * Real.sqrt (1 - d) - Real.sqrt (1 - m) * 1)]
      rw [Real.sq_sqrt hm0, Real.sq_sqrt (sub_nonneg.mpr hm1),
        Real.sq_sqrt (by linarith : 0 ≤ 1 - d), mul_one,
        ← Real.sqrt_mul (sub_nonneg.mpr hm1)] at hcs
      exact Real.le_sqrt_of_sq_le (by linarith)
    let r : ℝ := Real.sqrt (2 - d)
    have hr2 : r ^ 2 = 2 - d := Real.sq_sqrt (by linarith)
    have hr_lo : (141 / 100 : ℝ) ≤ r := Real.le_sqrt_of_sq_le (by linarith)
    have hr_le_s : r ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith)
    have hgap_r : (r - cConst) ^ 2 ≤ (cConst - 1) * (cConst - (1 + (3 / 5 : ℝ) * d)) := by
      have hd_eq : d = Real.sqrt 2 ^ 2 - r ^ 2 := by linarith [hs2, hr2]
      have hfac : (cConst - 1) * (cConst - (1 + (3 / 5 : ℝ) * d)) - (r - cConst) ^ 2 =
          (Real.sqrt 2 - r) * (r - 1 - (3 / 5 : ℝ) * (cConst - 1) * (Real.sqrt 2 + r)) := by
        rw [hd_eq, hc_def]; ring
      have hpos_fac : 0 ≤ r - 1 - (3 / 5 : ℝ) * (cConst - 1) * (Real.sqrt 2 + r) := by
        rw [hc_def]; nlinarith
      linarith [mul_nonneg (sub_nonneg.mpr hr_le_s) hpos_fac]
    have hRHS : (cConst - 1) * (cConst - (1 + (3 / 5 : ℝ) * d)) ≤ (cConst - 1) * (cConst - S) :=
      mul_le_mul_of_nonneg_left (by linarith) (by rw [hc_def]; linarith)
    have hsq : (Lval d m - cConst) ^ 2 ≤ (r - cConst) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  · -- `m > 3/5`: `S ≤ 1 + 1/100` and `L ≤ √(3/5) + √(2/5)`.
    push Not at hm35
    have hS_hi : S ≤ 1 + 1 / 100 := by nlinarith
    have hL_hi : Lval d m ≤ Real.sqrt (3 / 5) + Real.sqrt (2 / 5) := by
      unfold Lval
      have h1 : Real.sqrt ((1 - m) * (1 - d)) ≤ Real.sqrt (1 - m) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have h2 : Real.sqrt m + Real.sqrt (1 - m) ≤ Real.sqrt (3 / 5) + Real.sqrt (2 / 5) := by
        have hsq : (Real.sqrt m + Real.sqrt (1 - m)) ^ 2 ≤ (Real.sqrt (3 / 5) + Real.sqrt (2 / 5)) ^ 2 := by
          rw [add_sq, add_sq, Real.sq_sqrt hm0, Real.sq_sqrt (sub_nonneg.mpr hm1),
            Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
            mul_assoc (2 : ℝ), mul_assoc (2 : ℝ),
            ← Real.sqrt_mul hm0, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 / 5)]
          have hprod : m * (1 - m) ≤ (3 / 5 : ℝ) * (2 / 5) := by nlinarith
          linarith [Real.sqrt_le_sqrt hprod]
        exact le_of_sq_le_sq hsq (by positivity)
      linarith
    have hrt35 : Real.sqrt (3 / 5) ≤ (7746 / 10000 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hrt25 : Real.sqrt (2 / 5) ≤ (6325 / 10000 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hL_num : Lval d m ≤ (14071 / 10000 : ℝ) := by linarith
    have hc_lo : (12071 / 10000 : ℝ) ≤ cConst := by rw [hc_def]; linarith
    have hRHS : (cConst - 1) * (cConst - (1 + 1 / 100)) ≤ (cConst - 1) * (cConst - S) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hnum_gap : ((14071 / 10000 : ℝ) - 12071 / 10000) ^ 2 ≤
        (12071 / 10000 - 1) * (12071 / 10000 - (1 + 1 / 100)) := by norm_num
    have hR_mono : (12071 / 10000 - 1) * (12071 / 10000 - (1 + 1 / 100)) ≤
        (cConst - 1) * (cConst - (1 + 1 / 100)) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    have hsq : (Lval d m - cConst) ^ 2 ≤ ((14071 / 10000 : ℝ) - 12071 / 10000) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith

private theorem box_cert_0 {d m S : ℝ}
    (hdL : (1 / 100 : ℝ) ≤ d) (hdR : d ≤ (101 / 200 : ℝ)) (hmL : (0 : ℝ) ≤ m) (hmR : m ≤ (1 / 4 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (101 / 200 : ℝ)) (mL := (0 : ℝ)) (mR := (1 / 4 : ℝ)) (z := (1 / 4 : ℝ)) (r1 := (131073 / 262144 : ℝ)) (r2 := (112943 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (151349 / 131072 : ℝ)) hdL hdR hmL hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_1 {d m S : ℝ}
    (hdL : (1 / 100 : ℝ) ≤ d) (hdR : d ≤ (103 / 400 : ℝ)) (hmL : (1 / 4 : ℝ) ≤ m) (hmR : m ≤ (3 / 8 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases h_1 : d ≤ (107 / 800 : ℝ)
  ·
    by_cases h_2 : m ≤ (5 / 16 : ℝ)
    ·
      exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (107 / 800 : ℝ)) (mL := (1 / 4 : ℝ)) (mR := (5 / 16 : ℝ)) (z := (5 / 16 : ℝ)) (r1 := (146543 / 262144 : ℝ)) (r2 := (216269 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (288815 / 262144 : ℝ)) hdL h_1 hmL h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (5 / 16 : ℝ) ≤ m := le_of_not_ge h_2
      by_cases h_3 : d ≤ (23 / 320 : ℝ)
      ·
        by_cases h_4 : m ≤ (11 / 32 : ℝ)
        ·
          exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (23 / 320 : ℝ)) (mL := (5 / 16 : ℝ)) (mR := (11 / 32 : ℝ)) (z := (11 / 32 : ℝ)) (r1 := (4803 / 8192 : ℝ)) (r2 := (211297 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (17403 / 16384 : ℝ)) hdL h_3 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (11 / 32 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (131 / 3200 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (11 / 32 : ℝ)) (mR := (3 / 8 : ℝ)) (z := (3 / 8 : ℝ)) (r1 := (80265 / 131072 : ℝ)) (r2 := (206205 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) hdL h_5 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (131 / 3200 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (131 / 3200 : ℝ)) (dR := (23 / 320 : ℝ)) (mL := (11 / 32 : ℝ)) (mR := (3 / 8 : ℝ)) (z := (3 / 8 : ℝ)) (r1 := (80265 / 131072 : ℝ)) (r2 := (202957 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (17403 / 16384 : ℝ)) h_5' h_3 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (23 / 320 : ℝ) ≤ d := le_of_not_ge h_3
        exact leaf_gap (dL := (23 / 320 : ℝ)) (dR := (107 / 800 : ℝ)) (mL := (5 / 16 : ℝ)) (mR := (3 / 8 : ℝ)) (z := (3 / 8 : ℝ)) (r1 := (80265 / 131072 : ℝ)) (r2 := (199657 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (288815 / 262144 : ℝ)) h_3' h_1 h_2' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (107 / 800 : ℝ) ≤ d := le_of_not_ge h_1
    exact leaf_gap (dL := (107 / 800 : ℝ)) (dR := (103 / 400 : ℝ)) (mL := (1 / 4 : ℝ)) (mR := (3 / 8 : ℝ)) (z := (3 / 8 : ℝ)) (r1 := (80265 / 131072 : ℝ)) (r2 := (192887 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (150367 / 131072 : ℝ)) h_1' hdR hmL hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_2 {d m S : ℝ}
    (hdL : (1 / 100 : ℝ) ≤ d) (hdR : d ≤ (107 / 800 : ℝ)) (hmL : (3 / 8 : ℝ) ≤ m) (hmR : m ≤ (7 / 16 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases h_1 : d ≤ (23 / 320 : ℝ)
  ·
    by_cases h_2 : m ≤ (13 / 32 : ℝ)
    ·
      by_cases h_3 : d ≤ (131 / 3200 : ℝ)
      ·
        exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (3 / 8 : ℝ)) (mR := (13 / 32 : ℝ)) (z := (13 / 32 : ℝ)) (r1 := (167085 / 262144 : ℝ)) (r2 := (25123 / 32768 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) hdL h_3 hmL h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (131 / 3200 : ℝ) ≤ d := le_of_not_ge h_3
        exact leaf_gap (dL := (131 / 3200 : ℝ)) (dR := (23 / 320 : ℝ)) (mL := (3 / 8 : ℝ)) (mR := (13 / 32 : ℝ)) (z := (13 / 32 : ℝ)) (r1 := (167085 / 262144 : ℝ)) (r2 := (98909 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (17403 / 16384 : ℝ)) h_3' h_1 hmL h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (13 / 32 : ℝ) ≤ m := le_of_not_ge h_2
      by_cases h_3 : d ≤ (131 / 3200 : ℝ)
      ·
        by_cases h_4 : m ≤ (27 / 64 : ℝ)
        ·
          by_cases h_5 : d ≤ (163 / 6400 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (13 / 32 : ℝ)) (mR := (27 / 64 : ℝ)) (z := (27 / 64 : ℝ)) (r1 := (42567 / 65536 : ℝ)) (r2 := (198321 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) hdL h_5 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (163 / 6400 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (13 / 32 : ℝ)) (mR := (27 / 64 : ℝ)) (z := (27 / 64 : ℝ)) (r1 := (42567 / 65536 : ℝ)) (r2 := (98383 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_5' h_3 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (27 / 64 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (163 / 6400 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (27 / 64 : ℝ)) (mR := (7 / 16 : ℝ)) (z := (7 / 16 : ℝ)) (r1 := (10837 / 16384 : ℝ)) (r2 := (195623 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) hdL h_5 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (163 / 6400 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (27 / 64 : ℝ)) (mR := (7 / 16 : ℝ)) (z := (7 / 16 : ℝ)) (r1 := (10837 / 16384 : ℝ)) (r2 := (194089 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_5' h_3 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (131 / 3200 : ℝ) ≤ d := le_of_not_ge h_3
        exact leaf_gap (dL := (131 / 3200 : ℝ)) (dR := (23 / 320 : ℝ)) (mL := (13 / 32 : ℝ)) (mR := (7 / 16 : ℝ)) (z := (7 / 16 : ℝ)) (r1 := (10837 / 16384 : ℝ)) (r2 := (96271 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (17403 / 16384 : ℝ)) h_3' h_1 h_2' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (23 / 320 : ℝ) ≤ d := le_of_not_ge h_1
    exact leaf_gap (dL := (23 / 320 : ℝ)) (dR := (107 / 800 : ℝ)) (mL := (3 / 8 : ℝ)) (mR := (7 / 16 : ℝ)) (z := (7 / 16 : ℝ)) (r1 := (10837 / 16384 : ℝ)) (r2 := (189411 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (288815 / 262144 : ℝ)) h_1' hdR hmL hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_3 {d m S : ℝ}
    (hdL : (1 / 100 : ℝ) ≤ d) (hdR : d ≤ (23 / 320 : ℝ)) (hmL : (7 / 16 : ℝ) ≤ m) (hmR : m ≤ (15 / 32 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases h_1 : d ≤ (131 / 3200 : ℝ)
  ·
    by_cases h_2 : m ≤ (29 / 64 : ℝ)
    ·
      by_cases h_3 : d ≤ (163 / 6400 : ℝ)
      ·
        by_cases h_4 : m ≤ (57 / 128 : ℝ)
        ·
          by_cases h_5 : d ≤ (227 / 12800 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (7 / 16 : ℝ)) (mR := (57 / 128 : ℝ)) (z := (57 / 128 : ℝ)) (r1 := (87467 / 131072 : ℝ)) (r2 := (48565 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) hdL h_5 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (227 / 12800 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (7 / 16 : ℝ)) (mR := (57 / 128 : ℝ)) (z := (57 / 128 : ℝ)) (r1 := (87467 / 131072 : ℝ)) (r2 := (193499 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_5' h_3 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (57 / 128 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (227 / 12800 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (57 / 128 : ℝ)) (mR := (29 / 64 : ℝ)) (z := (29 / 64 : ℝ)) (r1 := (88231 / 131072 : ℝ)) (r2 := (192887 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) hdL h_5 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (227 / 12800 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (57 / 128 : ℝ)) (mR := (29 / 64 : ℝ)) (z := (29 / 64 : ℝ)) (r1 := (88231 / 131072 : ℝ)) (r2 := (48033 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_5' h_3 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (163 / 6400 : ℝ) ≤ d := le_of_not_ge h_3
        exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (7 / 16 : ℝ)) (mR := (29 / 64 : ℝ)) (z := (29 / 64 : ℝ)) (r1 := (88231 / 131072 : ℝ)) (r2 := (95687 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_3' h_1 hmL h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (29 / 64 : ℝ) ≤ m := le_of_not_ge h_2
      by_cases h_3 : d ≤ (163 / 6400 : ℝ)
      ·
        by_cases h_4 : m ≤ (59 / 128 : ℝ)
        ·
          by_cases h_5 : d ≤ (227 / 12800 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (29 / 64 : ℝ)) (mR := (59 / 128 : ℝ)) (z := (59 / 128 : ℝ)) (r1 := (22247 / 32768 : ℝ)) (r2 := (11969 / 16384 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) hdL h_5 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (227 / 12800 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (29 / 64 : ℝ)) (mR := (59 / 128 : ℝ)) (z := (59 / 128 : ℝ)) (r1 := (22247 / 32768 : ℝ)) (r2 := (190755 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_5' h_3 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (59 / 128 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (227 / 12800 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (59 / 128 : ℝ)) (mR := (15 / 32 : ℝ)) (z := (15 / 32 : ℝ)) (r1 := (89739 / 131072 : ℝ)) (r2 := (190111 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) hdL h_5 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (227 / 12800 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (59 / 128 : ℝ)) (mR := (15 / 32 : ℝ)) (z := (15 / 32 : ℝ)) (r1 := (89739 / 131072 : ℝ)) (r2 := (189367 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_5' h_3 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (163 / 6400 : ℝ) ≤ d := le_of_not_ge h_3
        exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (29 / 64 : ℝ)) (mR := (15 / 32 : ℝ)) (z := (15 / 32 : ℝ)) (r1 := (89739 / 131072 : ℝ)) (r2 := (47155 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_3' h_1 h_2' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (131 / 3200 : ℝ) ≤ d := le_of_not_ge h_1
    exact leaf_gap (dL := (131 / 3200 : ℝ)) (dR := (23 / 320 : ℝ)) (mL := (7 / 16 : ℝ)) (mR := (15 / 32 : ℝ)) (z := (15 / 32 : ℝ)) (r1 := (89739 / 131072 : ℝ)) (r2 := (187117 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (17403 / 16384 : ℝ)) h_1' hdR hmL hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_4 {d m S : ℝ}
    (hdL : (1 / 100 : ℝ) ≤ d) (hdR : d ≤ (131 / 3200 : ℝ)) (hmL : (15 / 32 : ℝ) ≤ m) (hmR : m ≤ (1 / 2 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases h_1 : m ≤ (31 / 64 : ℝ)
  ·
    by_cases h_2 : d ≤ (163 / 6400 : ℝ)
    ·
      by_cases h_3 : m ≤ (61 / 128 : ℝ)
      ·
        by_cases h_4 : d ≤ (227 / 12800 : ℝ)
        ·
          by_cases h_5 : m ≤ (121 / 256 : ℝ)
          ·
            by_cases h_6 : d ≤ (71 / 5120 : ℝ)
            ·
              exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (15 / 32 : ℝ)) (mR := (121 / 256 : ℝ)) (z := (121 / 256 : ℝ)) (r1 := (180225 / 262144 : ℝ)) (r2 := (189411 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_6 hmL h_5 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_6
              exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (15 / 32 : ℝ)) (mR := (121 / 256 : ℝ)) (z := (121 / 256 : ℝ)) (r1 := (180225 / 262144 : ℝ)) (r2 := (189041 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_6' h_4 hmL h_5 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (121 / 256 : ℝ) ≤ m := le_of_not_ge h_5
            by_cases h_6 : d ≤ (71 / 5120 : ℝ)
            ·
              exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (121 / 256 : ℝ)) (mR := (61 / 128 : ℝ)) (z := (61 / 128 : ℝ)) (r1 := (22621 / 32768 : ℝ)) (r2 := (47177 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_6 h_5' h_3 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_6
              exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (121 / 256 : ℝ)) (mR := (61 / 128 : ℝ)) (z := (61 / 128 : ℝ)) (r1 := (22621 / 32768 : ℝ)) (r2 := (188339 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_6' h_4 h_5' h_3 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (227 / 12800 : ℝ) ≤ d := le_of_not_ge h_4
          exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (15 / 32 : ℝ)) (mR := (61 / 128 : ℝ)) (z := (61 / 128 : ℝ)) (r1 := (22621 / 32768 : ℝ)) (r2 := (93985 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_4' h_2 hmL h_3 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (61 / 128 : ℝ) ≤ m := le_of_not_ge h_3
        by_cases h_4 : d ≤ (227 / 12800 : ℝ)
        ·
          by_cases h_5 : m ≤ (123 / 256 : ℝ)
          ·
            by_cases h_6 : d ≤ (71 / 5120 : ℝ)
            ·
              exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (61 / 128 : ℝ)) (mR := (123 / 256 : ℝ)) (z := (123 / 256 : ℝ)) (r1 := (45427 / 65536 : ℝ)) (r2 := (188003 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_6 h_3' h_5 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_6
              exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (61 / 128 : ℝ)) (mR := (123 / 256 : ℝ)) (z := (123 / 256 : ℝ)) (r1 := (45427 / 65536 : ℝ)) (r2 := (187635 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_6' h_4 h_3' h_5 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (123 / 256 : ℝ) ≤ m := le_of_not_ge h_5
            by_cases h_6 : d ≤ (71 / 5120 : ℝ)
            ·
              exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (123 / 256 : ℝ)) (mR := (31 / 64 : ℝ)) (z := (31 / 64 : ℝ)) (r1 := (182445 / 262144 : ℝ)) (r2 := (187295 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_6 h_5' h_1 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_6
              exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (123 / 256 : ℝ)) (mR := (31 / 64 : ℝ)) (z := (31 / 64 : ℝ)) (r1 := (182445 / 262144 : ℝ)) (r2 := (186929 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_6' h_4 h_5' h_1 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (227 / 12800 : ℝ) ≤ d := le_of_not_ge h_4
          exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (61 / 128 : ℝ)) (mR := (31 / 64 : ℝ)) (z := (31 / 64 : ℝ)) (r1 := (182445 / 262144 : ℝ)) (r2 := (93281 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_4' h_2 h_3' h_1 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (163 / 6400 : ℝ) ≤ d := le_of_not_ge h_2
      by_cases h_3 : m ≤ (61 / 128 : ℝ)
      ·
        exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (15 / 32 : ℝ)) (mR := (61 / 128 : ℝ)) (z := (61 / 128 : ℝ)) (r1 := (22621 / 32768 : ℝ)) (r2 := (46807 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_2' hdR hmL h_3 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (61 / 128 : ℝ) ≤ m := le_of_not_ge h_3
        by_cases h_4 : d ≤ (17 / 512 : ℝ)
        ·
          exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (17 / 512 : ℝ)) (mL := (61 / 128 : ℝ)) (mR := (31 / 64 : ℝ)) (z := (31 / 64 : ℝ)) (r1 := (182445 / 262144 : ℝ)) (r2 := (92913 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16893 / 16384 : ℝ)) h_2' h_4 h_3' h_1 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (17 / 512 : ℝ) ≤ d := le_of_not_ge h_4
          exact leaf_gap (dL := (17 / 512 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (61 / 128 : ℝ)) (mR := (31 / 64 : ℝ)) (z := (31 / 64 : ℝ)) (r1 := (182445 / 262144 : ℝ)) (r2 := (185087 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_4' hdR h_3' h_1 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (31 / 64 : ℝ) ≤ m := le_of_not_ge h_1
    by_cases h_2 : d ≤ (163 / 6400 : ℝ)
    ·
      by_cases h_3 : m ≤ (63 / 128 : ℝ)
      ·
        by_cases h_4 : d ≤ (227 / 12800 : ℝ)
        ·
          by_cases h_5 : m ≤ (125 / 256 : ℝ)
          ·
            by_cases h_6 : d ≤ (71 / 5120 : ℝ)
            ·
              exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (31 / 64 : ℝ)) (mR := (125 / 256 : ℝ)) (z := (125 / 256 : ℝ)) (r1 := (183179 / 262144 : ℝ)) (r2 := (23323 / 32768 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_6 h_1' h_5 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_6
              exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (31 / 64 : ℝ)) (mR := (125 / 256 : ℝ)) (z := (125 / 256 : ℝ)) (r1 := (183179 / 262144 : ℝ)) (r2 := (186219 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_6' h_4 h_1' h_5 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (125 / 256 : ℝ) ≤ m := le_of_not_ge h_5
            by_cases h_6 : d ≤ (71 / 5120 : ℝ)
            ·
              exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (125 / 256 : ℝ)) (mR := (63 / 128 : ℝ)) (z := (63 / 128 : ℝ)) (r1 := (91955 / 131072 : ℝ)) (r2 := (92935 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_6 h_5' h_3 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_6
              exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (125 / 256 : ℝ)) (mR := (63 / 128 : ℝ)) (z := (63 / 128 : ℝ)) (r1 := (91955 / 131072 : ℝ)) (r2 := (185507 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_6' h_4 h_5' h_3 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (227 / 12800 : ℝ) ≤ d := le_of_not_ge h_4
          exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (31 / 64 : ℝ)) (mR := (63 / 128 : ℝ)) (z := (63 / 128 : ℝ)) (r1 := (91955 / 131072 : ℝ)) (r2 := (185143 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_4' h_2 h_1' h_3 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (63 / 128 : ℝ) ≤ m := le_of_not_ge h_3
        by_cases h_4 : d ≤ (227 / 12800 : ℝ)
        ·
          by_cases h_5 : m ≤ (127 / 256 : ℝ)
          ·
            by_cases h_6 : d ≤ (71 / 5120 : ℝ)
            ·
              exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (63 / 128 : ℝ)) (mR := (127 / 256 : ℝ)) (z := (127 / 256 : ℝ)) (r1 := (184639 / 262144 : ℝ)) (r2 := (92577 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_6 h_3' h_5 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_6
              exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (63 / 128 : ℝ)) (mR := (127 / 256 : ℝ)) (z := (127 / 256 : ℝ)) (r1 := (184639 / 262144 : ℝ)) (r2 := (23099 / 32768 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_6' h_4 h_3' h_5 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (127 / 256 : ℝ) ≤ m := le_of_not_ge h_5
            by_cases h_6 : d ≤ (71 / 5120 : ℝ)
            ·
              exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (127 / 256 : ℝ)) (mR := (1 / 2 : ℝ)) (z := (1 / 2 : ℝ)) (r1 := (46341 / 65536 : ℝ)) (r2 := (184435 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_6 h_5' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_6
              exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (127 / 256 : ℝ)) (mR := (1 / 2 : ℝ)) (z := (1 / 2 : ℝ)) (r1 := (46341 / 65536 : ℝ)) (r2 := (184075 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_6' h_4 h_5' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (227 / 12800 : ℝ) ≤ d := le_of_not_ge h_4
          exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (63 / 128 : ℝ)) (mR := (1 / 2 : ℝ)) (z := (1 / 2 : ℝ)) (r1 := (46341 / 65536 : ℝ)) (r2 := (183713 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_4' h_2 h_3' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (163 / 6400 : ℝ) ≤ d := le_of_not_ge h_2
      by_cases h_3 : m ≤ (63 / 128 : ℝ)
      ·
        by_cases h_4 : d ≤ (17 / 512 : ℝ)
        ·
          exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (17 / 512 : ℝ)) (mL := (31 / 64 : ℝ)) (mR := (63 / 128 : ℝ)) (z := (63 / 128 : ℝ)) (r1 := (91955 / 131072 : ℝ)) (r2 := (184413 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16893 / 16384 : ℝ)) h_2' h_4 h_1' h_3 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (17 / 512 : ℝ) ≤ d := le_of_not_ge h_4
          exact leaf_gap (dL := (17 / 512 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (31 / 64 : ℝ)) (mR := (63 / 128 : ℝ)) (z := (63 / 128 : ℝ)) (r1 := (91955 / 131072 : ℝ)) (r2 := (183679 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_4' hdR h_1' h_3 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (63 / 128 : ℝ) ≤ m := le_of_not_ge h_3
        by_cases h_4 : d ≤ (17 / 512 : ℝ)
        ·
          exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (17 / 512 : ℝ)) (mL := (63 / 128 : ℝ)) (mR := (1 / 2 : ℝ)) (z := (1 / 2 : ℝ)) (r1 := (46341 / 65536 : ℝ)) (r2 := (182989 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16893 / 16384 : ℝ)) h_2' h_4 h_3' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (17 / 512 : ℝ) ≤ d := le_of_not_ge h_4
          exact leaf_gap (dL := (17 / 512 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (63 / 128 : ℝ)) (mR := (1 / 2 : ℝ)) (z := (1 / 2 : ℝ)) (r1 := (46341 / 65536 : ℝ)) (r2 := (182261 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_4' hdR h_3' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_5 {d m S : ℝ}
    (hdL : (131 / 3200 : ℝ) ≤ d) (hdR : d ≤ (23 / 320 : ℝ)) (hmL : (15 / 32 : ℝ) ≤ m) (hmR : m ≤ (1 / 2 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases h_1 : m ≤ (31 / 64 : ℝ)
  ·
    by_cases h_2 : d ≤ (361 / 6400 : ℝ)
    ·
      exact leaf_gap (dL := (131 / 3200 : ℝ)) (dR := (361 / 6400 : ℝ)) (mL := (15 / 32 : ℝ)) (mR := (31 / 64 : ℝ)) (z := (31 / 64 : ℝ)) (r1 := (182445 / 262144 : ℝ)) (r2 := (184345 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (275347 / 262144 : ℝ)) hdL h_2 hmL h_1 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (361 / 6400 : ℝ) ≤ d := le_of_not_ge h_2
      exact leaf_gap (dL := (361 / 6400 : ℝ)) (dR := (23 / 320 : ℝ)) (mL := (15 / 32 : ℝ)) (mR := (31 / 64 : ℝ)) (z := (31 / 64 : ℝ)) (r1 := (182445 / 262144 : ℝ)) (r2 := (45713 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (17403 / 16384 : ℝ)) h_2' hdR hmL h_1 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (31 / 64 : ℝ) ≤ m := le_of_not_ge h_1
    by_cases h_2 : d ≤ (361 / 6400 : ℝ)
    ·
      exact leaf_gap (dL := (131 / 3200 : ℝ)) (dR := (361 / 6400 : ℝ)) (mL := (31 / 64 : ℝ)) (mR := (1 / 2 : ℝ)) (z := (1 / 2 : ℝ)) (r1 := (46341 / 65536 : ℝ)) (r2 := (90765 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (275347 / 262144 : ℝ)) hdL h_2 h_1' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (361 / 6400 : ℝ) ≤ d := le_of_not_ge h_2
      exact leaf_gap (dL := (361 / 6400 : ℝ)) (dR := (23 / 320 : ℝ)) (mL := (31 / 64 : ℝ)) (mR := (1 / 2 : ℝ)) (z := (1 / 2 : ℝ)) (r1 := (46341 / 65536 : ℝ)) (r2 := (180061 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (17403 / 16384 : ℝ)) h_2' hdR h_1' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_6 {d m S : ℝ}
    (hdL : (23 / 320 : ℝ) ≤ d) (hdR : d ≤ (107 / 800 : ℝ)) (hmL : (7 / 16 : ℝ) ≤ m) (hmR : m ≤ (1 / 2 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases h_1 : m ≤ (15 / 32 : ℝ)
  ·
    exact leaf_gap (dL := (23 / 320 : ℝ)) (dR := (107 / 800 : ℝ)) (mL := (7 / 16 : ℝ)) (mR := (15 / 32 : ℝ)) (z := (15 / 32 : ℝ)) (r1 := (89739 / 131072 : ℝ)) (r2 := (184075 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (288815 / 262144 : ℝ)) hdL hdR hmL h_1 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (15 / 32 : ℝ) ≤ m := le_of_not_ge h_1
    by_cases h_2 : d ≤ (329 / 3200 : ℝ)
    ·
      exact leaf_gap (dL := (23 / 320 : ℝ)) (dR := (329 / 3200 : ℝ)) (mL := (15 / 32 : ℝ)) (mR := (1 / 2 : ℝ)) (z := (1 / 2 : ℝ)) (r1 := (46341 / 65536 : ℝ)) (r2 := (178579 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (142013 / 131072 : ℝ)) hdL h_2 h_1' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (329 / 3200 : ℝ) ≤ d := le_of_not_ge h_2
      exact leaf_gap (dL := (329 / 3200 : ℝ)) (dR := (107 / 800 : ℝ)) (mL := (15 / 32 : ℝ)) (mR := (1 / 2 : ℝ)) (z := (1 / 2 : ℝ)) (r1 := (46341 / 65536 : ℝ)) (r2 := (175577 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (288815 / 262144 : ℝ)) h_2' hdR h_1' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_7 {d m S : ℝ}
    (hdL : (107 / 800 : ℝ) ≤ d) (hdR : d ≤ (103 / 400 : ℝ)) (hmL : (3 / 8 : ℝ) ≤ m) (hmR : m ≤ (1 / 2 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  exact leaf_gap (dL := (107 / 800 : ℝ)) (dR := (103 / 400 : ℝ)) (mL := (3 / 8 : ℝ)) (mR := (1 / 2 : ℝ)) (z := (1 / 2 : ℝ)) (r1 := (46341 / 65536 : ℝ)) (r2 := (172523 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (150367 / 131072 : ℝ)) hdL hdR hmL hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_8 {d m S : ℝ}
    (hdL : (103 / 400 : ℝ) ≤ d) (hdR : d ≤ (101 / 200 : ℝ)) (hmL : (1 / 4 : ℝ) ≤ m) (hmR : m ≤ (1 / 2 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  exact leaf_gap (dL := (103 / 400 : ℝ)) (dR := (101 / 200 : ℝ)) (mL := (1 / 4 : ℝ)) (mR := (1 / 2 : ℝ)) (z := (1 / 2 : ℝ)) (r1 := (46341 / 65536 : ℝ)) (r2 := (79863 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (151349 / 131072 : ℝ)) hdL hdR hmL hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_9 {d m S : ℝ}
    (hdL : (101 / 200 : ℝ) ≤ d) (_hdR : d ≤ (1 : ℝ)) (hmL : (0 : ℝ) ≤ m) (hmR : m ≤ (1 / 2 : ℝ))
    (_hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  exact leaf_L (dL := (101 / 200 : ℝ)) (mL := (0 : ℝ)) (mR := (1 / 2 : ℝ)) (z := (1 / 2 : ℝ)) (r1 := (46341 / 65536 : ℝ)) (r2 := (130415 / 262144 : ℝ)) hdL hmL hmR hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_10 {d m S : ℝ}
    (hdL : (1 / 100 : ℝ) ≤ d) (hdR : d ≤ (131 / 3200 : ℝ)) (hmL : (1 / 2 : ℝ) ≤ m) (hmR : m ≤ (33 / 64 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases h_1 : d ≤ (163 / 6400 : ℝ)
  ·
    by_cases h_2 : m ≤ (65 / 128 : ℝ)
    ·
      by_cases h_3 : d ≤ (227 / 12800 : ℝ)
      ·
        by_cases h_4 : m ≤ (129 / 256 : ℝ)
        ·
          by_cases h_5 : d ≤ (71 / 5120 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (1 / 2 : ℝ)) (mR := (129 / 256 : ℝ)) (z := (100 / 199 : ℝ)) (r1 := (185829 / 262144 : ℝ)) (r2 := (183971 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_5 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (1 / 2 : ℝ)) (mR := (129 / 256 : ℝ)) (z := (5120 / 10169 : ℝ)) (r1 := (93005 / 131072 : ℝ)) (r2 := (183431 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_5' h_3 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (129 / 256 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (71 / 5120 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (129 / 256 : ℝ)) (mR := (65 / 128 : ℝ)) (z := (129 / 256 : ℝ)) (r1 := (186087 / 262144 : ℝ)) (r2 := (183713 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_5 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (129 / 256 : ℝ)) (mR := (65 / 128 : ℝ)) (z := (129 / 256 : ℝ)) (r1 := (186087 / 262144 : ℝ)) (r2 := (91677 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_5' h_3 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (227 / 12800 : ℝ) ≤ d := le_of_not_ge h_3
        exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (1 / 2 : ℝ)) (mR := (65 / 128 : ℝ)) (z := (12800 / 25373 : ℝ)) (r1 := (11637 / 16384 : ℝ)) (r2 := (91445 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_3' h_1 hmL h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (65 / 128 : ℝ) ≤ m := le_of_not_ge h_2
      by_cases h_3 : d ≤ (227 / 12800 : ℝ)
      ·
        by_cases h_4 : m ≤ (131 / 256 : ℝ)
        ·
          by_cases h_5 : d ≤ (71 / 5120 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (65 / 128 : ℝ)) (mR := (131 / 256 : ℝ)) (z := (65 / 128 : ℝ)) (r1 := (186807 / 262144 : ℝ)) (r2 := (182989 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_5 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (65 / 128 : ℝ)) (mR := (131 / 256 : ℝ)) (z := (65 / 128 : ℝ)) (r1 := (186807 / 262144 : ℝ)) (r2 := (182631 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_5' h_3 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (131 / 256 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (71 / 5120 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (131 / 256 : ℝ)) (mR := (33 / 64 : ℝ)) (z := (131 / 256 : ℝ)) (r1 := (46881 / 65536 : ℝ)) (r2 := (182261 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_5 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (131 / 256 : ℝ)) (mR := (33 / 64 : ℝ)) (z := (131 / 256 : ℝ)) (r1 := (46881 / 65536 : ℝ)) (r2 := (181905 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_5' h_3 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (227 / 12800 : ℝ) ≤ d := le_of_not_ge h_3
        by_cases h_4 : m ≤ (131 / 256 : ℝ)
        ·
          by_cases h_5 : d ≤ (553 / 25600 : ℝ)
          ·
            exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (553 / 25600 : ℝ)) (mL := (65 / 128 : ℝ)) (mR := (131 / 256 : ℝ)) (z := (65 / 128 : ℝ)) (r1 := (186807 / 262144 : ℝ)) (r2 := (89 / 128 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16723 / 16384 : ℝ)) h_3' h_5 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (553 / 25600 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (553 / 25600 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (65 / 128 : ℝ)) (mR := (131 / 256 : ℝ)) (z := (65 / 128 : ℝ)) (r1 := (186807 / 262144 : ℝ)) (r2 := (181913 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_5' h_1 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (131 / 256 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (553 / 25600 : ℝ)
          ·
            exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (553 / 25600 : ℝ)) (mL := (131 / 256 : ℝ)) (mR := (33 / 64 : ℝ)) (z := (131 / 256 : ℝ)) (r1 := (46881 / 65536 : ℝ)) (r2 := (45387 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16723 / 16384 : ℝ)) h_3' h_5 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (553 / 25600 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (553 / 25600 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (131 / 256 : ℝ)) (mR := (33 / 64 : ℝ)) (z := (131 / 256 : ℝ)) (r1 := (46881 / 65536 : ℝ)) (r2 := (90595 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_5' h_1 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (163 / 6400 : ℝ) ≤ d := le_of_not_ge h_1
    by_cases h_2 : m ≤ (65 / 128 : ℝ)
    ·
      by_cases h_3 : d ≤ (17 / 512 : ℝ)
      ·
        exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (17 / 512 : ℝ)) (mL := (1 / 2 : ℝ)) (mR := (65 / 128 : ℝ)) (z := (6400 / 12637 : ℝ)) (r1 := (46639 / 65536 : ℝ)) (r2 := (181805 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16893 / 16384 : ℝ)) h_1' h_3 hmL h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (17 / 512 : ℝ) ≤ d := le_of_not_ge h_3
        exact leaf_gap (dL := (17 / 512 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (1 / 2 : ℝ)) (mR := (65 / 128 : ℝ)) (z := (65 / 128 : ℝ)) (r1 := (186807 / 262144 : ℝ)) (r2 := (180831 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_3' hdR hmL h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (65 / 128 : ℝ) ≤ m := le_of_not_ge h_2
      by_cases h_3 : d ≤ (17 / 512 : ℝ)
      ·
        exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (17 / 512 : ℝ)) (mL := (65 / 128 : ℝ)) (mR := (33 / 64 : ℝ)) (z := (65 / 128 : ℝ)) (r1 := (186807 / 262144 : ℝ)) (r2 := (181553 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16893 / 16384 : ℝ)) h_1' h_3 h_2' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (17 / 512 : ℝ) ≤ d := le_of_not_ge h_3
        exact leaf_gap (dL := (17 / 512 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (65 / 128 : ℝ)) (mR := (33 / 64 : ℝ)) (z := (512 / 1007 : ℝ)) (r1 := (93461 / 131072 : ℝ)) (r2 := (45179 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_3' hdR h_2' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_11 {d m S : ℝ}
    (hdL : (1 / 100 : ℝ) ≤ d) (hdR : d ≤ (131 / 3200 : ℝ)) (hmL : (33 / 64 : ℝ) ≤ m) (hmR : m ≤ (17 / 32 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases h_1 : d ≤ (163 / 6400 : ℝ)
  ·
    by_cases h_2 : m ≤ (67 / 128 : ℝ)
    ·
      by_cases h_3 : d ≤ (227 / 12800 : ℝ)
      ·
        by_cases h_4 : m ≤ (133 / 256 : ℝ)
        ·
          by_cases h_5 : d ≤ (71 / 5120 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (33 / 64 : ℝ)) (mR := (133 / 256 : ℝ)) (z := (33 / 64 : ℝ)) (r1 := (94119 / 131072 : ℝ)) (r2 := (90765 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_5 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (33 / 64 : ℝ)) (mR := (133 / 256 : ℝ)) (z := (33 / 64 : ℝ)) (r1 := (94119 / 131072 : ℝ)) (r2 := (22647 / 32768 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_5' h_3 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (133 / 256 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (71 / 5120 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (133 / 256 : ℝ)) (mR := (67 / 128 : ℝ)) (z := (133 / 256 : ℝ)) (r1 := (94475 / 131072 : ℝ)) (r2 := (180797 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_5 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (133 / 256 : ℝ)) (mR := (67 / 128 : ℝ)) (z := (133 / 256 : ℝ)) (r1 := (94475 / 131072 : ℝ)) (r2 := (45111 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_5' h_3 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (227 / 12800 : ℝ) ≤ d := le_of_not_ge h_3
        by_cases h_4 : m ≤ (133 / 256 : ℝ)
        ·
          by_cases h_5 : d ≤ (553 / 25600 : ℝ)
          ·
            exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (553 / 25600 : ℝ)) (mL := (33 / 64 : ℝ)) (mR := (133 / 256 : ℝ)) (z := (33 / 64 : ℝ)) (r1 := (94119 / 131072 : ℝ)) (r2 := (45205 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16723 / 16384 : ℝ)) h_3' h_5 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (553 / 25600 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (553 / 25600 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (33 / 64 : ℝ)) (mR := (133 / 256 : ℝ)) (z := (33 / 64 : ℝ)) (r1 := (94119 / 131072 : ℝ)) (r2 := (11279 / 16384 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_5' h_1 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (133 / 256 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (553 / 25600 : ℝ)
          ·
            exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (553 / 25600 : ℝ)) (mL := (133 / 256 : ℝ)) (mR := (67 / 128 : ℝ)) (z := (133 / 256 : ℝ)) (r1 := (94475 / 131072 : ℝ)) (r2 := (180089 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16723 / 16384 : ℝ)) h_3' h_5 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (553 / 25600 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (553 / 25600 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (133 / 256 : ℝ)) (mR := (67 / 128 : ℝ)) (z := (133 / 256 : ℝ)) (r1 := (94475 / 131072 : ℝ)) (r2 := (179735 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_5' h_1 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (67 / 128 : ℝ) ≤ m := le_of_not_ge h_2
      by_cases h_3 : d ≤ (227 / 12800 : ℝ)
      ·
        by_cases h_4 : m ≤ (135 / 256 : ℝ)
        ·
          by_cases h_5 : d ≤ (71 / 5120 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (67 / 128 : ℝ)) (mR := (135 / 256 : ℝ)) (z := (67 / 128 : ℝ)) (r1 := (189659 / 262144 : ℝ)) (r2 := (180061 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_5 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (67 / 128 : ℝ)) (mR := (135 / 256 : ℝ)) (z := (67 / 128 : ℝ)) (r1 := (189659 / 262144 : ℝ)) (r2 := (179709 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_5' h_3 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (135 / 256 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (71 / 5120 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (135 / 256 : ℝ)) (mR := (17 / 32 : ℝ)) (z := (135 / 256 : ℝ)) (r1 := (190365 / 262144 : ℝ)) (r2 := (179321 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_5 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (135 / 256 : ℝ)) (mR := (17 / 32 : ℝ)) (z := (135 / 256 : ℝ)) (r1 := (190365 / 262144 : ℝ)) (r2 := (178971 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_5' h_3 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (227 / 12800 : ℝ) ≤ d := le_of_not_ge h_3
        by_cases h_4 : m ≤ (135 / 256 : ℝ)
        ·
          exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (67 / 128 : ℝ)) (mR := (135 / 256 : ℝ)) (z := (67 / 128 : ℝ)) (r1 := (189659 / 262144 : ℝ)) (r2 := (44839 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_3' h_1 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (135 / 256 : ℝ) ≤ m := le_of_not_ge h_4
          exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (135 / 256 : ℝ)) (mR := (17 / 32 : ℝ)) (z := (135 / 256 : ℝ)) (r1 := (190365 / 262144 : ℝ)) (r2 := (178619 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_3' h_1 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (163 / 6400 : ℝ) ≤ d := le_of_not_ge h_1
    by_cases h_2 : m ≤ (67 / 128 : ℝ)
    ·
      by_cases h_3 : d ≤ (17 / 512 : ℝ)
      ·
        exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (17 / 512 : ℝ)) (mL := (33 / 64 : ℝ)) (mR := (67 / 128 : ℝ)) (z := (33 / 64 : ℝ)) (r1 := (94119 / 131072 : ℝ)) (r2 := (180107 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16893 / 16384 : ℝ)) h_1' h_3 hmL h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (17 / 512 : ℝ) ≤ d := le_of_not_ge h_3
        exact leaf_gap (dL := (17 / 512 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (33 / 64 : ℝ)) (mR := (67 / 128 : ℝ)) (z := (33 / 64 : ℝ)) (r1 := (94119 / 131072 : ℝ)) (r2 := (179391 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_3' hdR hmL h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (67 / 128 : ℝ) ≤ m := le_of_not_ge h_2
      by_cases h_3 : d ≤ (17 / 512 : ℝ)
      ·
        exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (17 / 512 : ℝ)) (mL := (67 / 128 : ℝ)) (mR := (17 / 32 : ℝ)) (z := (67 / 128 : ℝ)) (r1 := (189659 / 262144 : ℝ)) (r2 := (22331 / 32768 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16893 / 16384 : ℝ)) h_1' h_3 h_2' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (17 / 512 : ℝ) ≤ d := le_of_not_ge h_3
        exact leaf_gap (dL := (17 / 512 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (67 / 128 : ℝ)) (mR := (17 / 32 : ℝ)) (z := (67 / 128 : ℝ)) (r1 := (189659 / 262144 : ℝ)) (r2 := (88969 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_3' hdR h_2' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_12 {d m S : ℝ}
    (hdL : (131 / 3200 : ℝ) ≤ d) (hdR : d ≤ (23 / 320 : ℝ)) (hmL : (1 / 2 : ℝ) ≤ m) (hmR : m ≤ (17 / 32 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases h_1 : m ≤ (33 / 64 : ℝ)
  ·
    by_cases h_2 : d ≤ (361 / 6400 : ℝ)
    ·
      exact leaf_gap (dL := (131 / 3200 : ℝ)) (dR := (361 / 6400 : ℝ)) (mL := (1 / 2 : ℝ)) (mR := (33 / 64 : ℝ)) (z := (3200 / 6269 : ℝ)) (r1 := (187291 / 262144 : ℝ)) (r2 := (22453 / 32768 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (275347 / 262144 : ℝ)) hdL h_2 hmL h_1 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (361 / 6400 : ℝ) ≤ d := le_of_not_ge h_2
      exact leaf_gap (dL := (361 / 6400 : ℝ)) (dR := (23 / 320 : ℝ)) (mL := (1 / 2 : ℝ)) (mR := (33 / 64 : ℝ)) (z := (6400 / 12439 : ℝ)) (r1 := (188035 / 262144 : ℝ)) (r2 := (177429 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (17403 / 16384 : ℝ)) h_2' hdR hmL h_1 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (33 / 64 : ℝ) ≤ m := le_of_not_ge h_1
    by_cases h_2 : d ≤ (361 / 6400 : ℝ)
    ·
      exact leaf_gap (dL := (131 / 3200 : ℝ)) (dR := (361 / 6400 : ℝ)) (mL := (33 / 64 : ℝ)) (mR := (17 / 32 : ℝ)) (z := (33 / 64 : ℝ)) (r1 := (94119 / 131072 : ℝ)) (r2 := (11167 / 16384 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (275347 / 262144 : ℝ)) hdL h_2 h_1' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (361 / 6400 : ℝ) ≤ d := le_of_not_ge h_2
      exact leaf_gap (dL := (361 / 6400 : ℝ)) (dR := (23 / 320 : ℝ)) (mL := (33 / 64 : ℝ)) (mR := (17 / 32 : ℝ)) (z := (33 / 64 : ℝ)) (r1 := (94119 / 131072 : ℝ)) (r2 := (177225 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (17403 / 16384 : ℝ)) h_2' hdR h_1' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_13 {d m S : ℝ}
    (hdL : (1 / 100 : ℝ) ≤ d) (hdR : d ≤ (23 / 320 : ℝ)) (hmL : (17 / 32 : ℝ) ≤ m) (hmR : m ≤ (9 / 16 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases h_1 : d ≤ (131 / 3200 : ℝ)
  ·
    by_cases h_2 : m ≤ (35 / 64 : ℝ)
    ·
      by_cases h_3 : d ≤ (163 / 6400 : ℝ)
      ·
        by_cases h_4 : m ≤ (69 / 128 : ℝ)
        ·
          by_cases h_5 : d ≤ (227 / 12800 : ℝ)
          ·
            by_cases h_6 : m ≤ (137 / 256 : ℝ)
            ·
              by_cases h_7 : d ≤ (71 / 5120 : ℝ)
              ·
                exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (17 / 32 : ℝ)) (mR := (137 / 256 : ℝ)) (z := (17 / 32 : ℝ)) (r1 := (191069 / 262144 : ℝ)) (r2 := (178579 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_7 hmL h_6 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              · have h_7' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_7
                exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (17 / 32 : ℝ)) (mR := (137 / 256 : ℝ)) (z := (17 / 32 : ℝ)) (r1 := (191069 / 262144 : ℝ)) (r2 := (178229 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_7' h_5 hmL h_6 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (137 / 256 : ℝ) ≤ m := le_of_not_ge h_6
              by_cases h_7 : d ≤ (71 / 5120 : ℝ)
              ·
                exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (137 / 256 : ℝ)) (mR := (69 / 128 : ℝ)) (z := (137 / 256 : ℝ)) (r1 := (95885 / 131072 : ℝ)) (r2 := (177833 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_7 h_6' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              · have h_7' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_7
                exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (137 / 256 : ℝ)) (mR := (69 / 128 : ℝ)) (z := (137 / 256 : ℝ)) (r1 := (95885 / 131072 : ℝ)) (r2 := (177485 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_7' h_5 h_6' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (227 / 12800 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (17 / 32 : ℝ)) (mR := (69 / 128 : ℝ)) (z := (17 / 32 : ℝ)) (r1 := (191069 / 262144 : ℝ)) (r2 := (22235 / 32768 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_5' h_3 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (69 / 128 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (227 / 12800 : ℝ)
          ·
            by_cases h_6 : m ≤ (139 / 256 : ℝ)
            ·
              by_cases h_7 : d ≤ (71 / 5120 : ℝ)
              ·
                exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (69 / 128 : ℝ)) (mR := (139 / 256 : ℝ)) (z := (69 / 128 : ℝ)) (r1 := (192469 / 262144 : ℝ)) (r2 := (44271 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_7 h_4' h_6 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              · have h_7' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_7
                exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (69 / 128 : ℝ)) (mR := (139 / 256 : ℝ)) (z := (69 / 128 : ℝ)) (r1 := (192469 / 262144 : ℝ)) (r2 := (88369 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_7' h_5 h_4' h_6 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (139 / 256 : ℝ) ≤ m := le_of_not_ge h_6
              by_cases h_7 : d ≤ (71 / 5120 : ℝ)
              ·
                exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (71 / 5120 : ℝ)) (mL := (139 / 256 : ℝ)) (mR := (35 / 64 : ℝ)) (z := (139 / 256 : ℝ)) (r1 := (193165 / 262144 : ℝ)) (r2 := (44083 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16605 / 16384 : ℝ)) hdL h_7 h_6' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              · have h_7' : (71 / 5120 : ℝ) ≤ d := le_of_not_ge h_7
                exact leaf_gap (dL := (71 / 5120 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (139 / 256 : ℝ)) (mR := (35 / 64 : ℝ)) (z := (139 / 256 : ℝ)) (r1 := (193165 / 262144 : ℝ)) (r2 := (175987 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) h_7' h_5 h_6' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (227 / 12800 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (69 / 128 : ℝ)) (mR := (35 / 64 : ℝ)) (z := (69 / 128 : ℝ)) (r1 := (192469 / 262144 : ℝ)) (r2 := (176391 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_5' h_3 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (163 / 6400 : ℝ) ≤ d := le_of_not_ge h_3
        by_cases h_4 : m ≤ (69 / 128 : ℝ)
        ·
          by_cases h_5 : d ≤ (17 / 512 : ℝ)
          ·
            exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (17 / 512 : ℝ)) (mL := (17 / 32 : ℝ)) (mR := (69 / 128 : ℝ)) (z := (17 / 32 : ℝ)) (r1 := (191069 / 262144 : ℝ)) (r2 := (88589 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16893 / 16384 : ℝ)) h_3' h_5 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (17 / 512 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (17 / 512 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (17 / 32 : ℝ)) (mR := (69 / 128 : ℝ)) (z := (17 / 32 : ℝ)) (r1 := (191069 / 262144 : ℝ)) (r2 := (176473 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_5' h_1 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (69 / 128 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (17 / 512 : ℝ)
          ·
            exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (17 / 512 : ℝ)) (mL := (69 / 128 : ℝ)) (mR := (35 / 64 : ℝ)) (z := (69 / 128 : ℝ)) (r1 := (192469 / 262144 : ℝ)) (r2 := (175695 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16893 / 16384 : ℝ)) h_3' h_5 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (17 / 512 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (17 / 512 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (69 / 128 : ℝ)) (mR := (35 / 64 : ℝ)) (z := (69 / 128 : ℝ)) (r1 := (192469 / 262144 : ℝ)) (r2 := (174997 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_5' h_1 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (35 / 64 : ℝ) ≤ m := le_of_not_ge h_2
      by_cases h_3 : d ≤ (163 / 6400 : ℝ)
      ·
        by_cases h_4 : m ≤ (71 / 128 : ℝ)
        ·
          by_cases h_5 : d ≤ (227 / 12800 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (35 / 64 : ℝ)) (mR := (71 / 128 : ℝ)) (z := (35 / 64 : ℝ)) (r1 := (193859 / 262144 : ℝ)) (r2 := (175577 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) hdL h_5 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (227 / 12800 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (35 / 64 : ℝ)) (mR := (71 / 128 : ℝ)) (z := (35 / 64 : ℝ)) (r1 := (193859 / 262144 : ℝ)) (r2 := (87445 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_5' h_3 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (71 / 128 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (227 / 12800 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (71 / 128 : ℝ)) (mR := (9 / 16 : ℝ)) (z := (71 / 128 : ℝ)) (r1 := (97619 / 131072 : ℝ)) (r2 := (174057 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) hdL h_5 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (227 / 12800 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (71 / 128 : ℝ)) (mR := (9 / 16 : ℝ)) (z := (71 / 128 : ℝ)) (r1 := (97619 / 131072 : ℝ)) (r2 := (2709 / 4096 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_5' h_3 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (163 / 6400 : ℝ) ≤ d := le_of_not_ge h_3
        by_cases h_4 : m ≤ (71 / 128 : ℝ)
        ·
          by_cases h_5 : d ≤ (17 / 512 : ℝ)
          ·
            exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (17 / 512 : ℝ)) (mL := (35 / 64 : ℝ)) (mR := (71 / 128 : ℝ)) (z := (35 / 64 : ℝ)) (r1 := (193859 / 262144 : ℝ)) (r2 := (21775 / 32768 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16893 / 16384 : ℝ)) h_3' h_5 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (17 / 512 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (17 / 512 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (35 / 64 : ℝ)) (mR := (71 / 128 : ℝ)) (z := (35 / 64 : ℝ)) (r1 := (193859 / 262144 : ℝ)) (r2 := (173507 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_5' h_1 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (71 / 128 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (17 / 512 : ℝ)
          ·
            exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (17 / 512 : ℝ)) (mL := (71 / 128 : ℝ)) (mR := (9 / 16 : ℝ)) (z := (71 / 128 : ℝ)) (r1 := (97619 / 131072 : ℝ)) (r2 := (43173 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (16893 / 16384 : ℝ)) h_3' h_5 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (17 / 512 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (17 / 512 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (71 / 128 : ℝ)) (mR := (9 / 16 : ℝ)) (z := (71 / 128 : ℝ)) (r1 := (97619 / 131072 : ℝ)) (r2 := (172005 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_5' h_1 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (131 / 3200 : ℝ) ≤ d := le_of_not_ge h_1
    by_cases h_2 : m ≤ (35 / 64 : ℝ)
    ·
      by_cases h_3 : d ≤ (361 / 6400 : ℝ)
      ·
        exact leaf_gap (dL := (131 / 3200 : ℝ)) (dR := (361 / 6400 : ℝ)) (mL := (17 / 32 : ℝ)) (mR := (35 / 64 : ℝ)) (z := (17 / 32 : ℝ)) (r1 := (191069 / 262144 : ℝ)) (r2 := (87883 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (275347 / 262144 : ℝ)) h_1' h_3 hmL h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (361 / 6400 : ℝ) ≤ d := le_of_not_ge h_3
        exact leaf_gap (dL := (361 / 6400 : ℝ)) (dR := (23 / 320 : ℝ)) (mL := (17 / 32 : ℝ)) (mR := (35 / 64 : ℝ)) (z := (17 / 32 : ℝ)) (r1 := (191069 / 262144 : ℝ)) (r2 := (174343 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (17403 / 16384 : ℝ)) h_3' hdR hmL h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (35 / 64 : ℝ) ≤ m := le_of_not_ge h_2
      by_cases h_3 : d ≤ (361 / 6400 : ℝ)
      ·
        exact leaf_gap (dL := (131 / 3200 : ℝ)) (dR := (361 / 6400 : ℝ)) (mL := (35 / 64 : ℝ)) (mR := (9 / 16 : ℝ)) (z := (35 / 64 : ℝ)) (r1 := (193859 / 262144 : ℝ)) (r2 := (43203 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (275347 / 262144 : ℝ)) h_1' h_3 h_2' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (361 / 6400 : ℝ) ≤ d := le_of_not_ge h_3
        exact leaf_gap (dL := (361 / 6400 : ℝ)) (dR := (23 / 320 : ℝ)) (mL := (35 / 64 : ℝ)) (mR := (9 / 16 : ℝ)) (z := (35 / 64 : ℝ)) (r1 := (193859 / 262144 : ℝ)) (r2 := (171413 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (17403 / 16384 : ℝ)) h_3' hdR h_2' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_14 {d m S : ℝ}
    (hdL : (23 / 320 : ℝ) ≤ d) (hdR : d ≤ (107 / 800 : ℝ)) (hmL : (1 / 2 : ℝ) ≤ m) (hmR : m ≤ (9 / 16 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases h_1 : m ≤ (17 / 32 : ℝ)
  ·
    by_cases h_2 : d ≤ (329 / 3200 : ℝ)
    ·
      exact leaf_gap (dL := (23 / 320 : ℝ)) (dR := (329 / 3200 : ℝ)) (mL := (1 / 2 : ℝ)) (mR := (17 / 32 : ℝ)) (z := (320 / 617 : ℝ)) (r1 := (47197 / 65536 : ℝ)) (r2 := (175219 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (142013 / 131072 : ℝ)) hdL h_2 hmL h_1 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (329 / 3200 : ℝ) ≤ d := le_of_not_ge h_2
      exact leaf_gap (dL := (329 / 3200 : ℝ)) (dR := (107 / 800 : ℝ)) (mL := (1 / 2 : ℝ)) (mR := (17 / 32 : ℝ)) (z := (3200 / 6071 : ℝ)) (r1 := (190321 / 262144 : ℝ)) (r2 := (170753 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (288815 / 262144 : ℝ)) h_2' hdR hmL h_1 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (17 / 32 : ℝ) ≤ m := le_of_not_ge h_1
    by_cases h_2 : d ≤ (329 / 3200 : ℝ)
    ·
      exact leaf_gap (dL := (23 / 320 : ℝ)) (dR := (329 / 3200 : ℝ)) (mL := (17 / 32 : ℝ)) (mR := (9 / 16 : ℝ)) (z := (17 / 32 : ℝ)) (r1 := (191069 / 262144 : ℝ)) (r2 := (43227 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (142013 / 131072 : ℝ)) hdL h_2 h_1' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (329 / 3200 : ℝ) ≤ d := le_of_not_ge h_2
      exact leaf_gap (dL := (329 / 3200 : ℝ)) (dR := (107 / 800 : ℝ)) (mL := (17 / 32 : ℝ)) (mR := (9 / 16 : ℝ)) (z := (17 / 32 : ℝ)) (r1 := (191069 / 262144 : ℝ)) (r2 := (85001 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (288815 / 262144 : ℝ)) h_2' hdR h_1' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_15 {d m S : ℝ}
    (hdL : (1 / 100 : ℝ) ≤ d) (hdR : d ≤ (107 / 800 : ℝ)) (hmL : (9 / 16 : ℝ) ≤ m) (hmR : m ≤ (5 / 8 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases h_1 : d ≤ (23 / 320 : ℝ)
  ·
    by_cases h_2 : m ≤ (19 / 32 : ℝ)
    ·
      by_cases h_3 : d ≤ (131 / 3200 : ℝ)
      ·
        by_cases h_4 : m ≤ (37 / 64 : ℝ)
        ·
          by_cases h_5 : d ≤ (163 / 6400 : ℝ)
          ·
            by_cases h_6 : m ≤ (73 / 128 : ℝ)
            ·
              by_cases h_7 : d ≤ (227 / 12800 : ℝ)
              ·
                exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (9 / 16 : ℝ)) (mR := (73 / 128 : ℝ)) (z := (9 / 16 : ℝ)) (r1 := (196609 / 262144 : ℝ)) (r2 := (172523 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) hdL h_7 hmL h_6 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              · have h_7' : (227 / 12800 : ℝ) ≤ d := le_of_not_ge h_7
                exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (9 / 16 : ℝ)) (mR := (73 / 128 : ℝ)) (z := (9 / 16 : ℝ)) (r1 := (196609 / 262144 : ℝ)) (r2 := (21481 / 32768 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_7' h_5 hmL h_6 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (73 / 128 : ℝ) ≤ m := le_of_not_ge h_6
              by_cases h_7 : d ≤ (227 / 12800 : ℝ)
              ·
                exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (227 / 12800 : ℝ)) (mL := (73 / 128 : ℝ)) (mR := (37 / 64 : ℝ)) (z := (73 / 128 : ℝ)) (r1 := (197969 / 262144 : ℝ)) (r2 := (5343 / 8192 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (266631 / 262144 : ℝ)) hdL h_7 h_6' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              · have h_7' : (227 / 12800 : ℝ) ≤ d := le_of_not_ge h_7
                exact leaf_gap (dL := (227 / 12800 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (73 / 128 : ℝ)) (mR := (37 / 64 : ℝ)) (z := (73 / 128 : ℝ)) (r1 := (197969 / 262144 : ℝ)) (r2 := (170307 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) h_7' h_5 h_6' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (163 / 6400 : ℝ) ≤ d := le_of_not_ge h_5
            by_cases h_6 : m ≤ (73 / 128 : ℝ)
            ·
              exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (9 / 16 : ℝ)) (mR := (73 / 128 : ℝ)) (z := (9 / 16 : ℝ)) (r1 := (196609 / 262144 : ℝ)) (r2 := (85585 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_5' h_3 hmL h_6 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (73 / 128 : ℝ) ≤ m := le_of_not_ge h_6
              exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (73 / 128 : ℝ)) (mR := (37 / 64 : ℝ)) (z := (73 / 128 : ℝ)) (r1 := (197969 / 262144 : ℝ)) (r2 := (169635 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_5' h_3 h_6' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (37 / 64 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (163 / 6400 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (37 / 64 : ℝ)) (mR := (19 / 32 : ℝ)) (z := (37 / 64 : ℝ)) (r1 := (24915 / 32768 : ℝ)) (r2 := (169415 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) hdL h_5 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (163 / 6400 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (37 / 64 : ℝ)) (mR := (19 / 32 : ℝ)) (z := (37 / 64 : ℝ)) (r1 := (24915 / 32768 : ℝ)) (r2 := (84043 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_5' h_3 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (131 / 3200 : ℝ) ≤ d := le_of_not_ge h_3
        by_cases h_4 : m ≤ (37 / 64 : ℝ)
        ·
          by_cases h_5 : d ≤ (361 / 6400 : ℝ)
          ·
            exact leaf_gap (dL := (131 / 3200 : ℝ)) (dR := (361 / 6400 : ℝ)) (mL := (9 / 16 : ℝ)) (mR := (37 / 64 : ℝ)) (z := (9 / 16 : ℝ)) (r1 := (196609 / 262144 : ℝ)) (r2 := (84903 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (275347 / 262144 : ℝ)) h_3' h_5 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (361 / 6400 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (361 / 6400 : ℝ)) (dR := (23 / 320 : ℝ)) (mL := (9 / 16 : ℝ)) (mR := (37 / 64 : ℝ)) (z := (9 / 16 : ℝ)) (r1 := (196609 / 262144 : ℝ)) (r2 := (168431 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (17403 / 16384 : ℝ)) h_5' h_1 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (37 / 64 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (361 / 6400 : ℝ)
          ·
            exact leaf_gap (dL := (131 / 3200 : ℝ)) (dR := (361 / 6400 : ℝ)) (mL := (37 / 64 : ℝ)) (mR := (19 / 32 : ℝ)) (z := (37 / 64 : ℝ)) (r1 := (24915 / 32768 : ℝ)) (r2 := (83373 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (275347 / 262144 : ℝ)) h_3' h_5 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (361 / 6400 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (361 / 6400 : ℝ)) (dR := (23 / 320 : ℝ)) (mL := (37 / 64 : ℝ)) (mR := (19 / 32 : ℝ)) (z := (37 / 64 : ℝ)) (r1 := (24915 / 32768 : ℝ)) (r2 := (41349 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (17403 / 16384 : ℝ)) h_5' h_1 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (19 / 32 : ℝ) ≤ m := le_of_not_ge h_2
      by_cases h_3 : d ≤ (131 / 3200 : ℝ)
      ·
        by_cases h_4 : m ≤ (39 / 64 : ℝ)
        ·
          by_cases h_5 : d ≤ (163 / 6400 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (19 / 32 : ℝ)) (mR := (39 / 64 : ℝ)) (z := (19 / 32 : ℝ)) (r1 := (50499 / 65536 : ℝ)) (r2 := (20781 / 32768 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) hdL h_5 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (163 / 6400 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (19 / 32 : ℝ)) (mR := (39 / 64 : ℝ)) (z := (19 / 32 : ℝ)) (r1 := (50499 / 65536 : ℝ)) (r2 := (10309 / 16384 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_5' h_3 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (39 / 64 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (163 / 6400 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (163 / 6400 : ℝ)) (mL := (39 / 64 : ℝ)) (mR := (5 / 8 : ℝ)) (z := (39 / 64 : ℝ)) (r1 := (204637 / 262144 : ℝ)) (r2 := (163019 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (268489 / 262144 : ℝ)) hdL h_5 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (163 / 6400 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (163 / 6400 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (39 / 64 : ℝ)) (mR := (5 / 8 : ℝ)) (z := (39 / 64 : ℝ)) (r1 := (204637 / 262144 : ℝ)) (r2 := (161741 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) h_5' h_3 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (131 / 3200 : ℝ) ≤ d := le_of_not_ge h_3
        by_cases h_4 : m ≤ (39 / 64 : ℝ)
        ·
          by_cases h_5 : d ≤ (361 / 6400 : ℝ)
          ·
            exact leaf_gap (dL := (131 / 3200 : ℝ)) (dR := (361 / 6400 : ℝ)) (mL := (19 / 32 : ℝ)) (mR := (39 / 64 : ℝ)) (z := (19 / 32 : ℝ)) (r1 := (50499 / 65536 : ℝ)) (r2 := (163629 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (275347 / 262144 : ℝ)) h_3' h_5 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (361 / 6400 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (361 / 6400 : ℝ)) (dR := (23 / 320 : ℝ)) (mL := (19 / 32 : ℝ)) (mR := (39 / 64 : ℝ)) (z := (19 / 32 : ℝ)) (r1 := (50499 / 65536 : ℝ)) (r2 := (317 / 512 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (17403 / 16384 : ℝ)) h_5' h_1 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (39 / 64 : ℝ) ≤ m := le_of_not_ge h_4
          exact leaf_gap (dL := (131 / 3200 : ℝ)) (dR := (23 / 320 : ℝ)) (mL := (39 / 64 : ℝ)) (mR := (5 / 8 : ℝ)) (z := (39 / 64 : ℝ)) (r1 := (204637 / 262144 : ℝ)) (r2 := (40113 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (17403 / 16384 : ℝ)) h_3' h_1 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (23 / 320 : ℝ) ≤ d := le_of_not_ge h_1
    by_cases h_2 : m ≤ (19 / 32 : ℝ)
    ·
      by_cases h_3 : d ≤ (329 / 3200 : ℝ)
      ·
        by_cases h_4 : m ≤ (37 / 64 : ℝ)
        ·
          exact leaf_gap (dL := (23 / 320 : ℝ)) (dR := (329 / 3200 : ℝ)) (mL := (9 / 16 : ℝ)) (mR := (37 / 64 : ℝ)) (z := (9 / 16 : ℝ)) (r1 := (196609 / 262144 : ℝ)) (r2 := (167045 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (142013 / 131072 : ℝ)) h_1' h_3 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (37 / 64 : ℝ) ≤ m := le_of_not_ge h_4
          exact leaf_gap (dL := (23 / 320 : ℝ)) (dR := (329 / 3200 : ℝ)) (mL := (37 / 64 : ℝ)) (mR := (19 / 32 : ℝ)) (z := (37 / 64 : ℝ)) (r1 := (24915 / 32768 : ℝ)) (r2 := (164035 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (142013 / 131072 : ℝ)) h_1' h_3 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (329 / 3200 : ℝ) ≤ d := le_of_not_ge h_3
        exact leaf_gap (dL := (329 / 3200 : ℝ)) (dR := (107 / 800 : ℝ)) (mL := (9 / 16 : ℝ)) (mR := (19 / 32 : ℝ)) (z := (9 / 16 : ℝ)) (r1 := (196609 / 262144 : ℝ)) (r2 := (164237 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (288815 / 262144 : ℝ)) h_3' hdR hmL h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (19 / 32 : ℝ) ≤ m := le_of_not_ge h_2
      by_cases h_3 : d ≤ (329 / 3200 : ℝ)
      ·
        exact leaf_gap (dL := (23 / 320 : ℝ)) (dR := (329 / 3200 : ℝ)) (mL := (19 / 32 : ℝ)) (mR := (5 / 8 : ℝ)) (z := (19 / 32 : ℝ)) (r1 := (50499 / 65536 : ℝ)) (r2 := (160969 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (142013 / 131072 : ℝ)) h_1' h_3 h_2' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (329 / 3200 : ℝ) ≤ d := le_of_not_ge h_3
        exact leaf_gap (dL := (329 / 3200 : ℝ)) (dR := (107 / 800 : ℝ)) (mL := (19 / 32 : ℝ)) (mR := (5 / 8 : ℝ)) (z := (19 / 32 : ℝ)) (r1 := (50499 / 65536 : ℝ)) (r2 := (158263 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (288815 / 262144 : ℝ)) h_3' hdR h_2' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_16 {d m S : ℝ}
    (hdL : (107 / 800 : ℝ) ≤ d) (hdR : d ≤ (103 / 400 : ℝ)) (hmL : (1 / 2 : ℝ) ≤ m) (hmR : m ≤ (5 / 8 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases h_1 : m ≤ (9 / 16 : ℝ)
  ·
    by_cases h_2 : d ≤ (313 / 1600 : ℝ)
    ·
      exact leaf_gap (dL := (107 / 800 : ℝ)) (dR := (313 / 1600 : ℝ)) (mL := (1 / 2 : ℝ)) (mR := (9 / 16 : ℝ)) (z := (800 / 1493 : ℝ)) (r1 := (47973 / 65536 : ℝ)) (r2 := (83113 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (148085 / 131072 : ℝ)) hdL h_2 hmL h_1 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (313 / 1600 : ℝ) ≤ d := le_of_not_ge h_2
      exact leaf_gap (dL := (313 / 1600 : ℝ)) (dR := (103 / 400 : ℝ)) (mL := (1 / 2 : ℝ)) (mR := (9 / 16 : ℝ)) (z := (1600 / 2887 : ℝ)) (r1 := (97577 / 131072 : ℝ)) (r2 := (156977 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (150367 / 131072 : ℝ)) h_2' hdR hmL h_1 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (9 / 16 : ℝ) ≤ m := le_of_not_ge h_1
    by_cases h_2 : d ≤ (313 / 1600 : ℝ)
    ·
      by_cases h_3 : m ≤ (19 / 32 : ℝ)
      ·
        exact leaf_gap (dL := (107 / 800 : ℝ)) (dR := (313 / 1600 : ℝ)) (mL := (9 / 16 : ℝ)) (mR := (19 / 32 : ℝ)) (z := (9 / 16 : ℝ)) (r1 := (196609 / 262144 : ℝ)) (r2 := (161381 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (148085 / 131072 : ℝ)) hdL h_2 h_1' h_3 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (19 / 32 : ℝ) ≤ m := le_of_not_ge h_3
        by_cases h_4 : d ≤ (527 / 3200 : ℝ)
        ·
          exact leaf_gap (dL := (107 / 800 : ℝ)) (dR := (527 / 3200 : ℝ)) (mL := (19 / 32 : ℝ)) (mR := (5 / 8 : ℝ)) (z := (19 / 32 : ℝ)) (r1 := (50499 / 65536 : ℝ)) (r2 := (77755 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (292853 / 262144 : ℝ)) hdL h_4 h_3' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (527 / 3200 : ℝ) ≤ d := le_of_not_ge h_4
          exact leaf_gap (dL := (527 / 3200 : ℝ)) (dR := (313 / 1600 : ℝ)) (mL := (19 / 32 : ℝ)) (mR := (5 / 8 : ℝ)) (z := (19 / 32 : ℝ)) (r1 := (50499 / 65536 : ℝ)) (r2 := (38177 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (148085 / 131072 : ℝ)) h_4' h_2 h_3' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (313 / 1600 : ℝ) ≤ d := le_of_not_ge h_2
      exact leaf_gap (dL := (313 / 1600 : ℝ)) (dR := (103 / 400 : ℝ)) (mL := (9 / 16 : ℝ)) (mR := (5 / 8 : ℝ)) (z := (9 / 16 : ℝ)) (r1 := (196609 / 262144 : ℝ)) (r2 := (77755 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (150367 / 131072 : ℝ)) h_2' hdR h_1' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_17 {d m S : ℝ}
    (hdL : (1 / 100 : ℝ) ≤ d) (hdR : d ≤ (103 / 400 : ℝ)) (hmL : (5 / 8 : ℝ) ≤ m) (hmR : m ≤ (3 / 4 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases h_1 : d ≤ (107 / 800 : ℝ)
  ·
    by_cases h_2 : m ≤ (11 / 16 : ℝ)
    ·
      by_cases h_3 : d ≤ (23 / 320 : ℝ)
      ·
        by_cases h_4 : m ≤ (21 / 32 : ℝ)
        ·
          by_cases h_5 : d ≤ (131 / 3200 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (5 / 8 : ℝ)) (mR := (21 / 32 : ℝ)) (z := (5 / 8 : ℝ)) (r1 := (51811 / 65536 : ℝ)) (r2 := (79863 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) hdL h_5 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (131 / 3200 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (131 / 3200 : ℝ)) (dR := (23 / 320 : ℝ)) (mL := (5 / 8 : ℝ)) (mR := (21 / 32 : ℝ)) (z := (5 / 8 : ℝ)) (r1 := (51811 / 65536 : ℝ)) (r2 := (78605 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (17403 / 16384 : ℝ)) h_5' h_3 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (21 / 32 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (131 / 3200 : ℝ)
          ·
            exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (131 / 3200 : ℝ)) (mL := (21 / 32 : ℝ)) (mR := (11 / 16 : ℝ)) (z := (21 / 32 : ℝ)) (r1 := (212361 / 262144 : ℝ)) (r2 := (76463 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (272031 / 262144 : ℝ)) hdL h_5 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (131 / 3200 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (131 / 3200 : ℝ)) (dR := (23 / 320 : ℝ)) (mL := (21 / 32 : ℝ)) (mR := (11 / 16 : ℝ)) (z := (21 / 32 : ℝ)) (r1 := (212361 / 262144 : ℝ)) (r2 := (150517 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (17403 / 16384 : ℝ)) h_5' h_3 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (23 / 320 : ℝ) ≤ d := le_of_not_ge h_3
        by_cases h_4 : m ≤ (21 / 32 : ℝ)
        ·
          by_cases h_5 : d ≤ (329 / 3200 : ℝ)
          ·
            exact leaf_gap (dL := (23 / 320 : ℝ)) (dR := (329 / 3200 : ℝ)) (mL := (5 / 8 : ℝ)) (mR := (21 / 32 : ℝ)) (z := (5 / 8 : ℝ)) (r1 := (51811 / 65536 : ℝ)) (r2 := (77327 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (142013 / 131072 : ℝ)) h_3' h_5 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (329 / 3200 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (329 / 3200 : ℝ)) (dR := (107 / 800 : ℝ)) (mL := (5 / 8 : ℝ)) (mR := (21 / 32 : ℝ)) (z := (5 / 8 : ℝ)) (r1 := (51811 / 65536 : ℝ)) (r2 := (76027 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (288815 / 262144 : ℝ)) h_5' h_1 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (21 / 32 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (329 / 3200 : ℝ)
          ·
            exact leaf_gap (dL := (23 / 320 : ℝ)) (dR := (329 / 3200 : ℝ)) (mL := (21 / 32 : ℝ)) (mR := (11 / 16 : ℝ)) (z := (21 / 32 : ℝ)) (r1 := (212361 / 262144 : ℝ)) (r2 := (74035 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (142013 / 131072 : ℝ)) h_3' h_5 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (329 / 3200 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (329 / 3200 : ℝ)) (dR := (107 / 800 : ℝ)) (mL := (21 / 32 : ℝ)) (mR := (11 / 16 : ℝ)) (z := (21 / 32 : ℝ)) (r1 := (212361 / 262144 : ℝ)) (r2 := (145581 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (288815 / 262144 : ℝ)) h_5' h_1 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (11 / 16 : ℝ) ≤ m := le_of_not_ge h_2
      by_cases h_3 : d ≤ (23 / 320 : ℝ)
      ·
        exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (23 / 320 : ℝ)) (mL := (11 / 16 : ℝ)) (mR := (3 / 4 : ℝ)) (z := (11 / 16 : ℝ)) (r1 := (217359 / 262144 : ℝ)) (r2 := (145809 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (17403 / 16384 : ℝ)) hdL h_3 h_2' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (23 / 320 : ℝ) ≤ d := le_of_not_ge h_3
        by_cases h_4 : m ≤ (23 / 32 : ℝ)
        ·
          exact leaf_gap (dL := (23 / 320 : ℝ)) (dR := (107 / 800 : ℝ)) (mL := (11 / 16 : ℝ)) (mR := (23 / 32 : ℝ)) (z := (11 / 16 : ℝ)) (r1 := (217359 / 262144 : ℝ)) (r2 := (141179 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (288815 / 262144 : ℝ)) h_3' h_1 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (23 / 32 : ℝ) ≤ m := le_of_not_ge h_4
          exact leaf_gap (dL := (23 / 320 : ℝ)) (dR := (107 / 800 : ℝ)) (mL := (23 / 32 : ℝ)) (mR := (3 / 4 : ℝ)) (z := (23 / 32 : ℝ)) (r1 := (55561 / 65536 : ℝ)) (r2 := (66967 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (288815 / 262144 : ℝ)) h_3' h_1 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (107 / 800 : ℝ) ≤ d := le_of_not_ge h_1
    by_cases h_2 : m ≤ (11 / 16 : ℝ)
    ·
      by_cases h_3 : d ≤ (313 / 1600 : ℝ)
      ·
        by_cases h_4 : m ≤ (21 / 32 : ℝ)
        ·
          by_cases h_5 : d ≤ (527 / 3200 : ℝ)
          ·
            exact leaf_gap (dL := (107 / 800 : ℝ)) (dR := (527 / 3200 : ℝ)) (mL := (5 / 8 : ℝ)) (mR := (21 / 32 : ℝ)) (z := (5 / 8 : ℝ)) (r1 := (51811 / 65536 : ℝ)) (r2 := (74705 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (292853 / 262144 : ℝ)) h_1' h_5 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (527 / 3200 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (527 / 3200 : ℝ)) (dR := (313 / 1600 : ℝ)) (mL := (5 / 8 : ℝ)) (mR := (21 / 32 : ℝ)) (z := (5 / 8 : ℝ)) (r1 := (51811 / 65536 : ℝ)) (r2 := (146717 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (148085 / 131072 : ℝ)) h_5' h_3 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (21 / 32 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (527 / 3200 : ℝ)
          ·
            exact leaf_gap (dL := (107 / 800 : ℝ)) (dR := (527 / 3200 : ℝ)) (mL := (21 / 32 : ℝ)) (mR := (11 / 16 : ℝ)) (z := (21 / 32 : ℝ)) (r1 := (212361 / 262144 : ℝ)) (r2 := (143049 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (292853 / 262144 : ℝ)) h_1' h_5 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (527 / 3200 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (527 / 3200 : ℝ)) (dR := (313 / 1600 : ℝ)) (mL := (21 / 32 : ℝ)) (mR := (11 / 16 : ℝ)) (z := (21 / 32 : ℝ)) (r1 := (212361 / 262144 : ℝ)) (r2 := (140471 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (148085 / 131072 : ℝ)) h_5' h_3 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (313 / 1600 : ℝ) ≤ d := le_of_not_ge h_3
        exact leaf_gap (dL := (313 / 1600 : ℝ)) (dR := (103 / 400 : ℝ)) (mL := (5 / 8 : ℝ)) (mR := (11 / 16 : ℝ)) (z := (5 / 8 : ℝ)) (r1 := (51811 / 65536 : ℝ)) (r2 := (143975 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (150367 / 131072 : ℝ)) h_3' hdR hmL h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (11 / 16 : ℝ) ≤ m := le_of_not_ge h_2
      by_cases h_3 : d ≤ (313 / 1600 : ℝ)
      ·
        by_cases h_4 : m ≤ (23 / 32 : ℝ)
        ·
          exact leaf_gap (dL := (107 / 800 : ℝ)) (dR := (313 / 1600 : ℝ)) (mL := (11 / 16 : ℝ)) (mR := (23 / 32 : ℝ)) (z := (11 / 16 : ℝ)) (r1 := (217359 / 262144 : ℝ)) (r2 := (17049 / 32768 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (148085 / 131072 : ℝ)) h_1' h_3 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (23 / 32 : ℝ) ≤ m := le_of_not_ge h_4
          exact leaf_gap (dL := (107 / 800 : ℝ)) (dR := (313 / 1600 : ℝ)) (mL := (23 / 32 : ℝ)) (mR := (3 / 4 : ℝ)) (z := (23 / 32 : ℝ)) (r1 := (55561 / 65536 : ℝ)) (r2 := (129393 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (148085 / 131072 : ℝ)) h_1' h_3 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (313 / 1600 : ℝ) ≤ d := le_of_not_ge h_3
        by_cases h_4 : m ≤ (23 / 32 : ℝ)
        ·
          exact leaf_gap (dL := (313 / 1600 : ℝ)) (dR := (103 / 400 : ℝ)) (mL := (11 / 16 : ℝ)) (mR := (23 / 32 : ℝ)) (z := (11 / 16 : ℝ)) (r1 := (217359 / 262144 : ℝ)) (r2 := (65715 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (150367 / 131072 : ℝ)) h_3' hdR h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (23 / 32 : ℝ) ≤ m := le_of_not_ge h_4
          exact leaf_gap (dL := (313 / 1600 : ℝ)) (dR := (103 / 400 : ℝ)) (mL := (23 / 32 : ℝ)) (mR := (3 / 4 : ℝ)) (z := (23 / 32 : ℝ)) (r1 := (55561 / 65536 : ℝ)) (r2 := (62343 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (150367 / 131072 : ℝ)) h_3' hdR h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_18 {d m S : ℝ}
    (hdL : (103 / 400 : ℝ) ≤ d) (hdR : d ≤ (101 / 200 : ℝ)) (hmL : (1 / 2 : ℝ) ≤ m) (hmR : m ≤ (3 / 4 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases h_1 : m ≤ (5 / 8 : ℝ)
  ·
    exact leaf_gap (dL := (103 / 400 : ℝ)) (dR := (101 / 200 : ℝ)) (mL := (1 / 2 : ℝ)) (mR := (5 / 8 : ℝ)) (z := (400 / 697 : ℝ)) (r1 := (198589 / 262144 : ℝ)) (r2 := (36863 / 65536 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (151349 / 131072 : ℝ)) hdL hdR hmL h_1 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (5 / 8 : ℝ) ≤ m := le_of_not_ge h_1
    by_cases h_2 : d ≤ (61 / 160 : ℝ)
    ·
      by_cases h_3 : m ≤ (11 / 16 : ℝ)
      ·
        by_cases h_4 : d ≤ (511 / 1600 : ℝ)
        ·
          exact leaf_gap (dL := (103 / 400 : ℝ)) (dR := (511 / 1600 : ℝ)) (mL := (5 / 8 : ℝ)) (mR := (11 / 16 : ℝ)) (z := (5 / 8 : ℝ)) (r1 := (51811 / 65536 : ℝ)) (r2 := (69163 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (37829 / 32768 : ℝ)) hdL h_4 h_1' h_3 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (511 / 1600 : ℝ) ≤ d := le_of_not_ge h_4
          exact leaf_gap (dL := (511 / 1600 : ℝ)) (dR := (61 / 160 : ℝ)) (mL := (5 / 8 : ℝ)) (mR := (11 / 16 : ℝ)) (z := (5 / 8 : ℝ)) (r1 := (51811 / 65536 : ℝ)) (r2 := (66219 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (151349 / 131072 : ℝ)) h_4' h_2 h_1' h_3 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (11 / 16 : ℝ) ≤ m := le_of_not_ge h_3
        by_cases h_4 : d ≤ (511 / 1600 : ℝ)
        ·
          by_cases h_5 : m ≤ (23 / 32 : ℝ)
          ·
            exact leaf_gap (dL := (103 / 400 : ℝ)) (dR := (511 / 1600 : ℝ)) (mL := (11 / 16 : ℝ)) (mR := (23 / 32 : ℝ)) (z := (11 / 16 : ℝ)) (r1 := (217359 / 262144 : ℝ)) (r2 := (63137 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (37829 / 32768 : ℝ)) hdL h_4 h_3' h_5 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (23 / 32 : ℝ) ≤ m := le_of_not_ge h_5
            exact leaf_gap (dL := (103 / 400 : ℝ)) (dR := (511 / 1600 : ℝ)) (mL := (23 / 32 : ℝ)) (mR := (3 / 4 : ℝ)) (z := (23 / 32 : ℝ)) (r1 := (55561 / 65536 : ℝ)) (r2 := (59897 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (37829 / 32768 : ℝ)) hdL h_4 h_5' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (511 / 1600 : ℝ) ≤ d := le_of_not_ge h_4
          exact leaf_gap (dL := (511 / 1600 : ℝ)) (dR := (61 / 160 : ℝ)) (mL := (11 / 16 : ℝ)) (mR := (3 / 4 : ℝ)) (z := (11 / 16 : ℝ)) (r1 := (217359 / 262144 : ℝ)) (r2 := (60449 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (151349 / 131072 : ℝ)) h_4' h_2 h_3' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (61 / 160 : ℝ) ≤ d := le_of_not_ge h_2
      by_cases h_3 : m ≤ (11 / 16 : ℝ)
      ·
        exact leaf_gap (dL := (61 / 160 : ℝ)) (dR := (101 / 200 : ℝ)) (mL := (5 / 8 : ℝ)) (mR := (11 / 16 : ℝ)) (z := (5 / 8 : ℝ)) (r1 := (51811 / 65536 : ℝ)) (r2 := (63137 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (151349 / 131072 : ℝ)) h_2' hdR h_1' h_3 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (11 / 16 : ℝ) ≤ m := le_of_not_ge h_3
        by_cases h_4 : d ≤ (709 / 1600 : ℝ)
        ·
          exact leaf_gap (dL := (61 / 160 : ℝ)) (dR := (709 / 1600 : ℝ)) (mL := (11 / 16 : ℝ)) (mR := (3 / 4 : ℝ)) (z := (11 / 16 : ℝ)) (r1 := (217359 / 262144 : ℝ)) (r2 := (14409 / 32768 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (151349 / 131072 : ℝ)) h_2' h_4 h_3' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (709 / 1600 : ℝ) ≤ d := le_of_not_ge h_4
          exact leaf_gap (dL := (709 / 1600 : ℝ)) (dR := (101 / 200 : ℝ)) (mL := (11 / 16 : ℝ)) (mR := (3 / 4 : ℝ)) (z := (11 / 16 : ℝ)) (r1 := (217359 / 262144 : ℝ)) (r2 := (109357 / 262144 : ℝ)) (b := (1 / 10 : ℝ)) (r3 := (353475 / 262144 : ℝ)) h_4' hdR h_3' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_19 {d m S : ℝ}
    (hdL : (1 / 100 : ℝ) ≤ d) (hdR : d ≤ (103 / 400 : ℝ)) (hmL : (3 / 4 : ℝ) ≤ m) (hmR : m ≤ (1 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases h_1 : m ≤ (7 / 8 : ℝ)
  ·
    by_cases h_2 : d ≤ (107 / 800 : ℝ)
    ·
      by_cases h_3 : m ≤ (13 / 16 : ℝ)
      ·
        by_cases h_4 : d ≤ (23 / 320 : ℝ)
        ·
          exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (23 / 320 : ℝ)) (mL := (3 / 4 : ℝ)) (mR := (13 / 16 : ℝ)) (z := (3 / 4 : ℝ)) (r1 := (14189 / 16384 : ℝ)) (r2 := (130415 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (17403 / 16384 : ℝ)) hdL h_4 hmL h_3 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (23 / 320 : ℝ) ≤ d := le_of_not_ge h_4
          exact leaf_gap (dL := (23 / 320 : ℝ)) (dR := (107 / 800 : ℝ)) (mL := (3 / 4 : ℝ)) (mR := (13 / 16 : ℝ)) (z := (3 / 4 : ℝ)) (r1 := (14189 / 16384 : ℝ)) (r2 := (63137 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (288815 / 262144 : ℝ)) h_4' h_2 hmL h_3 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (13 / 16 : ℝ) ≤ m := le_of_not_ge h_3
        exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (107 / 800 : ℝ)) (mL := (13 / 16 : ℝ)) (mR := (7 / 8 : ℝ)) (z := (13 / 16 : ℝ)) (r1 := (118147 / 131072 : ℝ)) (r2 := (112943 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (288815 / 262144 : ℝ)) hdL h_2 h_3' h_1 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (107 / 800 : ℝ) ≤ d := le_of_not_ge h_2
      by_cases h_3 : m ≤ (13 / 16 : ℝ)
      ·
        by_cases h_4 : d ≤ (313 / 1600 : ℝ)
        ·
          exact leaf_gap (dL := (107 / 800 : ℝ)) (dR := (313 / 1600 : ℝ)) (mL := (3 / 4 : ℝ)) (mR := (13 / 16 : ℝ)) (z := (3 / 4 : ℝ)) (r1 := (14189 / 16384 : ℝ)) (r2 := (121993 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (148085 / 131072 : ℝ)) h_2' h_4 hmL h_3 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (313 / 1600 : ℝ) ≤ d := le_of_not_ge h_4
          by_cases h_5 : m ≤ (25 / 32 : ℝ)
          ·
            exact leaf_gap (dL := (313 / 1600 : ℝ)) (dR := (103 / 400 : ℝ)) (mL := (3 / 4 : ℝ)) (mR := (25 / 32 : ℝ)) (z := (3 / 4 : ℝ)) (r1 := (14189 / 16384 : ℝ)) (r2 := (117555 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (150367 / 131072 : ℝ)) h_4' hdR hmL h_5 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (25 / 32 : ℝ) ≤ m := le_of_not_ge h_5
            exact leaf_gap (dL := (313 / 1600 : ℝ)) (dR := (103 / 400 : ℝ)) (mL := (25 / 32 : ℝ)) (mR := (13 / 16 : ℝ)) (z := (25 / 32 : ℝ)) (r1 := (231705 / 262144 : ℝ)) (r2 := (109963 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (150367 / 131072 : ℝ)) h_4' hdR h_5' h_3 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (13 / 16 : ℝ) ≤ m := le_of_not_ge h_3
        by_cases h_4 : d ≤ (313 / 1600 : ℝ)
        ·
          exact leaf_gap (dL := (107 / 800 : ℝ)) (dR := (313 / 1600 : ℝ)) (mL := (13 / 16 : ℝ)) (mR := (7 / 8 : ℝ)) (z := (13 / 16 : ℝ)) (r1 := (118147 / 131072 : ℝ)) (r2 := (105649 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (148085 / 131072 : ℝ)) h_2' h_4 h_3' h_1 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (313 / 1600 : ℝ) ≤ d := le_of_not_ge h_4
          exact leaf_gap (dL := (313 / 1600 : ℝ)) (dR := (103 / 400 : ℝ)) (mL := (13 / 16 : ℝ)) (mR := (7 / 8 : ℝ)) (z := (13 / 16 : ℝ)) (r1 := (118147 / 131072 : ℝ)) (r2 := (50903 / 131072 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (150367 / 131072 : ℝ)) h_4' hdR h_3' h_1 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (7 / 8 : ℝ) ≤ m := le_of_not_ge h_1
    exact leaf_gap (dL := (1 / 100 : ℝ)) (dR := (103 / 400 : ℝ)) (mL := (7 / 8 : ℝ)) (mR := (1 : ℝ)) (z := (7 / 8 : ℝ)) (r1 := (122607 / 131072 : ℝ)) (r2 := (46109 / 131072 : ℝ)) (b := (0 : ℝ)) (r3 := (348245 / 262144 : ℝ)) hdL hdR h_1' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_20 {d m S : ℝ}
    (hdL : (103 / 400 : ℝ) ≤ d) (hdR : d ≤ (101 / 200 : ℝ)) (hmL : (3 / 4 : ℝ) ≤ m) (hmR : m ≤ (7 / 8 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases h_1 : d ≤ (61 / 160 : ℝ)
  ·
    by_cases h_2 : m ≤ (13 / 16 : ℝ)
    ·
      by_cases h_3 : d ≤ (511 / 1600 : ℝ)
      ·
        by_cases h_4 : m ≤ (25 / 32 : ℝ)
        ·
          exact leaf_gap (dL := (103 / 400 : ℝ)) (dR := (511 / 1600 : ℝ)) (mL := (3 / 4 : ℝ)) (mR := (25 / 32 : ℝ)) (z := (3 / 4 : ℝ)) (r1 := (14189 / 16384 : ℝ)) (r2 := (112943 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (37829 / 32768 : ℝ)) hdL h_3 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (25 / 32 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (923 / 3200 : ℝ)
          ·
            exact leaf_gap (dL := (103 / 400 : ℝ)) (dR := (923 / 3200 : ℝ)) (mL := (25 / 32 : ℝ)) (mR := (13 / 16 : ℝ)) (z := (25 / 32 : ℝ)) (r1 := (231705 / 262144 : ℝ)) (r2 := (105649 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (302011 / 262144 : ℝ)) hdL h_5 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (923 / 3200 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (923 / 3200 : ℝ)) (dR := (511 / 1600 : ℝ)) (mL := (25 / 32 : ℝ)) (mR := (13 / 16 : ℝ)) (z := (25 / 32 : ℝ)) (r1 := (231705 / 262144 : ℝ)) (r2 := (101 / 256 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (37829 / 32768 : ℝ)) h_5' h_3 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (511 / 1600 : ℝ) ≤ d := le_of_not_ge h_3
        by_cases h_4 : m ≤ (25 / 32 : ℝ)
        ·
          by_cases h_5 : d ≤ (1121 / 3200 : ℝ)
          ·
            exact leaf_gap (dL := (511 / 1600 : ℝ)) (dR := (1121 / 3200 : ℝ)) (mL := (3 / 4 : ℝ)) (mR := (25 / 32 : ℝ)) (z := (3 / 4 : ℝ)) (r1 := (14189 / 16384 : ℝ)) (r2 := (108135 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (151349 / 131072 : ℝ)) h_3' h_5 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (1121 / 3200 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (1121 / 3200 : ℝ)) (dR := (61 / 160 : ℝ)) (mL := (3 / 4 : ℝ)) (mR := (25 / 32 : ℝ)) (z := (3 / 4 : ℝ)) (r1 := (14189 / 16384 : ℝ)) (r2 := (105649 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (151349 / 131072 : ℝ)) h_5' h_1 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (25 / 32 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (1121 / 3200 : ℝ)
          ·
            exact leaf_gap (dL := (511 / 1600 : ℝ)) (dR := (1121 / 3200 : ℝ)) (mL := (25 / 32 : ℝ)) (mR := (13 / 16 : ℝ)) (z := (25 / 32 : ℝ)) (r1 := (231705 / 262144 : ℝ)) (r2 := (101151 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (151349 / 131072 : ℝ)) h_3' h_5 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (1121 / 3200 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (1121 / 3200 : ℝ)) (dR := (61 / 160 : ℝ)) (mL := (25 / 32 : ℝ)) (mR := (13 / 16 : ℝ)) (z := (25 / 32 : ℝ)) (r1 := (231705 / 262144 : ℝ)) (r2 := (98825 / 262144 : ℝ)) (b := (1 / 5 : ℝ)) (r3 := (168969 / 131072 : ℝ)) h_5' h_1 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (13 / 16 : ℝ) ≤ m := le_of_not_ge h_2
      by_cases h_3 : d ≤ (511 / 1600 : ℝ)
      ·
        exact leaf_gap (dL := (103 / 400 : ℝ)) (dR := (511 / 1600 : ℝ)) (mL := (13 / 16 : ℝ)) (mR := (7 / 8 : ℝ)) (z := (13 / 16 : ℝ)) (r1 := (118147 / 131072 : ℝ)) (r2 := (24453 / 65536 : ℝ)) (b := (0 : ℝ)) (r3 := (358429 / 262144 : ℝ)) hdL h_3 h_2' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (511 / 1600 : ℝ) ≤ d := le_of_not_ge h_3
        by_cases h_4 : m ≤ (27 / 32 : ℝ)
        ·
          by_cases h_5 : d ≤ (1121 / 3200 : ℝ)
          ·
            exact leaf_gap (dL := (511 / 1600 : ℝ)) (dR := (1121 / 3200 : ℝ)) (mL := (13 / 16 : ℝ)) (mR := (27 / 32 : ℝ)) (z := (13 / 16 : ℝ)) (r1 := (118147 / 131072 : ℝ)) (r2 := (5853 / 16384 : ℝ)) (b := (0 : ℝ)) (r3 := (181163 / 131072 : ℝ)) h_3' h_5 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (1121 / 3200 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (1121 / 3200 : ℝ)) (dR := (61 / 160 : ℝ)) (mL := (13 / 16 : ℝ)) (mR := (27 / 32 : ℝ)) (z := (13 / 16 : ℝ)) (r1 := (118147 / 131072 : ℝ)) (r2 := (91495 / 262144 : ℝ)) (b := (0 : ℝ)) (r3 := (365463 / 262144 : ℝ)) h_5' h_1 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (27 / 32 : ℝ) ≤ m := le_of_not_ge h_4
          exact leaf_gap (dL := (511 / 1600 : ℝ)) (dR := (61 / 160 : ℝ)) (mL := (27 / 32 : ℝ)) (mR := (7 / 8 : ℝ)) (z := (27 / 32 : ℝ)) (r1 := (240795 / 262144 : ℝ)) (r2 := (5343 / 16384 : ℝ)) (b := (0 : ℝ)) (r3 := (365463 / 262144 : ℝ)) h_3' h_1 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (61 / 160 : ℝ) ≤ d := le_of_not_ge h_1
    by_cases h_2 : m ≤ (13 / 16 : ℝ)
    ·
      by_cases h_3 : d ≤ (709 / 1600 : ℝ)
      ·
        by_cases h_4 : m ≤ (25 / 32 : ℝ)
        ·
          by_cases h_5 : d ≤ (1319 / 3200 : ℝ)
          ·
            exact leaf_gap (dL := (61 / 160 : ℝ)) (dR := (1319 / 3200 : ℝ)) (mL := (3 / 4 : ℝ)) (mR := (25 / 32 : ℝ)) (z := (3 / 4 : ℝ)) (r1 := (14189 / 16384 : ℝ)) (r2 := (103103 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (151349 / 131072 : ℝ)) h_1' h_5 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (1319 / 3200 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (1319 / 3200 : ℝ)) (dR := (709 / 1600 : ℝ)) (mL := (3 / 4 : ℝ)) (mR := (25 / 32 : ℝ)) (z := (3 / 4 : ℝ)) (r1 := (14189 / 16384 : ℝ)) (r2 := (25123 / 65536 : ℝ)) (b := (1 / 5 : ℝ)) (r3 := (338427 / 262144 : ℝ)) h_5' h_3 hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (25 / 32 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (1319 / 3200 : ℝ)
          ·
            exact leaf_gap (dL := (61 / 160 : ℝ)) (dR := (1319 / 3200 : ℝ)) (mL := (25 / 32 : ℝ)) (mR := (13 / 16 : ℝ)) (z := (25 / 32 : ℝ)) (r1 := (231705 / 262144 : ℝ)) (r2 := (24111 / 65536 : ℝ)) (b := (1 / 5 : ℝ)) (r3 := (338419 / 262144 : ℝ)) h_1' h_5 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (1319 / 3200 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (1319 / 3200 : ℝ)) (dR := (709 / 1600 : ℝ)) (mL := (25 / 32 : ℝ)) (mR := (13 / 16 : ℝ)) (z := (25 / 32 : ℝ)) (r1 := (231705 / 262144 : ℝ)) (r2 := (47001 / 131072 : ℝ)) (b := (1 / 5 : ℝ)) (r3 := (338427 / 262144 : ℝ)) h_5' h_3 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (709 / 1600 : ℝ) ≤ d := le_of_not_ge h_3
        by_cases h_4 : m ≤ (25 / 32 : ℝ)
        ·
          exact leaf_gap (dL := (709 / 1600 : ℝ)) (dR := (101 / 200 : ℝ)) (mL := (3 / 4 : ℝ)) (mR := (25 / 32 : ℝ)) (z := (3 / 4 : ℝ)) (r1 := (14189 / 16384 : ℝ)) (r2 := (24453 / 65536 : ℝ)) (b := (3 / 20 : ℝ)) (r3 := (172853 / 131072 : ℝ)) h_3' hdR hmL h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (25 / 32 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (1517 / 3200 : ℝ)
          ·
            exact leaf_gap (dL := (709 / 1600 : ℝ)) (dR := (1517 / 3200 : ℝ)) (mL := (25 / 32 : ℝ)) (mR := (13 / 16 : ℝ)) (z := (25 / 32 : ℝ)) (r1 := (231705 / 262144 : ℝ)) (r2 := (91495 / 262144 : ℝ)) (b := (1 / 10 : ℝ)) (r3 := (353475 / 262144 : ℝ)) h_3' h_5 h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (1517 / 3200 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (1517 / 3200 : ℝ)) (dR := (101 / 200 : ℝ)) (mL := (25 / 32 : ℝ)) (mR := (13 / 16 : ℝ)) (z := (25 / 32 : ℝ)) (r1 := (231705 / 262144 : ℝ)) (r2 := (88917 / 262144 : ℝ)) (b := (1 / 10 : ℝ)) (r3 := (353475 / 262144 : ℝ)) h_5' hdR h_4' h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (13 / 16 : ℝ) ≤ m := le_of_not_ge h_2
      by_cases h_3 : d ≤ (709 / 1600 : ℝ)
      ·
        by_cases h_4 : m ≤ (27 / 32 : ℝ)
        ·
          by_cases h_5 : d ≤ (1319 / 3200 : ℝ)
          ·
            exact leaf_gap (dL := (61 / 160 : ℝ)) (dR := (1319 / 3200 : ℝ)) (mL := (13 / 16 : ℝ)) (mR := (27 / 32 : ℝ)) (z := (13 / 16 : ℝ)) (r1 := (118147 / 131072 : ℝ)) (r2 := (44645 / 131072 : ℝ)) (b := (1 / 10 : ℝ)) (r3 := (22049 / 16384 : ℝ)) h_1' h_5 h_2' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (1319 / 3200 : ℝ) ≤ d := le_of_not_ge h_5
            by_cases h_6 : m ≤ (53 / 64 : ℝ)
            ·
              exact leaf_gap (dL := (1319 / 3200 : ℝ)) (dR := (709 / 1600 : ℝ)) (mL := (13 / 16 : ℝ)) (mR := (53 / 64 : ℝ)) (z := (13 / 16 : ℝ)) (r1 := (118147 / 131072 : ℝ)) (r2 := (87029 / 262144 : ℝ)) (b := (1 / 10 : ℝ)) (r3 := (353425 / 262144 : ℝ)) h_5' h_3 h_2' h_6 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (53 / 64 : ℝ) ≤ m := le_of_not_ge h_6
              exact leaf_gap (dL := (1319 / 3200 : ℝ)) (dR := (709 / 1600 : ℝ)) (mL := (53 / 64 : ℝ)) (mR := (27 / 32 : ℝ)) (z := (53 / 64 : ℝ)) (r1 := (238555 / 262144 : ℝ)) (r2 := (20831 / 65536 : ℝ)) (b := (0 : ℝ)) (r3 := (369527 / 262144 : ℝ)) h_5' h_3 h_6' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (27 / 32 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (1319 / 3200 : ℝ)
          ·
            exact leaf_gap (dL := (61 / 160 : ℝ)) (dR := (1319 / 3200 : ℝ)) (mL := (27 / 32 : ℝ)) (mR := (7 / 8 : ℝ)) (z := (27 / 32 : ℝ)) (r1 := (240795 / 262144 : ℝ)) (r2 := (40755 / 131072 : ℝ)) (b := (0 : ℝ)) (r3 := (183929 / 131072 : ℝ)) h_1' h_5 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (1319 / 3200 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_gap (dL := (1319 / 3200 : ℝ)) (dR := (709 / 1600 : ℝ)) (mL := (27 / 32 : ℝ)) (mR := (7 / 8 : ℝ)) (z := (27 / 32 : ℝ)) (r1 := (240795 / 262144 : ℝ)) (r2 := (39723 / 131072 : ℝ)) (b := (0 : ℝ)) (r3 := (369527 / 262144 : ℝ)) h_5' h_3 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (709 / 1600 : ℝ) ≤ d := le_of_not_ge h_3
        by_cases h_4 : m ≤ (27 / 32 : ℝ)
        ·
          by_cases h_5 : d ≤ (1517 / 3200 : ℝ)
          ·
            by_cases h_6 : m ≤ (53 / 64 : ℝ)
            ·
              exact leaf_gap (dL := (709 / 1600 : ℝ)) (dR := (1517 / 3200 : ℝ)) (mL := (13 / 16 : ℝ)) (mR := (53 / 64 : ℝ)) (z := (13 / 16 : ℝ)) (r1 := (118147 / 131072 : ℝ)) (r2 := (21177 / 65536 : ℝ)) (b := (1 / 10 : ℝ)) (r3 := (353475 / 262144 : ℝ)) h_3' h_5 h_2' h_6 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (53 / 64 : ℝ) ≤ m := le_of_not_ge h_6
              exact leaf_gap (dL := (709 / 1600 : ℝ)) (dR := (1517 / 3200 : ℝ)) (mL := (53 / 64 : ℝ)) (mR := (27 / 32 : ℝ)) (z := (53 / 64 : ℝ)) (r1 := (238555 / 262144 : ℝ)) (r2 := (81101 / 262144 : ℝ)) (b := (1 / 20 : ℝ)) (r3 := (5653 / 4096 : ℝ)) h_3' h_5 h_6' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (1517 / 3200 : ℝ) ≤ d := le_of_not_ge h_5
            by_cases h_6 : m ≤ (53 / 64 : ℝ)
            ·
              exact leaf_gap (dL := (1517 / 3200 : ℝ)) (dR := (101 / 200 : ℝ)) (mL := (13 / 16 : ℝ)) (mR := (53 / 64 : ℝ)) (z := (13 / 16 : ℝ)) (r1 := (118147 / 131072 : ℝ)) (r2 := (82321 / 262144 : ℝ)) (b := (1 / 20 : ℝ)) (r3 := (180897 / 131072 : ℝ)) h_5' hdR h_2' h_6 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (53 / 64 : ℝ) ≤ m := le_of_not_ge h_6
              by_cases h_7 : d ≤ (3133 / 6400 : ℝ)
              ·
                exact leaf_gap (dL := (1517 / 3200 : ℝ)) (dR := (3133 / 6400 : ℝ)) (mL := (53 / 64 : ℝ)) (mR := (27 / 32 : ℝ)) (z := (53 / 64 : ℝ)) (r1 := (238555 / 262144 : ℝ)) (r2 := (2463 / 8192 : ℝ)) (b := (0 : ℝ)) (r3 := (370687 / 262144 : ℝ)) h_5' h_7 h_6' h_4 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              · have h_7' : (3133 / 6400 : ℝ) ≤ d := le_of_not_ge h_7
                exact leaf_L (dL := (3133 / 6400 : ℝ)) (mL := (53 / 64 : ℝ)) (mR := (27 / 32 : ℝ)) (z := (53 / 64 : ℝ)) (r1 := (238555 / 262144 : ℝ)) (r2 := (77649 / 262144 : ℝ)) h_7' h_6' h_4 hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (27 / 32 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (1517 / 3200 : ℝ)
          ·
            exact leaf_gap (dL := (709 / 1600 : ℝ)) (dR := (1517 / 3200 : ℝ)) (mL := (27 / 32 : ℝ)) (mR := (7 / 8 : ℝ)) (z := (27 / 32 : ℝ)) (r1 := (240795 / 262144 : ℝ)) (r2 := (77327 / 262144 : ℝ)) (b := (0 : ℝ)) (r3 := (370479 / 262144 : ℝ)) h_3' h_5 h_4' hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (1517 / 3200 : ℝ) ≤ d := le_of_not_ge h_5
            exact leaf_L (dL := (1517 / 3200 : ℝ)) (mL := (27 / 32 : ℝ)) (mR := (7 / 8 : ℝ)) (z := (27 / 32 : ℝ)) (r1 := (240795 / 262144 : ℝ)) (r2 := (18787 / 65536 : ℝ)) h_5' h_4' hmR hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_21 {d m S : ℝ}
    (hdL : (103 / 400 : ℝ) ≤ d) (_hdR : d ≤ (101 / 200 : ℝ)) (hmL : (7 / 8 : ℝ) ≤ m) (hmR : m ≤ (1 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases h_1 : d ≤ (61 / 160 : ℝ)
  ·
    exact leaf_gap (dL := (103 / 400 : ℝ)) (dR := (61 / 160 : ℝ)) (mL := (7 / 8 : ℝ)) (mR := (1 : ℝ)) (z := (7 / 8 : ℝ)) (r1 := (122607 / 131072 : ℝ)) (r2 := (79863 / 262144 : ℝ)) (b := (0 : ℝ)) (r3 := (365463 / 262144 : ℝ)) hdL h_1 hmL hmR hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (61 / 160 : ℝ) ≤ d := le_of_not_ge h_1
    by_cases h_2 : m ≤ (15 / 16 : ℝ)
    ·
      by_cases h_3 : d ≤ (709 / 1600 : ℝ)
      ·
        exact leaf_gap (dL := (61 / 160 : ℝ)) (dR := (709 / 1600 : ℝ)) (mL := (7 / 8 : ℝ)) (mR := (15 / 16 : ℝ)) (z := (7 / 8 : ℝ)) (r1 := (122607 / 131072 : ℝ)) (r2 := (72905 / 262144 : ℝ)) (b := (0 : ℝ)) (r3 := (369527 / 262144 : ℝ)) h_1' h_3 hmL h_2 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (709 / 1600 : ℝ) ≤ d := le_of_not_ge h_3
        exact leaf_L (dL := (709 / 1600 : ℝ)) (mL := (7 / 8 : ℝ)) (mR := (15 / 16 : ℝ)) (z := (7 / 8 : ℝ)) (r1 := (122607 / 131072 : ℝ)) (r2 := (69163 / 262144 : ℝ)) h_3' hmL h_2 hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (15 / 16 : ℝ) ≤ m := le_of_not_ge h_2
      exact leaf_L (dL := (61 / 160 : ℝ)) (mL := (15 / 16 : ℝ)) (mR := (1 : ℝ)) (z := (15 / 16 : ℝ)) (r1 := (63455 / 65536 : ℝ)) (r2 := (1611 / 8192 : ℝ)) h_1' h_2' hmR hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem box_cert_22 {d m S : ℝ}
    (hdL : (101 / 200 : ℝ) ≤ d) (_hdR : d ≤ (1 : ℝ)) (hmL : (1 / 2 : ℝ) ≤ m) (hmR : m ≤ (1 : ℝ))
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases h_1 : m ≤ (3 / 4 : ℝ)
  ·
    by_cases h_2 : d ≤ (301 / 400 : ℝ)
    ·
      by_cases h_3 : m ≤ (5 / 8 : ℝ)
      ·
        exact leaf_gap (dL := (101 / 200 : ℝ)) (dR := (301 / 400 : ℝ)) (mL := (1 / 2 : ℝ)) (mR := (5 / 8 : ℝ)) (z := (5 / 8 : ℝ)) (r1 := (51811 / 65536 : ℝ)) (r2 := (112943 / 262144 : ℝ)) (b := (1 / 2 : ℝ)) (r3 := (151349 / 131072 : ℝ)) hdL h_2 hmL h_3 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (5 / 8 : ℝ) ≤ m := le_of_not_ge h_3
        by_cases h_4 : d ≤ (503 / 800 : ℝ)
        ·
          exact leaf_gap (dL := (101 / 200 : ℝ)) (dR := (503 / 800 : ℝ)) (mL := (5 / 8 : ℝ)) (mR := (3 / 4 : ℝ)) (z := (200 / 299 : ℝ)) (r1 := (107199 / 131072 : ℝ)) (r2 := (106127 / 262144 : ℝ)) (b := (1 / 10 : ℝ)) (r3 := (353475 / 262144 : ℝ)) hdL h_4 h_3' h_1 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (503 / 800 : ℝ) ≤ d := le_of_not_ge h_4
          exact leaf_L (dL := (503 / 800 : ℝ)) (mL := (5 / 8 : ℝ)) (mR := (3 / 4 : ℝ)) (z := (800 / 1097 : ℝ)) (r1 := (223863 / 262144 : ℝ)) (r2 := (41555 / 131072 : ℝ)) h_4' h_3' h_1 hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (301 / 400 : ℝ) ≤ d := le_of_not_ge h_2
      exact leaf_L (dL := (301 / 400 : ℝ)) (mL := (1 / 2 : ℝ)) (mR := (3 / 4 : ℝ)) (z := (3 / 4 : ℝ)) (r1 := (14189 / 16384 : ℝ)) (r2 := (8151 / 32768 : ℝ)) h_2' hmL h_1 hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have h_1' : (3 / 4 : ℝ) ≤ m := le_of_not_ge h_1
    by_cases h_2 : d ≤ (301 / 400 : ℝ)
    ·
      by_cases h_3 : m ≤ (7 / 8 : ℝ)
      ·
        by_cases h_4 : d ≤ (503 / 800 : ℝ)
        ·
          by_cases h_5 : m ≤ (13 / 16 : ℝ)
          ·
            by_cases h_6 : d ≤ (907 / 1600 : ℝ)
            ·
              by_cases h_7 : m ≤ (25 / 32 : ℝ)
              ·
                exact leaf_gap (dL := (101 / 200 : ℝ)) (dR := (907 / 1600 : ℝ)) (mL := (3 / 4 : ℝ)) (mR := (25 / 32 : ℝ)) (z := (3 / 4 : ℝ)) (r1 := (14189 / 16384 : ℝ)) (r2 := (46109 / 131072 : ℝ)) (b := (1 / 10 : ℝ)) (r3 := (353475 / 262144 : ℝ)) hdL h_6 h_1' h_7 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              · have h_7' : (25 / 32 : ℝ) ≤ m := le_of_not_ge h_7
                by_cases h_8 : d ≤ (343 / 640 : ℝ)
                ·
                  exact leaf_gap (dL := (101 / 200 : ℝ)) (dR := (343 / 640 : ℝ)) (mL := (25 / 32 : ℝ)) (mR := (13 / 16 : ℝ)) (z := (25 / 32 : ℝ)) (r1 := (231705 / 262144 : ℝ)) (r2 := (43131 / 131072 : ℝ)) (b := (1 / 20 : ℝ)) (r3 := (180897 / 131072 : ℝ)) hdL h_8 h_7' h_5 hS hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                · have h_8' : (343 / 640 : ℝ) ≤ d := le_of_not_ge h_8
                  exact leaf_L (dL := (343 / 640 : ℝ)) (mL := (25 / 32 : ℝ)) (mR := (13 / 16 : ℝ)) (z := (25 / 32 : ℝ)) (r1 := (231705 / 262144 : ℝ)) (r2 := (83523 / 262144 : ℝ)) h_8' h_7' h_5 hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            · have h_6' : (907 / 1600 : ℝ) ≤ d := le_of_not_ge h_6
              exact leaf_L (dL := (907 / 1600 : ℝ)) (mL := (3 / 4 : ℝ)) (mR := (13 / 16 : ℝ)) (z := (3 / 4 : ℝ)) (r1 := (14189 / 16384 : ℝ)) (r2 := (43131 / 131072 : ℝ)) h_6' h_1' h_5 hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          · have h_5' : (13 / 16 : ℝ) ≤ m := le_of_not_ge h_5
            exact leaf_L (dL := (101 / 200 : ℝ)) (mL := (13 / 16 : ℝ)) (mR := (7 / 8 : ℝ)) (z := (13 / 16 : ℝ)) (r1 := (118147 / 131072 : ℝ)) (r2 := (79863 / 262144 : ℝ)) hdL h_5' h_3 hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · have h_4' : (503 / 800 : ℝ) ≤ d := le_of_not_ge h_4
          exact leaf_L (dL := (503 / 800 : ℝ)) (mL := (3 / 4 : ℝ)) (mR := (7 / 8 : ℝ)) (z := (3 / 4 : ℝ)) (r1 := (14189 / 16384 : ℝ)) (r2 := (79863 / 262144 : ℝ)) h_4' h_1' h_3 hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · have h_3' : (7 / 8 : ℝ) ≤ m := le_of_not_ge h_3
        exact leaf_L (dL := (101 / 200 : ℝ)) (mL := (7 / 8 : ℝ)) (mR := (1 : ℝ)) (z := (7 / 8 : ℝ)) (r1 := (122607 / 131072 : ℝ)) (r2 := (8151 / 32768 : ℝ)) hdL h_3' hmR hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · have h_2' : (301 / 400 : ℝ) ≤ d := le_of_not_ge h_2
      exact leaf_L (dL := (301 / 400 : ℝ)) (mL := (3 / 4 : ℝ)) (mR := (1 : ℝ)) (z := (400 / 499 : ℝ)) (r1 := (14669 / 16384 : ℝ)) (r2 := (29045 / 131072 : ℝ)) h_2' h_1' hmR hLc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Main `PROOF_v146 §3` continuous domain certificate covering `[0, 1] × [0, 1]`: 246 exact
rational rectangles on `[1/100, 1] × [0, 1]` + analytic small-`d` bound on `[0, 1/100]`. -/
theorem holes146_contradiction {d m S : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (hS : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S - b * ((2 * m - 1) * d) ≤ aOpt b d)
    (hLc : cConst < Lval d m) :
    (Lval d m - cConst) ^ 2 ≤ (cConst - 1) * (cConst - S) := by
  by_cases hd_sm : d ≤ (1 / 100 : ℝ)
  · exact small_d_cert hd0 hd_sm hm0 hm1 hS hLc
  · have hd_ge : (1 / 100 : ℝ) ≤ d := le_of_not_ge hd_sm
    by_cases h_2 : m ≤ (1 / 2 : ℝ)
    ·
      by_cases h_3 : d ≤ (101 / 200 : ℝ)
      ·
        by_cases h_4 : m ≤ (1 / 4 : ℝ)
        ·
          exact box_cert_0 hd_ge h_3 hm0 h_4 hS hLc
        · have h_4' : (1 / 4 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (103 / 400 : ℝ)
          ·
            by_cases h_6 : m ≤ (3 / 8 : ℝ)
            ·
              exact box_cert_1 hd_ge h_5 h_4' h_6 hS hLc
            · have h_6' : (3 / 8 : ℝ) ≤ m := le_of_not_ge h_6
              by_cases h_7 : d ≤ (107 / 800 : ℝ)
              ·
                by_cases h_8 : m ≤ (7 / 16 : ℝ)
                ·
                  exact box_cert_2 hd_ge h_7 h_6' h_8 hS hLc
                · have h_8' : (7 / 16 : ℝ) ≤ m := le_of_not_ge h_8
                  by_cases h_9 : d ≤ (23 / 320 : ℝ)
                  ·
                    by_cases h_10 : m ≤ (15 / 32 : ℝ)
                    ·
                      exact box_cert_3 hd_ge h_9 h_8' h_10 hS hLc
                    · have h_10' : (15 / 32 : ℝ) ≤ m := le_of_not_ge h_10
                      by_cases h_11 : d ≤ (131 / 3200 : ℝ)
                      ·
                        exact box_cert_4 hd_ge h_11 h_10' h_2 hS hLc
                      · have h_11' : (131 / 3200 : ℝ) ≤ d := le_of_not_ge h_11
                        exact box_cert_5 h_11' h_9 h_10' h_2 hS hLc
                  · have h_9' : (23 / 320 : ℝ) ≤ d := le_of_not_ge h_9
                    exact box_cert_6 h_9' h_7 h_8' h_2 hS hLc
              · have h_7' : (107 / 800 : ℝ) ≤ d := le_of_not_ge h_7
                exact box_cert_7 h_7' h_5 h_6' h_2 hS hLc
          · have h_5' : (103 / 400 : ℝ) ≤ d := le_of_not_ge h_5
            exact box_cert_8 h_5' h_3 h_4' h_2 hS hLc
      · have h_3' : (101 / 200 : ℝ) ≤ d := le_of_not_ge h_3
        exact box_cert_9 h_3' hd1 hm0 h_2 hS hLc
    · have h_2' : (1 / 2 : ℝ) ≤ m := le_of_not_ge h_2
      by_cases h_3 : d ≤ (101 / 200 : ℝ)
      ·
        by_cases h_4 : m ≤ (3 / 4 : ℝ)
        ·
          by_cases h_5 : d ≤ (103 / 400 : ℝ)
          ·
            by_cases h_6 : m ≤ (5 / 8 : ℝ)
            ·
              by_cases h_7 : d ≤ (107 / 800 : ℝ)
              ·
                by_cases h_8 : m ≤ (9 / 16 : ℝ)
                ·
                  by_cases h_9 : d ≤ (23 / 320 : ℝ)
                  ·
                    by_cases h_10 : m ≤ (17 / 32 : ℝ)
                    ·
                      by_cases h_11 : d ≤ (131 / 3200 : ℝ)
                      ·
                        by_cases h_12 : m ≤ (33 / 64 : ℝ)
                        ·
                          exact box_cert_10 hd_ge h_11 h_2' h_12 hS hLc
                        · have h_12' : (33 / 64 : ℝ) ≤ m := le_of_not_ge h_12
                          exact box_cert_11 hd_ge h_11 h_12' h_10 hS hLc
                      · have h_11' : (131 / 3200 : ℝ) ≤ d := le_of_not_ge h_11
                        exact box_cert_12 h_11' h_9 h_2' h_10 hS hLc
                    · have h_10' : (17 / 32 : ℝ) ≤ m := le_of_not_ge h_10
                      exact box_cert_13 hd_ge h_9 h_10' h_8 hS hLc
                  · have h_9' : (23 / 320 : ℝ) ≤ d := le_of_not_ge h_9
                    exact box_cert_14 h_9' h_7 h_2' h_8 hS hLc
                · have h_8' : (9 / 16 : ℝ) ≤ m := le_of_not_ge h_8
                  exact box_cert_15 hd_ge h_7 h_8' h_6 hS hLc
              · have h_7' : (107 / 800 : ℝ) ≤ d := le_of_not_ge h_7
                exact box_cert_16 h_7' h_5 h_2' h_6 hS hLc
            · have h_6' : (5 / 8 : ℝ) ≤ m := le_of_not_ge h_6
              exact box_cert_17 hd_ge h_5 h_6' h_4 hS hLc
          · have h_5' : (103 / 400 : ℝ) ≤ d := le_of_not_ge h_5
            exact box_cert_18 h_5' h_3 h_2' h_4 hS hLc
        · have h_4' : (3 / 4 : ℝ) ≤ m := le_of_not_ge h_4
          by_cases h_5 : d ≤ (103 / 400 : ℝ)
          ·
            exact box_cert_19 hd_ge h_5 h_4' hm1 hS hLc
          · have h_5' : (103 / 400 : ℝ) ≤ d := le_of_not_ge h_5
            by_cases h_6 : m ≤ (7 / 8 : ℝ)
            ·
              exact box_cert_20 h_5' h_3 h_4' h_6 hS hLc
            · have h_6' : (7 / 8 : ℝ) ≤ m := le_of_not_ge h_6
              exact box_cert_21 h_5' h_3 h_6' hm1 hS hLc
      · have h_3' : (101 / 200 : ℝ) ≤ d := le_of_not_ge h_3
        exact box_cert_22 h_3' hd1 h_2' hm1 hS hLc

end Holes146Cert
end OpenQuantumProblem15
