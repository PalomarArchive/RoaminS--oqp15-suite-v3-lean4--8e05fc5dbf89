module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.NeutralLines
public import OQP15V3.PPTSufficiency
public import OQP15V3.ConeDuality

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix Finset

namespace OpenQuantumProblem15
namespace TwoLargest2x3

open PurityContact Blocks NeutralLines GurvitsBarnum.Contr

/-! ## Section 1: Scalar Radicand `F_b` & Optimization on `[0, d]` (`PROOF_v146 §2`) -/

/-- The interpolation radicand `F_b(x) = 1 + 4(1 - b)x - 4(1 - b²)x²`. -/
def Fb (b x : ℝ) : ℝ :=
  1 + 4 * (1 - b) * x - 4 * (1 - b ^ 2) * x ^ 2

/-- Optimal point `x₀ = min(d, 1 / (2 + 2 b))` for `F_b` on `[0, d]`. -/
noncomputable def xOpt (b d : ℝ) : ℝ :=
  min d (1 / (2 + 2 * b))

/-- Optimal bound `a(b, d) = (1 + √(F_b(x₀))) / 2`. -/
noncomputable def aOpt (b d : ℝ) : ℝ :=
  (1 + Real.sqrt (Fb b (xOpt b d))) / 2

private lemma herm_dot_symm {ι : Type} [Fintype ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (u v : ι → ℂ) : star (star u ⬝ᵥ H *ᵥ v) = star v ⬝ᵥ H *ᵥ u := by
  simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, star_star, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hH.apply i j]; ring

private lemma herm_im_zero {ι : Type} [Fintype ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (v : ι → ℂ) : (star v ⬝ᵥ H *ᵥ v).im = 0 := by
  have hst := herm_dot_symm hH v v
  have him := congrArg Complex.im hst
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma Fb_one_le_xOpt {b d : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) (hd0 : 0 ≤ d) (_hd1 : d ≤ 1) :
    1 ≤ Fb b (xOpt b d) := by
  have hx0_nn : 0 ≤ xOpt b d := le_min hd0 (by positivity)
  have hx0_le : xOpt b d ≤ 1 / (2 + 2 * b) := min_le_right _ _
  have hden : 0 < 1 + b := by linarith
  have h1 : xOpt b d * (1 + b) ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hx0_le (show 0 ≤ 2 + 2 * b by linarith)
    rw [div_mul_cancel₀ _ (by linarith : (2 + 2 * b : ℝ) ≠ 0)] at this
    linarith
  have hfac : Fb b (xOpt b d) - 1 = 4 * (1 - b) * xOpt b d * (1 - (1 + b) * xOpt b d) := by
    unfold Fb; ring
  have hpos1 : 0 ≤ 4 * (1 - b) * xOpt b d := by nlinarith
  have hpos2 : 0 ≤ 1 - (1 + b) * xOpt b d := by linarith
  linarith [mul_nonneg hpos1 hpos2]

lemma Fb_le_xOpt {b d x : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (_hx0 : 0 ≤ x) (hxd : x ≤ d) :
    Fb b x ≤ Fb b (xOpt b d) := by
  have hden : 0 < 2 + 2 * b := by linarith
  have h1mb2 : 0 < 1 - b ^ 2 := by nlinarith
  by_cases hcmp : d ≤ 1 / (2 + 2 * b)
  · rw [xOpt, min_eq_left hcmp]
    have hdiff : Fb b d - Fb b x =
        4 * (1 - b) * (d - x) * (1 - (1 + b) * (d + x)) := by unfold Fb; ring
    have hdx_le : (1 + b) * (d + x) ≤ 1 := by
      have hd' : (2 + 2 * b) * d ≤ 1 := (le_div_iff₀' hden).mp hcmp
      nlinarith
    have hprod := mul_nonneg (show 0 ≤ 4 * (1 - b) * (d - x) by nlinarith) (sub_nonneg.mpr hdx_le)
    linarith
  · push Not at hcmp
    rw [xOpt, min_eq_right hcmp.le]
    let v : ℝ := 1 / (2 + 2 * b)
    have hv_eq : 4 * (1 - b ^ 2) * v = 2 * (1 - b) := by
      dsimp only [v]; field_simp [hden.ne']; ring
    have hcomp : Fb b v - Fb b x = 4 * (1 - b ^ 2) * (x - v) ^ 2 := by
      unfold Fb
      have hv2 : 4 * (1 - b ^ 2) * v ^ 2 = 2 * (1 - b) * v := by
        rw [sq v, ← mul_assoc, hv_eq]
      have hexp : 4 * (1 - b ^ 2) * (x - v) ^ 2 =
          4 * (1 - b ^ 2) * x ^ 2 - 2 * (4 * (1 - b ^ 2) * v) * x + 4 * (1 - b ^ 2) * v ^ 2 := by ring
      rw [hv_eq, hv2] at hexp
      linarith only [hexp, hv2]
    have hnn : 0 ≤ 4 * (1 - b ^ 2) * (x - v) ^ 2 := by positivity
    linarith

lemma Fb_direct_bound {b d lam : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hlam : d ≤ lam) :
    1 + 4 * b * d * (1 - 2 * lam) + 4 * b ^ 2 * d ^ 2 ≤ Fb b (xOpt b d) := by
  have hstep1 : 1 + 4 * b * d * (1 - 2 * lam) + 4 * b ^ 2 * d ^ 2 ≤
      1 + 4 * b * d * (1 - 2 * d) + 4 * b ^ 2 * d ^ 2 := by
    have : 0 ≤ 8 * b * d * (lam - d) :=
      mul_nonneg (mul_nonneg (by linarith) hd0) (sub_nonneg.mpr hlam)
    linarith
  by_cases hd3 : d ≤ 1 / 3
  · have hx0_eq : xOpt b d = d := by
      unfold xOpt; apply min_eq_left
      have h1 : (2 + 2 * b) * d ≤ 1 := by nlinarith
      exact (le_div_iff₀' (by linarith : (0 : ℝ) < 2 + 2 * b)).mpr h1
    rw [hx0_eq]
    have hgap : Fb b d - (1 + 4 * b * d * (1 - 2 * d) + 4 * b ^ 2 * d ^ 2) =
        4 * (1 - 2 * b) * d * (1 - d) := by unfold Fb; ring
    have hnn : 0 ≤ 4 * (1 - 2 * b) * d * (1 - d) :=
      mul_nonneg (mul_nonneg (by linarith) hd0) (sub_nonneg.mpr hd1)
    linarith
  · push Not at hd3
    have hparab : 1 + 4 * b * d * (1 - 2 * d) + 4 * b ^ 2 * d ^ 2 ≤ 4 / 3 := by
      have h2mb : 0 < 2 - b := by linarith
      have hsq : 0 ≤ b * (1 - 2 * (2 - b) * d) ^ 2 := by positivity
      have h1 : (2 - b) * (1 + 4 * b * d * (1 - 2 * d) + 4 * b ^ 2 * d ^ 2) ≤ 2 := by
        nlinarith [hsq]
      have h2 : 2 ≤ (4 / 3 : ℝ) * (2 - b) := by linarith
      nlinarith
    have hFb13 : (4 / 3 : ℝ) ≤ Fb b (1 / 3) := by
      unfold Fb; nlinarith [show 0 ≤ (1 - 2 * b) * (5 - 2 * b) by nlinarith]
    have hFb_opt : Fb b (1 / 3) ≤ Fb b (xOpt b d) := Fb_le_xOpt hb0 hb1 (by norm_num) hd3.le
    linarith

lemma half_le_aOpt {b d : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    1 ≤ aOpt b d := by
  have h1 := Fb_one_le_xOpt hb0 hb1 hd0 hd1
  have hrt : 1 ≤ Real.sqrt (Fb b (xOpt b d)) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
  unfold aOpt; linarith

/-! ## Section 2: Direct PSD Bound (`M.PosSemidef`, `PROOF_v146 §2` "Pur direct") -/

private lemma direct_quadratic_2x2 {b d lam a : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hlam0 : d ≤ lam) (hlam1 : lam ≤ 1)
    (ha_def : a = aOpt b d) (x y : ℝ) :
    x ^ 2 - 2 * b * d * (x * Real.sqrt lam - y * Real.sqrt (1 - lam)) ^ 2 +
      b * d * (x ^ 2 + y ^ 2) ≤ a * (x ^ 2 + y ^ 2) := by
  have hl0 : 0 ≤ lam := hd0.trans hlam0
  have hl1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  let R : ℝ := Real.sqrt (Fb b (xOpt b d))
  have hF1 : 1 ≤ Fb b (xOpt b d) := Fb_one_le_xOpt hb0 hb1 hd0 hd1
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hR2 : R ^ 2 = Fb b (xOpt b d) := Real.sq_sqrt (by linarith)
  have ha_eq : a = (1 + R) / 2 := by rw [ha_def, aOpt]
  have hdisc : 1 + 4 * b * d * (1 - 2 * lam) + 4 * b ^ 2 * d ^ 2 ≤ R ^ 2 := by
    rw [hR2]; exact Fb_direct_bound hb0 hb1 hd0 hd1 hlam0
  -- Matrix `A = a I - M_2` has diagonal entries `A00 = (R - 1)/2 - bd(1 - 2λ)`, `A11 = (R + 1)/2 + bd(1 - 2λ)`,
  -- off-diagonal `A01 = -2 bd √(λ(1-λ))`.
  -- Check `A00 ≥ 0`, `A11 ≥ 0`, `A00 * A11 - A01² = (R² - (1 + 4bd(1-2λ) + 4b²d²))/4 ≥ 0`!
  let A00 : ℝ := (R - 1) / 2 - b * d * (1 - 2 * lam)
  let A11 : ℝ := (R + 1) / 2 + b * d * (1 - 2 * lam)
  let A01 : ℝ := -2 * b * d * (Real.sqrt lam * Real.sqrt (1 - lam))
  have hdet : A00 * A11 - A01 ^ 2 =
      (R ^ 2 - (1 + 4 * b * d * (1 - 2 * lam) + 4 * b ^ 2 * d ^ 2)) / 4 := by
    dsimp only [A00, A11, A01]
    have hsq1 : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hl0
    have hsq2 : Real.sqrt (1 - lam) ^ 2 = 1 - lam := Real.sq_sqrt hl1
    have hprod : (Real.sqrt lam * Real.sqrt (1 - lam)) ^ 2 = lam * (1 - lam) := by
      rw [mul_pow, hsq1, hsq2]
    rw [mul_pow, hprod]; ring
  have hdet_nn : 0 ≤ A00 * A11 - A01 ^ 2 := by rw [hdet]; linarith
  have hsum_pos : 0 < A00 + A11 := by dsimp only [A00, A11]; linarith
  have hA00_nn : 0 ≤ A00 := by
    by_contra! hlt
    have hA11_pos : 0 < A11 := by linarith
    have hprod_neg : A00 * A11 < 0 := mul_neg_of_neg_of_pos hlt hA11_pos
    nlinarith [sq_nonneg A01]
  have hA11_nn : 0 ≤ A11 := by
    by_contra! hlt
    have hA00_pos : 0 < A00 := by linarith
    have hprod_neg : A00 * A11 < 0 := mul_neg_of_pos_of_neg hA00_pos hlt
    nlinarith [sq_nonneg A01]
  have hform_eq : a * (x ^ 2 + y ^ 2) -
      (x ^ 2 - 2 * b * d * (x * Real.sqrt lam - y * Real.sqrt (1 - lam)) ^ 2 +
        b * d * (x ^ 2 + y ^ 2)) =
      A00 * x ^ 2 + 2 * A01 * x * y + A11 * y ^ 2 := by
    rw [ha_eq]
    have hsq1 : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hl0
    have hsq2 : Real.sqrt (1 - lam) ^ 2 = 1 - lam := Real.sq_sqrt hl1
    dsimp only [A00, A11, A01]
    rw [sub_sq, mul_pow, mul_pow, hsq1, hsq2]; ring
  have hpsd : 0 ≤ A00 * x ^ 2 + 2 * A01 * x * y + A11 * y ^ 2 := by
    rcases hA00_nn.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul] at hdet_nn
      have hA01_0 : A01 = 0 := by nlinarith [sq_nonneg A01]
      rw [← h0, hA01_0]; nlinarith [sq_nonneg y]
    · have : A00 * (A00 * x ^ 2 + 2 * A01 * x * y + A11 * y ^ 2) =
          (A00 * x + A01 * y) ^ 2 + (A00 * A11 - A01 ^ 2) * y ^ 2 := by ring
      have hnn : 0 ≤ A00 * (A00 * x ^ 2 + 2 * A01 * x * y + A11 * y ^ 2) := by
        rw [this]; positivity
      exact nonneg_of_mul_nonneg_right hnn hpos
  linarith only [hform_eq, hpsd]

/-- `PROOF_v146 §2` ("Pur direct"): `M = ((a I + b d Z) ⊗ I_3) - K` is positive semidefinite
for every rank-2 projector `K` on `ℂ^2 ⊗ ℂ^3` with `TrB K = diag(1 + d, 1 - d)`. -/
theorem direct_psd {d b : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    {K : State 2 3} (hKh : K.IsHermitian) (hKid : K * K = K) (hKtr : K.trace = 2)
    (hK00 : (TrB K 0 0).re = 1 + d) :
    let Z2 : Sq 2 := diagonal ![1, -1]
    let M : State 2 3 := (((aOpt b d : ℝ) : ℂ) • (1 : Sq 2) + ((b * d : ℝ) : ℂ) • Z2) ⊗ₖ (1 : Sq 3) - K
    M.PosSemidef := by
  intro Z2 M
  have hM_herm : M.IsHermitian := by
    have hZ2 : Z2.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Z2]
    have hL : ((((aOpt b d : ℝ) : ℂ) • (1 : Sq 2) + ((b * d : ℝ) : ℂ) • Z2) ⊗ₖ (1 : Sq 3)).IsHermitian := by
      rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, conjTranspose_add,
        conjTranspose_smul, conjTranspose_smul, conjTranspose_one, hZ2.eq,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    exact hL.sub hKh
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM_herm, fun v => ?_⟩
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · -- Prove `0 ≤ (star v ⬝ᵥ M *ᵥ v).re`.
    by_cases hv0 : v = 0
    · subst hv0; simp
    let P0 : State 2 3 := (diagonal ![1, 0] : Sq 2) ⊗ₖ (1 : Sq 3)
    have hP0_apply (x : Fin 2 × Fin 3 → ℂ) (p : Fin 2 × Fin 3) :
        (P0 *ᵥ x) p = if p.1 = 0 then x p else 0 := by
      rcases p with ⟨i, j⟩
      simp only [P0, mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
        diagonal_apply, Fin.sum_univ_two]
      fin_cases i <;> simp
    have hP0_q (x : Fin 2 × Fin 3 → ℂ) :
        (star x ⬝ᵥ P0 *ᵥ x).re = ∑ j : Fin 3, ‖x (0, j)‖ ^ 2 := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hP0_apply, ↓reduceIte,
        show (1 : Fin 2) ≠ 0 by decide, mul_zero, sum_const_zero, add_zero, Pi.star_apply,
        Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]
    have hM_val : (star v ⬝ᵥ M *ᵥ v).re =
        aOpt b d * (star v ⬝ᵥ v).re + b * d * (2 * (star v ⬝ᵥ P0 *ᵥ v).re - (star v ⬝ᵥ v).re) -
          (star v ⬝ᵥ K *ᵥ v).re := by
      have h1 : (((((aOpt b d : ℝ) : ℂ) • (1 : Sq 2) + ((b * d : ℝ) : ℂ) • Z2) ⊗ₖ (1 : Sq 3)) *ᵥ v) =
          (((aOpt b d : ℝ) : ℂ) • v + ((b * d : ℝ) : ℂ) • (2 • (P0 *ᵥ v) - v)) := by
        funext ⟨i, j⟩
        simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Matrix.add_apply,
          Matrix.smul_apply, Matrix.one_apply, Z2, diagonal_apply, Fin.sum_univ_two,
          Pi.add_apply, Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul, Nat.cast_ofNat]
        fin_cases i
        · simp [hP0_apply, Complex.ofReal_mul]; ring
        · simp [hP0_apply, Complex.ofReal_mul]; ring
      have hsub : M *ᵥ v =
          (((aOpt b d : ℝ) : ℂ) • v + ((b * d : ℝ) : ℂ) • (2 • (P0 *ᵥ v) - v)) - K *ᵥ v := by
        dsimp only [M]; rw [Matrix.sub_mulVec, h1]
      rw [hsub, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_sub,
        dotProduct_smul]
      simp only [smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul]
      have h2re : ((2 : ℕ) • (star v ⬝ᵥ P0 *ᵥ v)).re = 2 * (star v ⬝ᵥ P0 *ᵥ v).re := by
        rw [nsmul_eq_mul]; simp
      rw [h2re]
    rw [hM_val]
    have hK_psd : K.PosSemidef := Budget.projection_pos hKh hKid
    have hP0_herm : P0.IsHermitian := by
      have hD : (diagonal ![1, 0] : Sq 2).IsHermitian := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hD.eq]
    have hP0_id : P0 * P0 = P0 := by
      dsimp only [P0]; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hP0_psd : P0.PosSemidef := Budget.projection_pos hP0_herm hP0_id
    -- Decompose `v = vK + v⊥` with `vK = K *ᵥ v` and `v⊥ = v - vK`.
    let vK : Fin 2 × Fin 3 → ℂ := K *ᵥ v
    let vC : Fin 2 × Fin 3 → ℂ := v - vK
    have hKvK : K *ᵥ vK = vK := by dsimp only [vK]; rw [mulVec_mulVec, hKid]
    have hKvC : K *ᵥ vC = 0 := by dsimp only [vC]; rw [mulVec_sub, hKvK, sub_self]
    have hv_eq : v = vK + vC := by dsimp only [vC]; abel
    have horth : star vK ⬝ᵥ vC = 0 := by
      calc star vK ⬝ᵥ vC = star (K *ᵥ vK) ⬝ᵥ vC := by rw [hKvK]
        _ = star vK ⬝ᵥ K *ᵥ vC := by rw [star_mulVec, hKh.eq, ← dotProduct_mulVec]
        _ = 0 := by rw [hKvC, dotProduct_zero]
    have hv_norm_split : (star v ⬝ᵥ v).re = (star vK ⬝ᵥ vK).re + (star vC ⬝ᵥ vC).re := by
      have h1 : star v ⬝ᵥ v = star vK ⬝ᵥ vK + star vC ⬝ᵥ vC := by
        conv_lhs => rw [hv_eq]
        rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, horth]
        have horth' : star vC ⬝ᵥ vK = 0 := by
          have := congrArg star horth
          simpa only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star, star_zero] using this
        rw [horth']; ring
      rw [h1, Complex.add_re]
    have hv_K_val : (star v ⬝ᵥ K *ᵥ v).re = (star vK ⬝ᵥ vK).re := by
      have h1 : star v ⬝ᵥ K *ᵥ v = star vK ⬝ᵥ vK := by
        conv_lhs => rw [hv_eq, mulVec_add, hKvK, hKvC, add_zero, star_add, add_dotProduct]
        have horth' : star vC ⬝ᵥ vK = 0 := by
          have := congrArg star horth
          simpa only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star, star_zero] using this
        rw [horth', add_zero]
      rw [h1]
    have ha1 : 1 ≤ aOpt b d := half_le_aOpt hb0 hb1 hd0 hd1
    have hbd_le : b * d ≤ 1 / 2 := by nlinarith
    have hv_nn : 0 ≤ (star v ⬝ᵥ v).re := by
      have : (star v ⬝ᵥ v).re = ∑ p, ‖v p‖ ^ 2 := by
        simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum]
      rw [this]; exact sum_nonneg fun _ _ => sq_nonneg _
    have hvK_nn : 0 ≤ (star vK ⬝ᵥ vK).re := by
      have : (star vK ⬝ᵥ vK).re = ∑ p, ‖vK p‖ ^ 2 := by
        simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum]
      rw [this]; exact sum_nonneg fun _ _ => sq_nonneg _
    have hvC_nn : 0 ≤ (star vC ⬝ᵥ vC).re := by
      have : (star vC ⬝ᵥ vC).re = ∑ p, ‖vC p‖ ^ 2 := by
        simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum]
      rw [this]; exact sum_nonneg fun _ _ => sq_nonneg _
    have hP0_v_nn : 0 ≤ (star v ⬝ᵥ P0 *ᵥ v).re := by rw [hP0_q]; exact sum_nonneg fun _ _ => sq_nonneg _
    -- Case 1: `vK = 0` (`(star vK ⬝ᵥ vK).re = 0`).
    by_cases hvK0 : (star vK ⬝ᵥ vK).re = 0
    · rw [hv_K_val, hvK0]
      nlinarith [mul_nonneg (show 0 ≤ b * d by positivity) hP0_v_nn]
    -- Now `0 < (star vK ⬝ᵥ vK).re`. Define unit `u = vK / ‖vK‖`, `x = ‖vK‖ > 0`, `λ = ⟨u, P0 u⟩ ∈ [d, 1]`.
    have hx_pos : 0 < (star vK ⬝ᵥ vK).re := lt_of_le_of_ne hvK_nn (Ne.symm hvK0)
    let x : ℝ := Real.sqrt (star vK ⬝ᵥ vK).re
    have hx_p : 0 < x := Real.sqrt_pos.mpr hx_pos
    have hx2 : x ^ 2 = (star vK ⬝ᵥ vK).re := Real.sq_sqrt hvK_nn
    let u : Fin 2 × Fin 3 → ℂ := ((x⁻¹ : ℝ) : ℂ) • vK
    have hu_K : K *ᵥ u = u := by dsimp only [u]; rw [Matrix.mulVec_smul, hKvK]
    have hu_norm : (star u ⬝ᵥ u).re = 1 := by
      simp only [u, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
      rw [← sq, ← hx2]; field_simp [hx_p.ne']
    have hu_normC : star u ⬝ᵥ u = 1 := by
      have hst : star (star u ⬝ᵥ u) = star u ⬝ᵥ u := by
        simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star]
      have him := congrArg Complex.im hst
      simp only [Complex.star_def, Complex.conj_im] at him
      exact Complex.ext (by rw [hu_norm, Complex.one_re]) (by rw [Complex.one_im]; linarith)
    let lam : ℝ := (star u ⬝ᵥ P0 *ᵥ u).re
    -- Prove `d ≤ lam ≤ 1` via `K - |u⟩⟨u| ⪰ 0` and `P0 ⪯ 1`!
    have hlam_le1 : lam ≤ 1 := by
      have hle : (star u ⬝ᵥ P0 *ᵥ u).re ≤ (star u ⬝ᵥ u).re := by
        rw [hP0_q]
        have htot : (star u ⬝ᵥ u).re = (∑ j : Fin 3, ‖u (0, j)‖ ^ 2) + ∑ j : Fin 3, ‖u (1, j)‖ ^ 2 := by
          simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
            Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum]
        rw [htot]
        linarith [show 0 ≤ ∑ j : Fin 3, ‖u (1, j)‖ ^ 2 from sum_nonneg fun _ _ => sq_nonneg _]
      linarith [hu_norm]
    have hlam_ge_d : d ≤ lam := by
      let R' : State 2 3 := K - vecMulVec u (star u)
      have hR'_psd : R'.PosSemidef := by
        have h1 : R' = K * (1 - vecMulVec u (star u)) * Kᴴ := by
          have hPuu : K * vecMulVec u (star u) = vecMulVec u (star u) := by
            rw [mul_vecMulVec, hu_K]
          have hPuuR : vecMulVec u (star u) * K = vecMulVec u (star u) := by
            have := congrArg conjTranspose hPuu
            rw [conjTranspose_mul, hKh.eq, (posSemidef_vecMulVec_self_star u).isHermitian.eq] at this
            exact this
          rw [mul_sub, Matrix.mul_one, hPuu, sub_mul, hKh.eq, hKid, hPuuR]
        rw [h1]
        have h1mu : (1 - vecMulVec u (star u)).PosSemidef := by
          apply Budget.projection_pos
            (isHermitian_one.sub (posSemidef_vecMulVec_self_star u).isHermitian)
          rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
          have hsq : vecMulVec u (star u) * vecMulVec u (star u) = vecMulVec u (star u) := by
            rw [mul_vecMulVec]
            have hvv : vecMulVec u (star u) *ᵥ u = u := by
              funext p
              simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply]
              calc ∑ q, u p * star (u q) * u q = u p * ∑ q, star (u q) * u q := by
                      rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
                _ = u p := by
                      change u p * (star u ⬝ᵥ u) = u p
                      rw [hu_normC, mul_one]
            rw [hvv]
          rw [hsq]; abel
        exact h1mu.mul_mul_conjTranspose_same K
      have h1mP0 : (1 - P0).PosSemidef := by
        apply Budget.projection_pos (isHermitian_one.sub hP0_herm)
        rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP0_id]; abel
      have htr_nn : 0 ≤ (R' * (1 - P0)).trace.re := by
        obtain ⟨r, w, hw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp h1mP0
        rw [hw, Matrix.mul_sum, trace_sum, Complex.re_sum]
        refine sum_nonneg fun i _ => ?_
        rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
        exact (Complex.nonneg_iff.mp (hR'_psd.dotProduct_mulVec_nonneg (w i))).1
      have htr_R' : R'.trace.re = 1 := by
        rw [show R' = K - vecMulVec u (star u) from rfl, trace_sub, Complex.sub_re, hKtr,
          trace_vecMulVec, dotProduct_comm, hu_norm]
        norm_num
      have htr_KP0 : (K * P0).trace.re = 1 + d := by
        have : (K * P0).trace = TrB K 0 0 := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, P0,
            kronecker_apply, Matrix.one_apply, diagonal_apply, Fin.sum_univ_two, TrB]
          simp
        rw [this, hK00]
      have htr_uuP0 : (vecMulVec u (star u) * P0).trace.re = lam := by
        rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
      rw [mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re, htr_R'] at htr_nn
      have hRP0 : (R' * P0).trace.re = 1 + d - lam := by
        rw [show R' = K - vecMulVec u (star u) from rfl, sub_mul, trace_sub, Complex.sub_re,
          htr_KP0, htr_uuP0]
      linarith
    have hlam0 : 0 ≤ lam := hd0.trans hlam_ge_d
    have hlam1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam_le1
    -- Lower-bound `(star v ⬝ᵥ P0 *ᵥ v).re` using `v = x • u + vC` with `u ⟂ vC`!
    -- Specifically, write `P0 *ᵥ u = q` (`‖q‖² = lam`), `(1 - P0) *ᵥ u = q'` (`‖q'‖² = 1 - lam`),
    -- and let `y = |⟨√(1-λ) q - √λ q', vC⟩| / √(λ(1-λ))` (or directly `‖P0 *ᵥ v‖² ≥ (x √λ - y √(1-λ))²` with `y² ≤ ‖vC‖²`).
    have hex_y : ∃ y : ℝ, y ^ 2 ≤ (star vC ⬝ᵥ vC).re ∧
        (x * Real.sqrt lam - y * Real.sqrt (1 - lam)) ^ 2 ≤ (star v ⬝ᵥ P0 *ᵥ v).re := by
      by_cases hl_edge : lam = 0 ∨ lam = 1
      · refine ⟨0, by simpa using hvC_nn, ?_⟩
        rw [zero_mul, sub_zero, mul_pow, Real.sq_sqrt hlam0]
        have hP0_vK : P0 *ᵥ vK = ((lam : ℝ) : ℂ) • vK := by
          have hP0_u : P0 *ᵥ u = ((lam : ℝ) : ℂ) • u := by
            rcases hl_edge with h0 | h1
            · rw [h0, Complex.ofReal_zero, zero_smul]
              have hsum0 : ∑ j : Fin 3, ‖u (0, j)‖ ^ 2 = 0 := by rw [← hP0_q]; exact h0
              funext ⟨i, j⟩
              rw [hP0_apply]; split_ifs with hi
              · subst hi
                have hj := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖u (0, k)‖).mp hsum0 j (mem_univ j)
                exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
              · rfl
            · rw [h1, Complex.ofReal_one, one_smul]
              have hsum1 : ∑ j : Fin 3, ‖u (1, j)‖ ^ 2 = 0 := by
                have htot : (star u ⬝ᵥ u).re = (∑ j : Fin 3, ‖u (0, j)‖ ^ 2) + ∑ j : Fin 3, ‖u (1, j)‖ ^ 2 := by
                  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
                    Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum]
                have h0 : ∑ j : Fin 3, ‖u (0, j)‖ ^ 2 = 1 := by rw [← hP0_q]; exact h1
                linarith [hu_norm]
              funext ⟨i, j⟩
              rw [hP0_apply]; split_ifs with hi
              · rfl
              · have hi1 : i = 1 := by fin_cases i <;> simp_all
                subst hi1
                have hj := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖u (1, k)‖).mp hsum1 j (mem_univ j)
                exact (norm_eq_zero.mp (sq_eq_zero_iff.mp hj)).symm
          have hvK_u : vK = (x : ℂ) • u := by
            dsimp only [u]; rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hx_p.ne',
              Complex.ofReal_one, one_smul]
          rw [hvK_u, Matrix.mulVec_smul, hP0_u, smul_comm]
        have hcross0 : star vK ⬝ᵥ P0 *ᵥ vC = 0 := by
          rw [dotProduct_mulVec, ← hP0_herm.eq, ← star_mulVec, hP0_vK, star_smul, smul_dotProduct,
            horth, smul_zero]
        have hcross0' : star vC ⬝ᵥ P0 *ᵥ vK = 0 := by
          rw [hP0_vK, dotProduct_smul]
          have : star vC ⬝ᵥ vK = 0 := by
            have := congrArg star horth
            simpa only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star, star_zero] using this
          rw [this, smul_zero]
        have hsplit : (star v ⬝ᵥ P0 *ᵥ v).re = x ^ 2 * lam + (star vC ⬝ᵥ P0 *ᵥ vC).re := by
          conv_lhs => rw [hv_eq]
          rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
            hcross0, hcross0', add_zero, zero_add, Complex.add_re, hP0_vK, dotProduct_smul,
            smul_eq_mul, Complex.re_ofReal_mul, ← hx2]
          ring
        have hP0_vC_nn : 0 ≤ (star vC ⬝ᵥ P0 *ᵥ vC).re := by
          rw [hP0_q]; exact sum_nonneg fun _ _ => sq_nonneg _
        linarith
      · push Not at hl_edge
        have hlp : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hl_edge.1)
        have hl1p : 0 < 1 - lam := sub_pos.mpr (lt_of_le_of_ne hlam_le1 hl_edge.2)
        -- Define unit `q = P0 u / √λ` and `q' = (1 - P0) u / √(1 - λ)` and `uPerp = √(1-λ) q - √λ q'`.
        let rl : ℝ := Real.sqrt lam
        let r1 : ℝ := Real.sqrt (1 - lam)
        have hrl_p : 0 < rl := Real.sqrt_pos.mpr hlp
        have hr1_p : 0 < r1 := Real.sqrt_pos.mpr hl1p
        have hrl2 : rl ^ 2 = lam := Real.sq_sqrt hlam0
        have hr12 : r1 ^ 2 = 1 - lam := Real.sq_sqrt hlam1
        let q : Fin 2 × Fin 3 → ℂ := ((rl⁻¹ : ℝ) : ℂ) • (P0 *ᵥ u)
        have hq_norm : star q ⬝ᵥ q = 1 := by
          have hP0_sq : star (P0 *ᵥ u) ⬝ᵥ (P0 *ᵥ u) = (lam : ℂ) := by
            rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hP0_herm.eq, hP0_id]
            exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact herm_im_zero hP0_herm u)
          simp only [q, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, hP0_sq,
            ← mul_assoc, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
          rw [← sq, inv_pow, hrl2, inv_mul_cancel₀ hlp.ne', Complex.ofReal_one]
        have hP0_q_eq : P0 *ᵥ q = q := by
          dsimp only [q]; rw [Matrix.mulVec_smul, mulVec_mulVec, hP0_id]
        -- Set `y := ‖star q ⬝ᵥ vC‖ / r1`. Check `y² ≤ ‖vC‖²` via `star (r1 • q - rl • q') ⬝ᵥ vC = (1/r1) star q ⬝ᵥ vC`!
        let uPerp : Fin 2 × Fin 3 → ℂ := ((r1⁻¹ : ℝ) : ℂ) • (q - (rl : ℂ) • u)
        have huP_norm : (star uPerp ⬝ᵥ uPerp).re = 1 := by
          have hqu : star q ⬝ᵥ u = (rl : ℂ) := by
            have hP0_u : star (P0 *ᵥ u) ⬝ᵥ u = (lam : ℂ) := by
              rw [star_mulVec, hP0_herm.eq, ← dotProduct_mulVec]
              exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact herm_im_zero hP0_herm u)
            simp only [q, star_smul, smul_dotProduct, smul_eq_mul, hP0_u, Complex.star_def,
              Complex.conj_ofReal, ← Complex.ofReal_mul]
            congr 1; rw [← hrl2, sq, inv_mul_cancel_left₀ hrl_p.ne']
          have huq : star u ⬝ᵥ q = (rl : ℂ) := by
            have h1 : star u ⬝ᵥ q = star (star q ⬝ᵥ u) := by
              simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star]
            rw [h1, hqu, Complex.star_def, Complex.conj_ofReal]
          have hsub_dot : star (q - (rl : ℂ) • u) ⬝ᵥ (q - (rl : ℂ) • u) = ((1 - lam : ℝ) : ℂ) := by
            simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
              dotProduct_smul, smul_eq_mul, hq_norm, hqu, huq, hu_normC, Complex.star_def,
              Complex.conj_ofReal]
            rw [← hrl2]; push_cast; ring
          simp only [uPerp, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc,
            hsub_dot, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
          rw [← sq, inv_pow, hr12, inv_mul_cancel₀ hl1p.ne', Complex.ofReal_one, Complex.one_re]
        let y : ℝ := ‖star uPerp ⬝ᵥ vC‖
        have hy_le : y ^ 2 ≤ (star vC ⬝ᵥ vC).re := by
          have htri : y ≤ ∑ p, ‖uPerp p‖ * ‖vC p‖ := by
            simpa [y, dotProduct, norm_mul, norm_star] using
              norm_sum_le Finset.univ (fun p => star (uPerp p) * vC p)
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖uPerp p‖) (fun p => ‖vC p‖)
          have huP_sum : ∑ p, ‖uPerp p‖ ^ 2 = 1 := by
            rw [← huP_norm]
            simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum]
          have hvC_sum : ∑ p, ‖vC p‖ ^ 2 = (star vC ⬝ᵥ vC).re := by
            simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum]
          rw [huP_sum, one_mul, hvC_sum] at hcs
          exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
        -- Now prove `(x * rl - y * r1)² ≤ (star v ⬝ᵥ P0 *ᵥ v).re` via `|⟨q, P0 v⟩|² ≤ ⟨v, P0 v⟩`!
        have hqv_le : ‖star q ⬝ᵥ (P0 *ᵥ v)‖ ^ 2 ≤ (star v ⬝ᵥ P0 *ᵥ v).re := by
          have htri : ‖star q ⬝ᵥ (P0 *ᵥ v)‖ ≤ ∑ p, ‖q p‖ * ‖(P0 *ᵥ v) p‖ := by
            simpa [dotProduct, norm_mul, norm_star] using
              norm_sum_le Finset.univ (fun p => star (q p) * (P0 *ᵥ v) p)
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖q p‖) (fun p => ‖(P0 *ᵥ v) p‖)
          have hq_sum : ∑ p, ‖q p‖ ^ 2 = 1 := by
            have := congrArg Complex.re hq_norm
            simpa [dotProduct, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
              Complex.re_sum] using this
          have hP0v_sum : ∑ p, ‖(P0 *ᵥ v) p‖ ^ 2 = (star v ⬝ᵥ P0 *ᵥ v).re := by
            have h1 : (star (P0 *ᵥ v) ⬝ᵥ (P0 *ᵥ v)).re = (star v ⬝ᵥ P0 *ᵥ v).re := by
              rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hP0_herm.eq, hP0_id]
            rw [← h1]
            simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum]
          rw [hq_sum, one_mul, hP0v_sum] at hcs
          exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
        -- Compute `star q ⬝ᵥ P0 *ᵥ v = (x * rl : ℂ) + (r1 : ℂ) * (star uPerp ⬝ᵥ vC)`!
        have hqv_eq : star q ⬝ᵥ (P0 *ᵥ v) = ((x * rl : ℝ) : ℂ) + (r1 : ℂ) * (star uPerp ⬝ᵥ vC) := by
          have hqv_simp : star q ⬝ᵥ (P0 *ᵥ v) = star q ⬝ᵥ v := by
            rw [dotProduct_mulVec, ← hP0_herm.eq, ← star_mulVec, hP0_q_eq]
          have hvK_u : vK = (x : ℂ) • u := by
            dsimp only [u]; rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hx_p.ne',
              Complex.ofReal_one, one_smul]
          have hqu : star q ⬝ᵥ u = (rl : ℂ) := by
            have hP0_u : star (P0 *ᵥ u) ⬝ᵥ u = (lam : ℂ) := by
              rw [star_mulVec, hP0_herm.eq, ← dotProduct_mulVec]
              exact Complex.ext rfl (by rw [Complex.ofReal_im]; exact herm_im_zero hP0_herm u)
            simp only [q, star_smul, smul_dotProduct, smul_eq_mul, hP0_u, Complex.star_def,
              Complex.conj_ofReal, ← Complex.ofReal_mul]
            congr 1; rw [← hrl2, sq, inv_mul_cancel_left₀ hrl_p.ne']
          have huvC : star u ⬝ᵥ vC = 0 := by
            simp only [u, star_smul, smul_dotProduct, horth, smul_zero]
          have hqvC : star q ⬝ᵥ vC = (r1 : ℂ) * (star uPerp ⬝ᵥ vC) := by
            have h1 : star uPerp ⬝ᵥ vC = ((r1⁻¹ : ℝ) : ℂ) * (star q ⬝ᵥ vC) := by
              dsimp only [uPerp]
              rw [star_smul ((r1⁻¹ : ℝ) : ℂ), star_sub, star_smul (rl : ℂ), smul_dotProduct,
                sub_dotProduct, smul_dotProduct, huvC, smul_zero, sub_zero, smul_eq_mul,
                Complex.star_def, Complex.conj_ofReal]
            rw [h1, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr1_p.ne',
              Complex.ofReal_one, one_mul]
          rw [hqv_simp, hv_eq, hvK_u, dotProduct_add, dotProduct_smul, smul_eq_mul, hqu, hqvC,
            Complex.ofReal_mul]
        have hrev_tri : |x * rl - y * r1| ≤ ‖star q ⬝ᵥ (P0 *ᵥ v)‖ := by
          rw [hqv_eq]
          have h1 : ‖((x * rl : ℝ) : ℂ)‖ = x * rl := by
            rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hx_p.le hrl_p.le)]
          have h2 : ‖(r1 : ℂ) * (star uPerp ⬝ᵥ vC)‖ = y * r1 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr1_p.le, mul_comm]
          have h3 := abs_norm_sub_norm_le (((x * rl : ℝ) : ℂ)) (-((r1 : ℂ) * (star uPerp ⬝ᵥ vC)))
          rw [norm_neg, sub_neg_eq_add, h1, h2] at h3
          exact h3
        refine ⟨y, hy_le, ?_⟩
        calc (x * rl - y * r1) ^ 2 = |x * rl - y * r1| ^ 2 := (sq_abs _).symm
          _ ≤ ‖star q ⬝ᵥ (P0 *ᵥ v)‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hrev_tri 2
          _ ≤ (star v ⬝ᵥ P0 *ᵥ v).re := hqv_le
    obtain ⟨y, hy_le, hP0_lb⟩ := hex_y
    have hq2 := direct_quadratic_2x2 hb0 hb1 hd0 hd1 hlam_ge_d hlam_le1 rfl x y
    have hrem_nn : 0 ≤ (aOpt b d - b * d) * ((star vC ⬝ᵥ vC).re - y ^ 2) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hy_le)
    have hP0_term : 2 * b * d * (x * Real.sqrt lam - y * Real.sqrt (1 - lam)) ^ 2 ≤
        2 * b * d * (star v ⬝ᵥ P0 *ᵥ v).re :=
      mul_le_mul_of_nonneg_left hP0_lb (by positivity)
    rw [hv_norm_split, hv_K_val, ← hx2]
    linarith only [hq2, hrem_nn, hP0_term]
  · exact (herm_im_zero hM_herm v).symm

/-! ## Section 3: Transposed PSD Bound (`(partialTranspose M).PosSemidef`, `PROOF_v146 §2` "Pur transposé") -/

/-- Scalar core of `PROOF_v146 §2` ("Pur transposé"): for `b ∈ [0, 1/2]`, `d ∈ [0, 1]`,
`z ∈ [0, 1]`, `x ∈ [-d, d]`, and `S ≤ min (1 + z x) ...`, we have `S - b z x ≤ aOpt b d`. -/
private lemma pt_scalar_bound {b d z x S : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (_hxlo : -d ≤ x) (hxhi : x ≤ d)
    (hky : ∀ l : ℝ, l ≤ z → S ≤ (1 + z) / 2 + l * (x - 1 / 2) + Real.sqrt (l ^ 2 + 1 - z ^ 2) / 2)
    (hx1_case : x = 1 → S ≤ (1 + z) / 2) :
    S - b * z * x ≤ aOpt b d := by
  have ha1 : 1 ≤ aOpt b d := half_le_aOpt hb0 hb1 hd0 hd1
  -- Case 1: `x ≤ 0`. Plug `l = z` into `hky`.
  by_cases hx0 : x ≤ 0
  · have hk := hky z le_rfl
    have hrt : Real.sqrt (z ^ 2 + 1 - z ^ 2) = 1 := by
      rw [show z ^ 2 + 1 - z ^ 2 = 1 by ring, Real.sqrt_one]
    rw [hrt] at hk
    have hzx : (1 - b) * z * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by nlinarith) hx0
    linarith
  push Not at hx0
  -- Case 2: `x = 1`.
  by_cases hx1 : x = 1
  · have hS := hx1_case hx1
    have h1 : S - b * z * x ≤ 1 - b := by
      rw [hx1, mul_one]; nlinarith
    linarith [ha1]
  have hx_lt1 : x < 1 := lt_of_le_of_ne (hxhi.trans hd1) hx1
  have hFb_opt : Fb b x ≤ Fb b (xOpt b d) := Fb_le_xOpt hb0 hb1 hx0.le hxhi
  have hFb_nn : 0 ≤ Fb b x := by
    have h1 : 0 ≤ (1 - 2 * b * x) ^ 2 + 4 * x * (1 - x) := by nlinarith
    have h2 : Fb b x = (1 - 2 * b * x) ^ 2 + 4 * x * (1 - x) := by unfold Fb; ring
    linarith
  -- It suffices to prove `S - b z x ≤ (1 + √(Fb b x)) / 2`.
  suffices hloc : S - b * z * x ≤ (1 + Real.sqrt (Fb b x)) / 2 by
    have hrt := Real.sqrt_le_sqrt hFb_opt
    unfold aOpt; linarith
  -- Case 3: `z < 1 - 2 x` (so `x < (1 - z)/2 = 1 - m'`). Plug `l = z`!
  by_cases hzx : z < 1 - 2 * x
  · have hk := hky z le_rfl
    have hrt : Real.sqrt (z ^ 2 + 1 - z ^ 2) = 1 := by
      rw [show z ^ 2 + 1 - z ^ 2 = 1 by ring, Real.sqrt_one]
    rw [hrt] at hk
    have h1 : S - b * z * x ≤ 1 + (1 - b) * x * (1 - 2 * x) := by
      have : (1 - b) * z * x ≤ (1 - b) * (1 - 2 * x) * x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzx.le (by linarith)) hx0.le
      linarith
    have h2 : 1 + (1 - b) * x * (1 - 2 * x) ≤ (1 + Real.sqrt (Fb b x)) / 2 := by
      have hsq : (1 + 2 * (1 - b) * x * (1 - 2 * x)) ^ 2 ≤ Fb b x := by
        have hgap : Fb b x - (1 + 2 * (1 - b) * x * (1 - 2 * x)) ^ 2 =
            16 * (1 - b) ^ 2 * x ^ 3 * (1 - x) := by unfold Fb; ring
        have hnn : 0 ≤ 16 * (1 - b) ^ 2 * x ^ 3 * (1 - x) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (pow_nonneg hx0.le 3))
            (sub_nonneg.mpr hx_lt1.le)
        linarith
      have hrt' : 1 + 2 * (1 - b) * x * (1 - 2 * x) ≤ Real.sqrt (Fb b x) :=
        Real.le_sqrt_of_sq_le hsq
      linarith
    linarith
  -- Case 4: `1 - 2 x ≤ z` and `0 < x < 1`. Plug `l = √(1 - z²) (1 - 2 x) / (2 √(x (1 - x)))`.
  push Not at hzx
  have hx1m : 0 < x * (1 - x) := mul_pos hx0 (sub_pos.mpr hx_lt1)
  let r : ℝ := Real.sqrt (x * (1 - x))
  let s : ℝ := Real.sqrt (1 - z ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hx1m
  have hr2 : r ^ 2 = x * (1 - x) := Real.sq_sqrt hx1m.le
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by nlinarith)
  let l : ℝ := s * (1 - 2 * x) / (2 * r)
  have hl_le_z : l ≤ z := by
    by_cases h12x : 1 - 2 * x ≤ 0
    · have : l ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs_nn h12x) (by positivity)
      linarith
    · push Not at h12x
      have hl_nn : 0 ≤ l := div_nonneg (mul_nonneg hs_nn h12x.le) (by positivity)
      have hsq : l ^ 2 ≤ z ^ 2 := by
        dsimp only [l]
        rw [div_pow, mul_pow, mul_pow, hs2, hr2, div_le_iff₀ (by positivity)]
        have hdiff : z ^ 2 * (2 ^ 2 * (x * (1 - x))) - (1 - z ^ 2) * (1 - 2 * x) ^ 2 =
            z ^ 2 - (1 - 2 * x) ^ 2 := by ring
        have hz_sq : (1 - 2 * x) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ h12x.le hzx 2
        linarith
      exact le_of_sq_le_sq hsq hz0
  have hk := hky l hl_le_z
  have hrad : Real.sqrt (l ^ 2 + 1 - z ^ 2) = s / (2 * r) := by
    have hsq : l ^ 2 + 1 - z ^ 2 = (s / (2 * r)) ^ 2 := by
      dsimp only [l]
      rw [div_pow, div_pow, mul_pow, mul_pow, hs2, hr2]
      field_simp [hx1m.ne']; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [hrad] at hk
  have hsimp : l * (x - 1 / 2) + s / (2 * r) / 2 = s * r := by
    dsimp only [l]
    have h1 : s * (1 - 2 * x) / (2 * r) * (x - 1 / 2) + s / (2 * r) / 2 =
        s * (4 * (x * (1 - x))) / (4 * r) := by field_simp [hr_pos.ne']; ring
    rw [h1, ← hr2]
    field_simp [hr_pos.ne']
  rw [add_assoc, hsimp] at hk
  -- Cauchy-Schwarz: `(1/2 - b x) * z + r * s ≤ √((1/2 - b x)² + r²) = √(Fb b x) / 2`!
  have hcs : ((1 / 2 - b * x) * z + r * s) ^ 2 ≤ ((1 / 2 - b * x) ^ 2 + r ^ 2) * (z ^ 2 + s ^ 2) := by
    nlinarith [sq_nonneg ((1 / 2 - b * x) * s - r * z)]
  have hzs : z ^ 2 + s ^ 2 = 1 := by rw [hs2]; ring
  have hFb_eq : 4 * ((1 / 2 - b * x) ^ 2 + r ^ 2) = Fb b x := by
    rw [hr2]; unfold Fb; ring
  rw [hzs, mul_one] at hcs
  have hcs2 : (2 * ((1 / 2 - b * x) * z + r * s)) ^ 2 ≤ Fb b x := by
    nlinarith only [hcs, hFb_eq]
  have hrt' : 2 * ((1 / 2 - b * x) * z + r * s) ≤ Real.sqrt (Fb b x) :=
    Real.le_sqrt_of_sq_le hcs2
  linarith

/-- Explicit 2-qubit×qutrit Schmidt decomposition for any unit vector `ψ : Fin 2 × Fin 3 → ℂ`:
there exist unitaries `U ∈ U(2)`, `V ∈ U(3)` and `z ∈ [0, 1]` such that
`((U ⊗ V)ᴴ *ᵥ ψ)` equals `√((1+z)/2) |0,0⟩ + √((1-z)/2) |1,1⟩`. -/
private lemma schmidt_2x3 (ψ : Fin 2 × Fin 3 → ℂ) (hψ : (star ψ ⬝ᵥ ψ).re = 1) :
    ∃ (U : Sq 2) (V : Sq 3) (z : ℝ),
      U ∈ unitaryGroup (Fin 2) ℂ ∧ V ∈ unitaryGroup (Fin 3) ℂ ∧
      0 ≤ z ∧ z ≤ 1 ∧
      ∀ i j, ((Uᴴ ⊗ₖ Vᴴ) *ᵥ ψ) (i, j) =
        if i = 0 ∧ j = 0 then ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ)
        else if i = 1 ∧ j = 1 then ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ)
        else 0 := by
  -- View `ψ` as a `2 × 3` matrix `A i j = ψ (i, j)`. Diagonalize the `2 × 2` PSD matrix `A * Aᴴ`.
  let A : Matrix (Fin 2) (Fin 3) ℂ := fun i j => ψ (i, j)
  have hAA_psd : (A * Aᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose A
  have hAA_tr : (A * Aᴴ).trace.re = 1 := by
    have : (A * Aᴴ).trace.re = (star ψ ⬝ᵥ ψ).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, dotProduct,
        Fintype.sum_prod_type, Pi.star_apply, Complex.re_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      dsimp only [A]; rw [mul_comm]
    rw [this, hψ]
  obtain ⟨U0, lam, hU0, hdiag⟩ := exists_cdiag_of_isHermitian hAA_psd.isHermitian
  have hU0u : U0 ∈ unitaryGroup (Fin 2) ℂ := mem_unitaryGroup_iff'.mpr hU0
  let D0 : Sq 2 := diagonal (fun i => (lam i : ℂ))
  have hD0_eq : U0ᴴ * (A * Aᴴ) * U0 = D0 := by
    change A * Aᴴ = U0 * D0 * star U0 at hdiag
    rw [hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU0, Matrix.one_mul, Matrix.mul_assoc,
      mem_unitaryGroup_iff'.mp hU0u, Matrix.mul_one]
  have hlam_nn (i : Fin 2) : 0 ≤ lam i := by
    have hD_psd := hAA_psd.conjTranspose_mul_mul_same U0
    rw [hD0_eq] at hD_psd
    simpa [D0] using (Complex.nonneg_iff.mp (hD_psd.diag_nonneg (i := i))).1
  have hlam_sum : lam 0 + lam 1 = 1 := by
    have h1 : D0.trace.re = 1 := by rw [← hD0_eq, trace_unitary_conj hU0u]; exact hAA_tr
    simpa [D0, Matrix.trace, Fin.sum_univ_two] using h1
  -- Swap columns of `U0` if `lam 0 < lam 1` so that `μ0 ≥ μ1 ≥ 0`, `μ0 + μ1 = 1`.
  let swap2 : Sq 2 := fun i j => if i ≠ j then 1 else 0
  have hswap2_u : swap2 ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff']
    change swap2ᴴ * swap2 = 1
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [swap2]
  let U : Sq 2 := if lam 0 < lam 1 then U0 * swap2 else U0
  have hUu : U ∈ unitaryGroup (Fin 2) ℂ := by
    dsimp only [U]; split_ifs
    · exact Submonoid.mul_mem _ hU0u hswap2_u
    · exact hU0u
  let μ0 : ℝ := max (lam 0) (lam 1)
  let μ1 : ℝ := min (lam 0) (lam 1)
  have hμ_ge : μ1 ≤ μ0 := min_le_max
  have hμ1_nn : 0 ≤ μ1 := le_min (hlam_nn 0) (hlam_nn 1)
  have hμ0_nn : 0 ≤ μ0 := hμ1_nn.trans hμ_ge
  have hμ_sum : μ0 + μ1 = 1 := by dsimp only [μ0, μ1]; linarith [min_add_max (lam 0) (lam 1)]
  let B : Matrix (Fin 2) (Fin 3) ℂ := Uᴴ * A
  have hBB : B * Bᴴ = diagonal ![(μ0 : ℂ), (μ1 : ℂ)] := by
    have h1 : B * Bᴴ = Uᴴ * (A * Aᴴ) * U := by
      dsimp only [B]; rw [conjTranspose_mul, conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [h1]
    dsimp only [U]; split_ifs with hlt
    · have h2 : (U0 * swap2)ᴴ * (A * Aᴴ) * (U0 * swap2) = swap2ᴴ * D0 * swap2 := by
        rw [conjTranspose_mul, ← hD0_eq]; simp only [Matrix.mul_assoc]
      rw [h2]; ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [conjTranspose_apply]
      fin_cases i <;> fin_cases j <;>
        simp [swap2, D0, μ0, μ1, max_eq_right hlt.le, min_eq_left hlt.le]
    · push Not at hlt
      rw [hD0_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [D0, μ0, μ1, max_eq_left hlt, min_eq_right hlt]
  -- Rows `r0, r1 : Fin 3 → ℂ` of `B` satisfy `r0 · r0* = μ0`, `r1 · r1* = μ1`, `r0 · r1* = 0`!
  -- Using `star` rows `w0 := star (B 0)`, `w1 := star (B 1)`: `star w0 ⬝ᵥ w0 = μ0`, `star w1 ⬝ᵥ w1 = μ1`, `star w0 ⬝ᵥ w1 = 0`.
  let w0 : Fin 3 → ℂ := fun j => star (B 0 j)
  let w1 : Fin 3 → ℂ := fun j => star (B 1 j)
  have hw0_dot : (star w0 ⬝ᵥ w0).re = μ0 := by
    have h := congrArg Complex.re (congrFun (congrFun hBB 0) 0)
    simpa [w0, dotProduct, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
      Complex.mul_conj', Complex.conj_mul', Complex.re_sum] using h
  have hw1_dot : (star w1 ⬝ᵥ w1).re = μ1 := by
    have h := congrArg Complex.re (congrFun (congrFun hBB 1) 1)
    simpa [w1, dotProduct, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
      Complex.conj_mul', Complex.mul_conj', Complex.re_sum] using h
  have hw01_dot : star w0 ⬝ᵥ w1 = 0 := by
    have h := congrFun (congrFun hBB 0) 1
    simpa [w0, w1, dotProduct, Matrix.mul_apply, conjTranspose_apply] using h
  -- Note `μ0 ≥ 1/2 > 0`, so `v0 = w0 / √μ0` is a unit vector!
  have hμ0_pos : 0 < μ0 := by linarith
  let v0 : Fin 3 → ℂ := (((Real.sqrt μ0)⁻¹ : ℝ) : ℂ) • w0
  have hv0_norm : (star v0 ⬝ᵥ v0).re = 1 := by
    have h1 := (normalize_vec ((norm_sq_pos_iff w0).mp (by rw [hw0_dot]; exact hμ0_pos))).2
    simpa only [v0, hw0_dot] using h1
  obtain ⟨V1, hV1u, hV1c⟩ := exists_unitary_col (0 : Fin 3) v0 hv0_norm
  -- Rotate the last 2 coordinates of `V1ᴴ *ᵥ w1` to align with `e1`.
  have hV1_w1_0 : (V1ᴴ *ᵥ w1) 0 = 0 := by
    have h1 : (V1ᴴ *ᵥ w1) 0 = star v0 ⬝ᵥ w1 := by
      have : star (Pi.single (0 : Fin 3) (1 : ℂ)) ⬝ᵥ (V1ᴴ *ᵥ w1) = (V1ᴴ *ᵥ w1) 0 := by
        simp [dotProduct, Pi.single_apply]
      rw [← this, dotProduct_mulVec, ← star_mulVec, hV1c]
    rw [h1]; dsimp only [v0]; rw [star_smul, smul_dotProduct, hw01_dot, smul_zero]
  let y1 : Fin 3 → ℂ := V1ᴴ *ᵥ w1
  have hy1_norm : (star y1 ⬝ᵥ y1).re = μ1 := by
    have h1 := qform_conj (1 : Sq 3) V1 y1
    have hV1s : V1ᴴ * V1 = 1 := mem_unitaryGroup_iff'.mp hV1u
    have hV1m : V1 * V1ᴴ = 1 := mem_unitaryGroup_iff.mp hV1u
    rw [Matrix.mul_one, hV1s] at h1
    have h2 : V1 *ᵥ y1 = w1 := by dsimp only [y1]; rw [mulVec_mulVec, hV1m, one_mulVec]
    rw [h2] at h1
    have hw1' : qform 1 w1 = μ1 := by simpa [qform] using hw1_dot
    simpa [qform] using h1.trans hw1'
  -- Build unitary `V ∈ U(3)` with `V *ᵥ e0 = v0` and `Vᴴ *ᵥ w1 = √μ1 • e1`!
  have hV_ex : ∃ V : Sq 3, V ∈ unitaryGroup (Fin 3) ℂ ∧
      V *ᵥ Pi.single 0 (1 : ℂ) = v0 ∧
      Vᴴ *ᵥ w1 = ((Real.sqrt μ1 : ℝ) : ℂ) • Pi.single 1 (1 : ℂ) := by
    by_cases hμ1_0 : μ1 = 0
    · have hw1_0 : w1 = 0 := by
        by_contra hne
        have := (norm_sq_pos_iff w1).mpr hne
        linarith [hw1_dot]
      refine ⟨V1, hV1u, hV1c, ?_⟩
      rw [hw1_0, hμ1_0, Real.sqrt_zero, Complex.ofReal_zero, zero_smul, mulVec_zero]
    · have hμ1_pos : 0 < μ1 := lt_of_le_of_ne hμ1_nn (Ne.symm hμ1_0)
      let tail : Fin 2 → ℂ := ![y1 1, y1 2]
      have htail_norm : (star tail ⬝ᵥ tail).re = μ1 := by
        have h1 : (star y1 ⬝ᵥ y1).re = ‖y1 1‖ ^ 2 + ‖y1 2‖ ^ 2 := by
          rw [norm_sq_eq_dot, Fin.sum_univ_three, show y1 0 = 0 from hV1_w1_0, norm_zero,
            zero_pow (by decide), zero_add]
        have h2 : (star tail ⬝ᵥ tail).re = ‖y1 1‖ ^ 2 + ‖y1 2‖ ^ 2 := by
          rw [norm_sq_eq_dot, Fin.sum_univ_two]; simp [tail]
        linarith
      let utail : Fin 2 → ℂ := (((Real.sqrt μ1)⁻¹ : ℝ) : ℂ) • tail
      have hutail_norm : (star utail ⬝ᵥ utail).re = 1 := by
        have h1 := (normalize_vec ((norm_sq_pos_iff tail).mp (by rw [htail_norm]; exact hμ1_pos))).2
        simpa only [utail, htail_norm] using h1
      obtain ⟨Q2, hQ2u, hQ2c⟩ := exists_unitary_col (0 : Fin 2) utail hutail_norm
      let B2 : Sq 3 := fun i j =>
        match i, j with
        | 0, 0 => 1
        | 0, 1 | 0, 2 | 1, 0 | 2, 0 => 0
        | 1, 1 => Q2 0 0 | 1, 2 => Q2 0 1
        | 2, 1 => Q2 1 0 | 2, 2 => Q2 1 1
      have hB2u : B2 ∈ unitaryGroup (Fin 3) ℂ := by
        rw [mem_unitaryGroup_iff']
        change B2ᴴ * B2 = 1
        have hQ2s : Q2ᴴ * Q2 = 1 := mem_unitaryGroup_iff'.mp hQ2u
        have hq00 : star (Q2 0 0) * Q2 0 0 + star (Q2 1 0) * Q2 1 0 = 1 := by
          have := congrFun (congrFun hQ2s 0) 0
          simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two] using this
        have hq01 : star (Q2 0 0) * Q2 0 1 + star (Q2 1 0) * Q2 1 1 = 0 := by
          have := congrFun (congrFun hQ2s 0) 1
          simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two] using this
        have hq10 : star (Q2 0 1) * Q2 0 0 + star (Q2 1 1) * Q2 1 0 = 0 := by
          have := congrFun (congrFun hQ2s 1) 0
          simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two] using this
        have hq11 : star (Q2 0 1) * Q2 0 1 + star (Q2 1 1) * Q2 1 1 = 1 := by
          have := congrFun (congrFun hQ2s 1) 1
          simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two] using this
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        simp only [conjTranspose_apply]
        simp only [Complex.star_def] at hq00 hq01 hq10 hq11
        fin_cases i <;> fin_cases j <;>
          simp [B2, hq00, hq01, hq10, hq11]
      let V : Sq 3 := V1 * B2
      have hVu : V ∈ unitaryGroup (Fin 3) ℂ := Submonoid.mul_mem _ hV1u hB2u
      refine ⟨V, hVu, ?_, ?_⟩
      · have hB2_e0 : B2 *ᵥ Pi.single 0 (1 : ℂ) = Pi.single 0 (1 : ℂ) := by
          funext i; fin_cases i <;> simp [B2, mulVec, dotProduct, Fin.sum_univ_three]
        rw [show V *ᵥ _ = V1 *ᵥ (B2 *ᵥ _) from (mulVec_mulVec _ _ _).symm, hB2_e0, hV1c]
      · have hB2_e1 : B2 *ᵥ (((Real.sqrt μ1 : ℝ) : ℂ) • Pi.single 1 (1 : ℂ)) = y1 := by
          have hq0 := congrFun hQ2c 0
          have hq1 := congrFun hQ2c 1
          simp only [mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply, utail, tail,
            Pi.smul_apply, smul_eq_mul] at hq0 hq1
          simp only [↓reduceIte, mul_one, show (1 : Fin 2) ≠ 0 by decide, mul_zero, add_zero,
            Matrix.cons_val_zero, Matrix.cons_val_one] at hq0 hq1
          funext i; fin_cases i
          · simp [mulVec, dotProduct, Fin.sum_univ_three, B2, show y1 0 = 0 from hV1_w1_0]
          · simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, Pi.single_apply,
              smul_eq_mul, B2, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide,
              show (2 : Fin 3) ≠ 1 by decide, mul_zero, zero_add, add_zero, mul_one, hq0]
            calc (((Real.sqrt μ1)⁻¹ : ℝ) : ℂ) * y1 1 * (Real.sqrt μ1 : ℂ)
                = ((((Real.sqrt μ1)⁻¹ * Real.sqrt μ1 : ℝ) : ℂ)) * y1 1 := by push_cast; ring
              _ = y1 1 := by rw [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hμ1_pos), Complex.ofReal_one, one_mul]
          · simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, Pi.single_apply,
              smul_eq_mul, B2, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide,
              show (2 : Fin 3) ≠ 1 by decide, mul_zero, zero_add, add_zero, mul_one, hq1]
            calc (((Real.sqrt μ1)⁻¹ : ℝ) : ℂ) * y1 2 * (Real.sqrt μ1 : ℂ)
                = ((((Real.sqrt μ1)⁻¹ * Real.sqrt μ1 : ℝ) : ℂ)) * y1 2 := by push_cast; ring
              _ = y1 2 := by rw [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hμ1_pos), Complex.ofReal_one, one_mul]
        have hV_eq : Vᴴ *ᵥ w1 = B2ᴴ *ᵥ y1 := by
          dsimp only [V, y1]; rw [conjTranspose_mul, ← mulVec_mulVec]
        have hB2s : B2ᴴ * B2 = 1 := mem_unitaryGroup_iff'.mp hB2u
        rw [hV_eq, ← hB2_e1, mulVec_mulVec, hB2s, one_mulVec]
  obtain ⟨V, hVu, hVc0, hVw1⟩ := hV_ex
  -- Take `V_conj := V.map star` (Wait: `Vᴴ *ᵥ w_i` conjugates entries, so use `V_T := Vᴴᵀ` = `V.map star`!).
  let Vc : Sq 3 := V.map (starRingEnd ℂ)
  have hVcu : Vc ∈ unitaryGroup (Fin 3) ℂ := by
    rw [mem_unitaryGroup_iff']
    have hVs : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hVu
    ext i j
    have hij := congrArg (starRingEnd ℂ) (congrFun (congrFun hVs i) j)
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, map_sum, map_mul,
      Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, apply_ite, map_one,
      map_zero] at hij ⊢
    simpa [Vc, Matrix.map_apply, Complex.star_def] using hij
  let z : ℝ := μ0 - μ1
  have hz0 : 0 ≤ z := by dsimp only [z]; linarith
  have hz1 : z ≤ 1 := by dsimp only [z]; linarith
  have hμ0_z : (1 + z) / 2 = μ0 := by dsimp only [z]; linarith
  have hμ1_z : (1 - z) / 2 = μ1 := by dsimp only [z]; linarith
  refine ⟨U, Vc, z, hUu, hVcu, hz0, hz1, fun i j => ?_⟩
  -- Compute `((Uᴴ ⊗ Vcᴴ) *ᵥ ψ) (i, j) = (B * Vcᴴᵀ) i j = star ((Vᴴ *ᵥ w_i) j)`!
  have hentry : ((Uᴴ ⊗ₖ Vcᴴ) *ᵥ ψ) (i, j) = star ((Vᴴ *ᵥ (fun k => star (B i k))) j) := by
    have h1 : ((Uᴴ ⊗ₖ Vcᴴ) *ᵥ ψ) (i, j) = ∑ k : Fin 3, Vcᴴ j k * B i k := by
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (∑ r : Fin 2, Uᴴ i r * Vcᴴ j k * ψ (r, k)) = Vcᴴ j k * (Uᴴ * A) i k
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by dsimp only [A]; ring
    rw [h1]
    simp only [mulVec, dotProduct, conjTranspose_apply, Vc, Matrix.map_apply, star_sum, star_mul,
      star_star]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  rw [hentry, hμ0_z, hμ1_z]
  have hVw0 : Vᴴ *ᵥ w0 = ((Real.sqrt μ0 : ℝ) : ℂ) • Pi.single 0 (1 : ℂ) := by
    have hw0_eq : w0 = ((Real.sqrt μ0 : ℝ) : ℂ) • v0 := by
      dsimp only [v0]; rw [smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hμ0_pos), Complex.ofReal_one, one_smul]
    have hVs : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hVu
    rw [hw0_eq, Matrix.mulVec_smul, ← hVc0, mulVec_mulVec, hVs, one_mulVec]
  fin_cases i
  · change star ((Vᴴ *ᵥ w0) j) = _
    rw [hVw0]
    fin_cases j <;> simp
  · change star ((Vᴴ *ᵥ w1) j) = _
    rw [hVw1]
    fin_cases j <;> simp

private lemma pt_trace_swap {n m : ℕ} (φ : Fin n × Fin m → ℂ) (M : State n m) :
    star φ ⬝ᵥ partialTranspose M *ᵥ φ = (partialTranspose (vecMulVec φ (star φ)) * M).trace := by
  have h1 : star φ ⬝ᵥ partialTranspose M *ᵥ φ = (vecMulVec φ (star φ) * partialTranspose M).trace := by
    rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rw [h1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, partialTranspose]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ j : Fin m, ∑ k : Fin n, ∑ l : Fin m, vecMulVec φ (star φ) (i, j) (k, l) * M (k, j) (i, l)
      = ∑ l : Fin m, ∑ k : Fin n, ∑ j : Fin m, vecMulVec φ (star φ) (i, j) (k, l) * M (k, j) (i, l) := by
          conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
    _ = ∑ l : Fin m, ∑ k : Fin n, ∑ j : Fin m, vecMulVec φ (star φ) (i, j) (k, l) * M (k, j) (i, l) := rfl

private lemma pt_local_unitary {n m : ℕ} (U : Sq n) (V : Sq m) (φ0 : Fin n × Fin m → ℂ) :
    let Vc : Sq m := V.map (starRingEnd ℂ)
    partialTranspose (vecMulVec ((U ⊗ₖ V) *ᵥ φ0) (star ((U ⊗ₖ V) *ᵥ φ0))) =
      (U ⊗ₖ Vc) * partialTranspose (vecMulVec φ0 (star φ0)) * (U ⊗ₖ Vc)ᴴ := by
  intro Vc
  ext ⟨i, j⟩ ⟨k, l⟩
  have hlhs : partialTranspose (vecMulVec ((U ⊗ₖ V) *ᵥ φ0) (star ((U ⊗ₖ V) *ᵥ φ0))) (i, j) (k, l) =
      ∑ a : Fin n, ∑ b : Fin m, ∑ c : Fin n, ∑ d : Fin m,
        U i a * star (V j d) * (φ0 (a, b) * star (φ0 (c, d))) * (star (U k c) * V l b) := by
    simp only [partialTranspose, vecMulVec_apply, mulVec, dotProduct, Fintype.sum_prod_type,
      kronecker_apply, Pi.star_apply, star_sum, star_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hrhs : ((U ⊗ₖ Vc) * partialTranspose (vecMulVec φ0 (star φ0)) * (U ⊗ₖ Vc)ᴴ) (i, j) (k, l) =
      ∑ c : Fin n, ∑ b : Fin m, ∑ a : Fin n, ∑ d : Fin m,
        U i a * star (V j d) * (φ0 (a, b) * star (φ0 (c, d))) * (star (U k c) * V l b) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, partialTranspose,
      vecMulVec_apply, Pi.star_apply, conjTranspose_apply, Vc, Matrix.map_apply]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hVlb : star (starRingEnd ℂ (V l b)) = V l b := by
      rw [Complex.star_def]; exact Complex.conj_conj (V l b)
    have hVjd : starRingEnd ℂ (V j d) = star (V j d) := rfl
    rw [star_mul, hVlb, hVjd]; ring
  rw [hlhs, hrhs]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma TrB_local_unitary {n m : ℕ} (U : Sq n) {Vc : Sq m}
    (hVcu : Vc ∈ unitaryGroup (Fin m) ℂ) (K : State n m) :
    TrB ((U ⊗ₖ Vc)ᴴ * K * (U ⊗ₖ Vc)) = Uᴴ * TrB K * U := by
  have hVc_id' : Vc * Vcᴴ = 1 := mem_unitaryGroup_iff.mp hVcu
  ext a c
  simp only [TrB, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, conjTranspose_apply,
    star_mul, Finset.sum_mul, Finset.mul_sum]
  have hstep1 : (∑ k : Fin m, ∑ r : Fin n, ∑ s : Fin m, ∑ p : Fin n, ∑ q : Fin m,
      star (Vc q k) * star (U p a) * K (p, q) (r, s) * (U r c * Vc s k)) =
      ∑ r : Fin n, ∑ p : Fin n, ∑ q : Fin m, ∑ s : Fin m,
        star (U p a) * K (p, q) (r, s) * U r c * (∑ k : Fin m, Vc s k * star (Vc q k)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hstep1]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hinner (s : Fin m) : (∑ k : Fin m, Vc s k * (starRingEnd ℂ) (Vc q k)) = if s = q then 1 else 0 := by
    have := congrFun (congrFun hVc_id' s) q
    simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using this
  simp [hinner]

/-- Explicit 6×6 PSD witness bound for `(Y0 * K').trace.re` (`PROOF_v146 §2`, zero Ky Fan!). -/
private lemma pt_kyfan_bound {z x l : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hlz : l ≤ z)
    {Y0 K' : State 2 3}
    (hY0_h : Y0.IsHermitian)
    (hY0_entries : ∀ a c j l', Y0 (a, j) (c, l') =
      if a = 0 ∧ c = 0 ∧ j = 0 ∧ l' = 0 then (((1 + z) / 2 : ℝ) : ℂ)
      else if a = 1 ∧ c = 1 ∧ j = 1 ∧ l' = 1 then (((1 - z) / 2 : ℝ) : ℂ)
      else if (a = 0 ∧ c = 1 ∧ j = 1 ∧ l' = 0) ∨ (a = 1 ∧ c = 0 ∧ j = 0 ∧ l' = 1) then
        ((Real.sqrt (1 - z ^ 2) / 2 : ℝ) : ℂ)
      else 0)
    (hK'_psd : K'.PosSemidef) (h1mK'_psd : (1 - K').PosSemidef)
    (hK'tr : K'.trace = 2) (hx : x = (TrB K' 0 0).re - 1) :
    (Y0 * K').trace.re ≤ (1 + z) / 2 + l * (x - 1 / 2) + Real.sqrt (l ^ 2 + 1 - z ^ 2) / 2 := by
  let P' : State 2 3 := (diagonal ![1, 0] : Sq 2) ⊗ₖ (1 : Sq 3)
  let t : ℝ := (-l + Real.sqrt (l ^ 2 + 1 - z ^ 2)) / 2
  let m' : ℝ := (1 + z) / 2
  let rad : ℝ := Real.sqrt (l ^ 2 + 1 - z ^ 2)
  have hrad_nn : 0 ≤ rad := Real.sqrt_nonneg _
  have hrad2 : rad ^ 2 = l ^ 2 + 1 - z ^ 2 := Real.sq_sqrt (by nlinarith)
  have h1mz2 : 0 ≤ 1 - z ^ 2 := by nlinarith
  have ht_ge0 : 0 ≤ t := by
    have : l ≤ rad := by
      rcases le_total l 0 with h | h
      · exact h.trans hrad_nn
      · exact Real.le_sqrt_of_sq_le (by linarith)
    dsimp only [t]; linarith
  have ht_ge_neg_l : -l ≤ t := by
    have : -l ≤ rad := by
      rcases le_total (-l) 0 with h | h
      · exact h.trans hrad_nn
      · exact Real.le_sqrt_of_sq_le (by nlinarith)
    dsimp only [t]; linarith
  have ht_ge_1mm' : 1 - m' ≤ t := by
    have : 1 - z + l ≤ rad := by
      rcases le_total (1 - z + l) 0 with h | h
      · exact h.trans hrad_nn
      · exact Real.le_sqrt_of_sq_le (by nlinarith)
    dsimp only [t, m']; linarith
  have hm'_ge_t : t ≤ m' - l := by
    have : rad ≤ 1 + z - l := by
      have hnn : 0 ≤ 1 + z - l := by linarith
      exact Real.sqrt_le_iff.mpr ⟨hnn, by nlinarith⟩
    dsimp only [t, m']; linarith
  let e00 : Fin 2 × Fin 3 → ℂ := Pi.single (0, 0) (1 : ℂ)
  let G : State 2 3 := (t : ℂ) • (1 : State 2 3) +
    (((m' - l - t : ℝ) : ℂ)) • vecMulVec e00 (star e00) - (Y0 - (l : ℂ) • P')
  have hG_psd : G.PosSemidef := by
    have hP'_h : P'.IsHermitian := by
      have hD : (diagonal ![1, 0] : Sq 2).IsHermitian := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hD.eq]
    have hG_h : G.IsHermitian := by
      have hs {A : State 2 3} (hA : A.IsHermitian) (r : ℝ) : ((r : ℂ) • A).IsHermitian := by
        rw [IsHermitian, conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]
      exact ((hs isHermitian_one t).add
        (hs (posSemidef_vecMulVec_self_star e00).isHermitian _)).sub (hY0_h.sub (hs hP'_h l))
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨hG_h, fun w => ?_⟩
    rw [Complex.nonneg_iff]
    refine ⟨?_, (herm_im_zero hG_h w).symm⟩
    have hG_val : (star w ⬝ᵥ G *ᵥ w).re =
        (t + l) * ‖w (0, 2)‖ ^ 2 +
        (t - (1 - m')) * ‖w (1, 1)‖ ^ 2 +
        t * ‖w (1, 2)‖ ^ 2 +
        ((t + l) * ‖w (0, 1)‖ ^ 2 + t * ‖w (1, 0)‖ ^ 2 -
          Real.sqrt (1 - z ^ 2) * (star (w (0, 1)) * w (1, 0)).re) := by
      have hconj : (star (w (1, 0)) * w (0, 1)).re = (star (w (0, 1)) * w (1, 0)).re := by
        have := congrArg Complex.re (show star (star (w (0, 1)) * w (1, 0)) =
          star (w (1, 0)) * w (0, 1) by simp [star_mul, mul_comm])
        simpa [Complex.star_def] using this.symm
      have hnorm (c : ℂ) : (star c * c).re = ‖c‖ ^ 2 := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
        G, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        vecMulVec_apply, e00, Pi.single_apply, P', kronecker_apply, diagonal_apply,
        hY0_entries, smul_eq_mul, Pi.star_apply]
      simp only [Prod.mk.injEq, and_true, and_false, ↓reduceIte,
        show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
        show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_one, star_zero, mul_zero, zero_mul,
        add_zero, zero_add, sub_zero, mul_one, or_self, false_or, or_false]
      have hscale_re (r : ℝ) (c : ℂ) : (star c * ((r : ℂ) * c)).re = r * ‖c‖ ^ 2 := by
        rw [show star c * ((r : ℂ) * c) = (r : ℂ) * (star c * c) by ring,
          Complex.re_ofReal_mul, hnorm]
      have hscale_re' (r : ℝ) (c1 c2 : ℂ) : (star c1 * ((r : ℂ) * c2)).re = r * (star c1 * c2).re := by
        rw [show star c1 * ((r : ℂ) * c2) = (r : ℂ) * (star c1 * c2) by ring, Complex.re_ofReal_mul]
      simp only [zero_sub, mul_neg, neg_mul, mul_add, mul_sub, add_mul, sub_mul,
        Complex.add_re, Complex.sub_re, Complex.neg_re, hscale_re, hscale_re', hconj]
      dsimp only [m']; ring
    rw [hG_val]
    have hblk : 0 ≤ (t + l) * ‖w (0, 1)‖ ^ 2 + t * ‖w (1, 0)‖ ^ 2 -
        Real.sqrt (1 - z ^ 2) * (star (w (0, 1)) * w (1, 0)).re := by
      have hprod : (t + l) * t = (1 - z ^ 2) / 4 := by
        calc (t + l) * t = (rad ^ 2 - l ^ 2) / 4 := by dsimp only [t, rad]; ring
          _ = (1 - z ^ 2) / 4 := by rw [hrad2]; ring
      have hre_le : (star (w (0, 1)) * w (1, 0)).re ≤ ‖w (0, 1)‖ * ‖w (1, 0)‖ := by
        calc (star (w (0, 1)) * w (1, 0)).re
            ≤ ‖star (w (0, 1)) * w (1, 0)‖ := Complex.re_le_norm _
          _ = ‖w (0, 1)‖ * ‖w (1, 0)‖ := by rw [norm_mul, norm_star]
      have hamgm : Real.sqrt (1 - z ^ 2) * (‖w (0, 1)‖ * ‖w (1, 0)‖) ≤
          (t + l) * ‖w (0, 1)‖ ^ 2 + t * ‖w (1, 0)‖ ^ 2 := by
        have h1 : 0 ≤ (Real.sqrt (t + l) * ‖w (0, 1)‖ - Real.sqrt t * ‖w (1, 0)‖) ^ 2 := sq_nonneg _
        have h2 : Real.sqrt (t + l) * Real.sqrt t = Real.sqrt (1 - z ^ 2) / 2 := by
          rw [← Real.sqrt_mul (by linarith), hprod, Real.sqrt_div h1mz2,
            show Real.sqrt 4 = 2 by norm_num]
        have h1' : (Real.sqrt (t + l) * ‖w (0, 1)‖ - Real.sqrt t * ‖w (1, 0)‖) ^ 2 =
            (t + l) * ‖w (0, 1)‖ ^ 2 + t * ‖w (1, 0)‖ ^ 2 -
            Real.sqrt (1 - z ^ 2) * (‖w (0, 1)‖ * ‖w (1, 0)‖) := by
          rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt ht_ge0]
          have h2' : 2 * (Real.sqrt (t + l) * ‖w (0, 1)‖) * (Real.sqrt t * ‖w (1, 0)‖) =
              2 * (Real.sqrt (t + l) * Real.sqrt t) * (‖w (0, 1)‖ * ‖w (1, 0)‖) := by ring
          rw [h2', h2]; ring
        linarith [h1, h1']
      have hmul := mul_le_mul_of_nonneg_left hre_le (Real.sqrt_nonneg (1 - z ^ 2))
      linarith
    have h1 : 0 ≤ (t + l) * ‖w (0, 2)‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ (t - (1 - m')) * ‖w (1, 1)‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h3 : 0 ≤ t * ‖w (1, 2)‖ ^ 2 := mul_nonneg ht_ge0 (sq_nonneg _)
    linarith
  have hGK'_nn : 0 ≤ (G * K').trace.re := by
    obtain ⟨r, w, hw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hK'_psd
    rw [hw, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine sum_nonneg fun i _ => ?_
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    exact (Complex.nonneg_iff.mp (hG_psd.dotProduct_mulVec_nonneg (w i))).1
  have hK'00_le1 : (K' (0, 0) (0, 0)).re ≤ 1 := by
    have h1 : 0 ≤ (star e00 ⬝ᵥ (1 - K') *ᵥ e00).re :=
      (Complex.nonneg_iff.mp (h1mK'_psd.dotProduct_mulVec_nonneg e00)).1
    have hval : (star e00 ⬝ᵥ (1 - K') *ᵥ e00).re = 1 - (K' (0, 0) (0, 0)).re := by
      simp [e00, mulVec, dotProduct, Pi.single_apply]
    linarith
  have htr_e00 : (vecMulVec e00 (star e00) * K').trace.re = (K' (0, 0) (0, 0)).re := by
    rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    simp [e00, mulVec, dotProduct, Pi.single_apply]
  have htr_P' : (P' * K').trace.re = 1 + x := by
    have : (P' * K').trace = TrB K' 0 0 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, P',
        kronecker_apply, Matrix.one_apply, diagonal_apply, Fin.sum_univ_two, TrB]
      simp
    rw [this, hx]; ring
  have hG_exp : (G * K').trace.re =
      2 * t + (m' - l - t) * (K' (0, 0) (0, 0)).re - ((Y0 * K').trace.re - l * (1 + x)) := by
    dsimp only [G]
    simp only [sub_mul, add_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_add,
      trace_smul, smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul,
      hK'tr, htr_e00, htr_P']
    norm_num; ring
  have hmul := mul_le_mul_of_nonneg_left hK'00_le1 (sub_nonneg.mpr hm'_ge_t)
  dsimp only [t, m', rad] at hG_exp hmul ⊢
  linarith

/-- `PROOF_v146 §2` ("Pur transposé"): `(partialTranspose M).PosSemidef` for every rank-2
projector `K` on `ℂ^2 ⊗ ℂ^3` with `TrB K = diag(1 + d, 1 - d)`. -/
theorem pt_psd {d b : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    {K : State 2 3} (hKh : K.IsHermitian) (hKid : K * K = K) (hKtr : K.trace = 2)
    (hK00 : (TrB K 0 0).re = 1 + d) (hK01 : TrB K 0 1 = 0) :
    let Z2 : Sq 2 := diagonal ![1, -1]
    let M : State 2 3 := (((aOpt b d : ℝ) : ℂ) • (1 : Sq 2) + ((b * d : ℝ) : ℂ) • Z2) ⊗ₖ (1 : Sq 3) - K
    (partialTranspose M).PosSemidef := by
  intro Z2 M
  have hZ2_herm : Z2.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [Z2]
  have hM_herm : M.IsHermitian := by
    have hL : ((((aOpt b d : ℝ) : ℂ) • (1 : Sq 2) + ((b * d : ℝ) : ℂ) • Z2) ⊗ₖ (1 : Sq 3)).IsHermitian := by
      rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, conjTranspose_add,
        conjTranspose_smul, conjTranspose_smul, conjTranspose_one, hZ2_herm.eq,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    exact hL.sub hKh
  have hptM_herm : (partialTranspose M).IsHermitian := ConeDuality.partialTranspose_isHermitian hM_herm
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hptM_herm, fun ψ => ?_⟩
  rw [Complex.nonneg_iff]
  refine ⟨?_, (herm_im_zero hptM_herm ψ).symm⟩
  · by_cases hψ0 : ψ = 0
    · subst hψ0; simp
    have hψ_pos : 0 < (star ψ ⬝ᵥ ψ).re := by
      have hsum : (star ψ ⬝ᵥ ψ).re = ∑ p, ‖ψ p‖ ^ 2 := by
        simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_sum]
      rw [hsum]
      refine lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) fun he => hψ0 (funext fun p => ?_)
      have hp := (sum_eq_zero_iff_of_nonneg fun q _ => sq_nonneg ‖ψ q‖).mp he.symm p (mem_univ p)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
    let rψ : ℝ := Real.sqrt (star ψ ⬝ᵥ ψ).re
    let φ : Fin 2 × Fin 3 → ℂ := ((rψ⁻¹ : ℝ) : ℂ) • ψ
    have hφ_norm : (star φ ⬝ᵥ φ).re = 1 := by
      simp only [φ, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
      rw [← sq, inv_pow, Real.sq_sqrt hψ_pos.le, inv_mul_cancel₀ hψ_pos.ne']
    have hscale : (star ψ ⬝ᵥ partialTranspose M *ᵥ ψ).re =
        (star ψ ⬝ᵥ ψ).re * (star φ ⬝ᵥ partialTranspose M *ᵥ φ).re := by
      have hψ_eq : ψ = (rψ : ℂ) • φ := by
        dsimp only [φ]; rw [smul_smul, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hψ_pos), Complex.ofReal_one, one_smul]
      conv_lhs => rw [hψ_eq]
      rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul, ← sq, Real.sq_sqrt hψ_pos.le]
    rw [hscale]
    refine mul_nonneg hψ_pos.le ?_
    obtain ⟨U, V, z, hUu, hVu, hz0, hz1, hφ0⟩ := schmidt_2x3 φ hφ_norm
    have hUs : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hUu
    have hUm : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hUu
    have hVs : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hVu
    have hVm : V * Vᴴ = 1 := mem_unitaryGroup_iff.mp hVu
    let φ0 : Fin 2 × Fin 3 → ℂ := (Uᴴ ⊗ₖ Vᴴ) *ᵥ φ
    have hφ_eq : φ = (U ⊗ₖ V) *ᵥ φ0 := by
      dsimp only [φ0]
      rw [mulVec_mulVec, ← Matrix.mul_kronecker_mul, hUm, hVm, one_kronecker_one, one_mulVec]
    let Vc : Sq 3 := V.map (starRingEnd ℂ)
    have hVcu : Vc ∈ unitaryGroup (Fin 3) ℂ := by
      rw [mem_unitaryGroup_iff']
      ext i j
      have hij := congrArg (starRingEnd ℂ) (congrFun (congrFun hVs i) j)
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, map_sum, map_mul,
        Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, apply_ite, map_one,
        map_zero] at hij ⊢
      simpa [Vc, Matrix.map_apply, Complex.star_def] using hij
    have hVcs : Vcᴴ * Vc = 1 := mem_unitaryGroup_iff'.mp hVcu
    let W0 : State 2 3 := U ⊗ₖ Vc
    have hW0u : W0 ∈ unitaryGroup (Fin 2 × Fin 3) ℂ := by
      rw [mem_unitaryGroup_iff']
      change (U ⊗ₖ Vc)ᴴ * (U ⊗ₖ Vc) = 1
      rw [conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUs, hVcs, one_kronecker_one]
    have hW0m : W0 * W0ᴴ = 1 := mem_unitaryGroup_iff.mp hW0u
    let Y0 : State 2 3 := partialTranspose (vecMulVec φ0 (star φ0))
    have hpt_cov : partialTranspose (vecMulVec φ (star φ)) = W0 * Y0 * W0ᴴ := by
      rw [hφ_eq]; exact pt_local_unitary U V φ0
    let K' : State 2 3 := W0ᴴ * K * W0
    have hK'h : K'.IsHermitian := by
      dsimp only [K']
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hKh.eq, conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    have hK'id : K' * K' = K' := by
      dsimp only [K']
      calc W0ᴴ * K * W0 * (W0ᴴ * K * W0)
          = W0ᴴ * K * (W0 * W0ᴴ) * K * W0 := by simp only [Matrix.mul_assoc]
        _ = W0ᴴ * (K * K) * W0 := by rw [hW0m, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = W0ᴴ * K * W0 := by rw [hKid]
    have hK'tr : K'.trace = 2 := by
      dsimp only [K']; rw [Matrix.trace_mul_cycle, hW0m, Matrix.one_mul, hKtr]
    have hK'_psd : K'.PosSemidef := Budget.projection_pos hK'h hK'id
    have h1mK'_psd : (1 - K').PosSemidef := by
      apply Budget.projection_pos (isHermitian_one.sub hK'h)
      rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hK'id]; abel
    let x : ℝ := (TrB K' 0 0).re - 1
    have hTrB_K' : TrB K' = Uᴴ * TrB K * U := TrB_local_unitary U hVcu K
    have hTrB_K_eq : TrB K = (1 : Sq 2) + (d : ℂ) • Z2 := by
      have hK11 : (TrB K 1 1).re = 1 - d := by
        have htot : (TrB K).trace.re = 2 := by
          have : (TrB K).trace = K.trace := by simp [TrB, Matrix.trace, Fintype.sum_prod_type]
          rw [this, hKtr]; norm_num
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re] at htot
        linarith
      have hTrB_h : (TrB K).IsHermitian := by
        ext a c; simp only [conjTranspose_apply, TrB, star_sum]; exact sum_congr rfl fun q _ => hKh.apply _ _
      have hdiag_real (i : Fin 2) : TrB K i i = ((TrB K i i).re : ℂ) := by
        have h1 := hTrB_h.apply i i
        have him := congrArg Complex.im h1
        simp only [Complex.star_def, Complex.conj_im] at him
        exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
      have hK10 : TrB K 1 0 = 0 := by
        have := congrArg star (hTrB_h.apply 0 1)
        rw [star_star, hK01, star_zero] at this
        exact this
      ext i j; fin_cases i <;> fin_cases j
      · change TrB K 0 0 = _; rw [hdiag_real 0, hK00]; simp [Z2]
      · simp [hK01, Z2]
      · simp [hK10, Z2]
      · change TrB K 1 1 = _; rw [hdiag_real 1, hK11]; simp [Z2]; ring
    have hx_eq : x = d * ((Uᴴ * Z2 * U) 0 0).re := by
      have h00 := congrArg Complex.re (congrFun (congrFun hTrB_K' 0) 0)
      rw [hTrB_K_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUs,
        Matrix.mul_smul, Matrix.smul_mul] at h00
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
        Complex.add_re, Complex.one_re, Complex.re_ofReal_mul] at h00
      dsimp only [x]; linarith
    have hx_bounds : -d ≤ x ∧ x ≤ d := by
      have hU00 : ((Uᴴ * Z2 * U) 0 0).re = ‖U 0 0‖ ^ 2 - ‖U 1 0‖ ^ 2 := by
        simp [Z2, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two,
          Complex.conj_mul', ← Complex.ofReal_pow]; ring
      have hcol : ‖U 0 0‖ ^ 2 + ‖U 1 0‖ ^ 2 = 1 := by
        have h := congrArg Complex.re (congrFun (congrFun hUs 0) 0)
        simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two,
          Complex.conj_mul', ← Complex.ofReal_pow] using h
      rw [hx_eq, hU00]
      constructor <;> nlinarith [sq_nonneg ‖U 0 0‖, sq_nonneg ‖U 1 0‖]
    have hY0_entries (a c : Fin 2) (j l : Fin 3) :
        Y0 (a, j) (c, l) =
          if a = 0 ∧ c = 0 ∧ j = 0 ∧ l = 0 then (((1 + z) / 2 : ℝ) : ℂ)
          else if a = 1 ∧ c = 1 ∧ j = 1 ∧ l = 1 then (((1 - z) / 2 : ℝ) : ℂ)
          else if (a = 0 ∧ c = 1 ∧ j = 1 ∧ l = 0) ∨ (a = 1 ∧ c = 0 ∧ j = 0 ∧ l = 1) then
            ((Real.sqrt (1 - z ^ 2) / 2 : ℝ) : ℂ)
          else 0 := by
      change φ0 (a, l) * star (φ0 (c, j)) = _
      dsimp only [φ0]
      rw [hφ0 a l, hφ0 c j]
      have h1z : 0 ≤ (1 + z) / 2 := by linarith
      have h1mz : 0 ≤ (1 - z) / 2 := by linarith
      have hprod : Real.sqrt ((1 + z) / 2) * Real.sqrt ((1 - z) / 2) = Real.sqrt (1 - z ^ 2) / 2 := by
        rw [← Real.sqrt_mul h1z, show (1 + z) / 2 * ((1 - z) / 2) = (1 - z ^ 2) / 4 by ring,
          Real.sqrt_div (by nlinarith), show Real.sqrt 4 = 2 by norm_num]
      have hsq1 : ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ) * star ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ) =
          (((1 + z) / 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h1z]
      have hsq2 : ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ) * star ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ) =
          (((1 - z) / 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h1mz]
      have hsq12 : ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ) * star ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ) =
          ((Real.sqrt (1 - z ^ 2) / 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hprod]
      have hsq21 : ((Real.sqrt ((1 - z) / 2) : ℝ) : ℂ) * star ((Real.sqrt ((1 + z) / 2) : ℝ) : ℂ) =
          ((Real.sqrt (1 - z ^ 2) / 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm, hprod]
      fin_cases a <;> fin_cases c <;> fin_cases j <;> fin_cases l <;>
        simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte,
          show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
          show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
          show (⟨2, by decide⟩ : Fin 3) ≠ 0 by decide, show (⟨2, by decide⟩ : Fin 3) ≠ 1 by decide,
          and_true, and_false, or_self, or_true, or_false,
          star_zero, mul_zero, zero_mul, hsq1, hsq2, hsq12, hsq21]
    have hTrB_Y0 : TrB Y0 = diagonal ![(((1 + z) / 2 : ℝ) : ℂ), (((1 - z) / 2 : ℝ) : ℂ)] := by
      ext a c; fin_cases a <;> fin_cases c <;>
        simp [TrB, Fin.sum_univ_three, hY0_entries]
    have htr_M : (partialTranspose (vecMulVec φ (star φ)) * M).trace.re =
        aOpt b d + b * z * x - (Y0 * K').trace.re := by
      rw [hpt_cov]
      have hcyc : (W0 * Y0 * W0ᴴ * M).trace = (Y0 * (W0ᴴ * M * W0)).trace := by
        calc (W0 * Y0 * W0ᴴ * M).trace
            = (W0 * (Y0 * (W0ᴴ * M))).trace := by simp only [Matrix.mul_assoc]
          _ = (Y0 * (W0ᴴ * M) * W0).trace := Matrix.trace_mul_comm _ _
          _ = (Y0 * (W0ᴴ * M * W0)).trace := by simp only [Matrix.mul_assoc]
      rw [hcyc]
      have hWM : W0ᴴ * M * W0 =
          ((((aOpt b d : ℝ) : ℂ) • (1 : Sq 2) + ((b * d : ℝ) : ℂ) • (Uᴴ * Z2 * U)) ⊗ₖ (1 : Sq 3)) - K' := by
        dsimp only [M, W0, K']
        rw [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
          ← Matrix.mul_kronecker_mul, Matrix.mul_one, hVcs]
        congr 1; congr 1
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, hUs]
      rw [hWM, mul_sub, trace_sub, Complex.sub_re, trace_mul_comm Y0, trace_kron_one_mul, hTrB_Y0]
      have hU_Z2_tr : (Uᴴ * Z2 * U).trace = 0 := by
        rw [trace_unitary_conj hUu Z2]; simp [Z2, Matrix.trace, Fin.sum_univ_two]
      have hU_Z2_11 : ((Uᴴ * Z2 * U) 1 1).re = -((Uᴴ * Z2 * U) 0 0).re := by
        have h := congrArg Complex.re hU_Z2_tr
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re, Complex.zero_re] at h
        linarith
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul,
        smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
      have hd1' : (diagonal ![(((1 + z) / 2 : ℝ) : ℂ), (((1 - z) / 2 : ℝ) : ℂ)]).trace.re = 1 := by
        simp [Matrix.trace, Fin.sum_univ_two]; ring
      have hd2' : (Uᴴ * Z2 * U * diagonal ![(((1 + z) / 2 : ℝ) : ℂ), (((1 - z) / 2 : ℝ) : ℂ)]).trace.re =
          z * ((Uᴴ * Z2 * U) 0 0).re := by
        let Q := Uᴴ * Z2 * U
        let D := diagonal ![(((1 + z) / 2 : ℝ) : ℂ), (((1 - z) / 2 : ℝ) : ℂ)]
        have h0 : (Q * D) 0 0 = Q 0 0 * (((1 + z) / 2 : ℝ) : ℂ) := by
          simp [D, Matrix.mul_apply, Fin.sum_univ_two]
        have h1 : (Q * D) 1 1 = Q 1 1 * (((1 - z) / 2 : ℝ) : ℂ) := by
          simp [D, Matrix.mul_apply, Fin.sum_univ_two]
        change (Q * D).trace.re = z * (Q 0 0).re
        rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, h0, h1,
          Complex.add_re, mul_comm (Q 0 0), mul_comm (Q 1 1),
          Complex.re_ofReal_mul, Complex.re_ofReal_mul, show (Q 1 1).re = -(Q 0 0).re from hU_Z2_11]
        ring
      rw [hd1', hd2', hx_eq]; ring
    rw [pt_trace_swap φ M, htr_M]
    have hY0_h : Y0.IsHermitian :=
      ConeDuality.partialTranspose_isHermitian (posSemidef_vecMulVec_self_star φ0).isHermitian
    have hky (l : ℝ) (hlz : l ≤ z) :
        (Y0 * K').trace.re ≤ (1 + z) / 2 + l * (x - 1 / 2) + Real.sqrt (l ^ 2 + 1 - z ^ 2) / 2 :=
      pt_kyfan_bound hz0 hz1 hlz hY0_h hY0_entries hK'_psd h1mK'_psd hK'tr rfl
    have hx1_case (hx1 : x = 1) : (Y0 * K').trace.re ≤ (1 + z) / 2 := by
      have h11_zero : (TrB K' 1 1).re = 0 := by
        have htot : (TrB K').trace.re = 2 := by
          have : (TrB K').trace = K'.trace := by simp [TrB, Matrix.trace, Fintype.sum_prod_type]
          rw [this, hK'tr]; norm_num
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re] at htot
        dsimp only [x] at hx1; linarith
      have hK'_row1 (j : Fin 3) (q : Fin 2 × Fin 3) : K' (1, j) q = 0 := by
        have hdiag0 : (K' (1, j) (1, j)).re = 0 := by
          have hsum : ∑ l : Fin 3, (K' (1, l) (1, l)).re = 0 := by
            simpa [TrB, Complex.re_sum] using h11_zero
          have hnn (l : Fin 3) : 0 ≤ (K' (1, l) (1, l)).re :=
            (Complex.nonneg_iff.mp (hK'_psd.diag_nonneg (i := (1, l)))).1
          exact (sum_eq_zero_iff_of_nonneg fun l _ => hnn l).mp hsum j (mem_univ j)
        have hnorm0 : ∑ r : Fin 2 × Fin 3, ‖K' (1, j) r‖ ^ 2 = 0 := by
          have h1 : (K' * K') (1, j) (1, j) = K' (1, j) (1, j) := congrFun (congrFun hK'id _) _
          have h2 : ((K' * K') (1, j) (1, j)).re = ∑ r : Fin 2 × Fin 3, ‖K' (1, j) r‖ ^ 2 := by
            simp only [Matrix.mul_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← hK'h.apply (1, j) r, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
              Complex.ofReal_re, Complex.norm_conj]
          rw [← h2, h1, hdiag0]
        have hq := (sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg ‖K' (1, j) r‖).mp hnorm0 q (mem_univ q)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hq)
      have hK'_col1 (p : Fin 2 × Fin 3) (j : Fin 3) : K' p (1, j) = 0 := by
        rw [← hK'h.apply p (1, j), hK'_row1 j p, star_zero]
      have hY0K' : (Y0 * K').trace.re = ((1 + z) / 2) * (K' (0, 0) (0, 0)).re := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          Fin.sum_univ_three, hY0_entries, hK'_row1, hK'_col1]
        simp
      have hK'00_le1 : (K' (0, 0) (0, 0)).re ≤ 1 := by
        let e00 : Fin 2 × Fin 3 → ℂ := Pi.single (0, 0) (1 : ℂ)
        have h1 : 0 ≤ (star e00 ⬝ᵥ (1 - K') *ᵥ e00).re :=
          (Complex.nonneg_iff.mp (h1mK'_psd.dotProduct_mulVec_nonneg e00)).1
        have hval : (star e00 ⬝ᵥ (1 - K') *ᵥ e00).re = 1 - (K' (0, 0) (0, 0)).re := by
          simp [e00, mulVec, dotProduct, Pi.single_apply]
        linarith
      rw [hY0K']
      nlinarith
    have hfin := pt_scalar_bound hb0 hb1 hd0 hd1 hz0 hz1 hx_bounds.1 hx_bounds.2 hky hx1_case
    linarith

/-! ## Section 4: `2 × 3` & `2 × 2` BP Interpolation Inequalities via `ppt_two_three` -/

/-- `PROOF_v146 §2` Main `2 × 3` Theorem: for every rank-2 projector `K` on `ℂ^2 ⊗ ℂ^3` with
diagonal `TrB K = diag(1 + d, 1 - d)` (`0 ≤ d ≤ 1`), every `b ∈ [0, 1/2]`, and EVERY
block-positive operator `Y` on `ℂ^2 ⊗ ℂ^3`,
`Re Tr(Y K) ≤ Re Tr(Y ((aOpt b d • I + b d Z) ⊗ I_3))`. -/
theorem bp_interp_2x3 {d b : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    {K : State 2 3} (hKh : K.IsHermitian) (hKid : K * K = K) (hKtr : K.trace = 2)
    (hK00 : (TrB K 0 0).re = 1 + d) (hK01 : TrB K 0 1 = 0)
    {Y : State 2 3} (hY : IsProductPositive Y) :
    let Z2 : Sq 2 := diagonal ![1, -1]
    (Y * K).trace.re ≤
      (Y * ((((aOpt b d : ℝ) : ℂ) • (1 : Sq 2) + ((b * d : ℝ) : ℂ) • Z2) ⊗ₖ (1 : Sq 3))).trace.re := by
  intro Z2
  let M : State 2 3 := (((aOpt b d : ℝ) : ℂ) • (1 : Sq 2) + ((b * d : ℝ) : ℂ) • Z2) ⊗ₖ (1 : Sq 3) - K
  have hM_psd : M.PosSemidef := direct_psd hd0 hd1 hb0 hb1 hKh hKid hKtr hK00
  have hM_ppt : IsPPT M := pt_psd hd0 hd1 hb0 hb1 hKh hKid hKtr hK00 hK01
  have hM_cone : IsSeparableCone M := by
    by_cases hM0 : M = 0
    · exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, by simp [hM0]⟩
    · have htr_pos : 0 < M.trace.re := by
        have hnn := (Complex.nonneg_iff.mp hM_psd.trace_nonneg).1
        refine lt_of_le_of_ne hnn fun h0 => hM0 ?_
        have hbpM : IsProductPositive M :=
          ⟨hM_psd.isHermitian, GurvitsBarnum.IsBlockPositive.of_posSemidef hM_psd⟩
        have hf := bp_frobenius_sq_le_trace_sq M hbpM
        rw [Bridge.re_trace_mul_self hM_psd.isHermitian, ← h0, zero_pow (by decide)] at hf
        ext p q
        have hp := Finset.single_le_sum (s := Finset.univ) (f := fun a => ∑ c, ‖M a c‖ ^ 2)
          (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ p)
        have hq := Finset.single_le_sum (s := Finset.univ) (f := fun c => ‖M p c‖ ^ 2)
          (fun _ _ => sq_nonneg _) (mem_univ q)
        exact norm_eq_zero.mp (by nlinarith [hq.trans (hp.trans hf)])
      let tM : ℝ := M.trace.re
      have htr_im : M.trace.im = 0 := (Complex.nonneg_iff.mp hM_psd.trace_nonneg).2.symm
      have htrC : M.trace = (tM : ℂ) := Complex.ext rfl htr_im
      let ρ : State 2 3 := ((tM⁻¹ : ℝ) : ℂ) • M
      have hρ_dm : IsDensityMatrix ρ := by
        refine ⟨hM_psd.smul (by exact_mod_cast inv_nonneg.mpr htr_pos.le), ?_⟩
        rw [trace_smul, smul_eq_mul, htrC, ← Complex.ofReal_mul, inv_mul_cancel₀ htr_pos.ne',
          Complex.ofReal_one]
      have hρ_ppt : IsPPT ρ := by
        unfold IsPPT
        have : partialTranspose ρ = ((tM⁻¹ : ℝ) : ℂ) • partialTranspose M := by
          ext p q; simp [ρ, partialTranspose]
        rw [this]
        exact hM_ppt.smul (by exact_mod_cast inv_nonneg.mpr htr_pos.le)
      obtain ⟨r, p, α, β, hp, _, hα, hβ, hρ_sep⟩ := ppt_two_three ρ hρ_dm hρ_ppt
      refine ⟨r, fun i => tM * p i, α, β, fun i => mul_nonneg htr_pos.le (hp i), hα, hβ, ?_⟩
      have htM_ne : tM ≠ 0 := htr_pos.ne'
      have hM_eq : M = tM • ρ := by
        ext a b
        simp only [ρ, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc,
          ← Complex.ofReal_mul]
        rw [mul_inv_cancel₀ htM_ne, Complex.ofReal_one, one_mul]
      rw [hM_eq, hρ_sep, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]
  have hnn := ConeDuality.trace_nonneg_of_isSeparableCone hY hM_cone
  dsimp only [M] at hnn
  rw [mul_sub, trace_sub, Complex.sub_re] at hnn
  linarith

end TwoLargest2x3
end OpenQuantumProblem15
