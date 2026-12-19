module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Blocks
public import OQP15V3.Extremal
public import OQP15V3.GB.Contraction

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix Finset

namespace OpenQuantumProblem15
namespace NeutralLines

open PurityContact Blocks GurvitsBarnum.Contr

/-! ## Section 1: Inner-Product Helpers & Householder Unitary Extension -/

lemma dot_conj_symm {k : ℕ} (u v : Fin k → ℂ) : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
  simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star]

lemma herm_dot_mulVec {k : ℕ} {H : Sq k} (hH : H.IsHermitian) (u v : Fin k → ℂ) :
    star u ⬝ᵥ H *ᵥ v = star (H *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, star_mulVec, hH.eq]

lemma herm_dot_comm {k : ℕ} {H : Sq k} (hH : H.IsHermitian) (u v : Fin k → ℂ) :
    star v ⬝ᵥ H *ᵥ u = star (star u ⬝ᵥ H *ᵥ v) := by
  rw [herm_dot_mulVec hH, dot_conj_symm]

lemma conj_herm {k : ℕ} {H : Sq k} (hH : H.IsHermitian) (Q : Sq k) :
    (Qᴴ * H * Q).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hH.eq, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

lemma trace_unitary_conj {k : ℕ} {Q : Sq k} (hQ : Q ∈ unitaryGroup (Fin k) ℂ) (H : Sq k) :
    (Qᴴ * H * Q).trace = H.trace := by
  have hQQ : Q * Qᴴ = 1 := mem_unitaryGroup_iff.mp hQ
  rw [Matrix.trace_mul_cycle, hQQ, Matrix.one_mul]

/-- Real quadratic form `Re ⟨v, H v⟩` for a Hermitian matrix `H`. -/
noncomputable def qform {k : ℕ} (H : Sq k) (v : Fin k → ℂ) : ℝ :=
  (star v ⬝ᵥ H *ᵥ v).re

lemma qform_real {k : ℕ} {H : Sq k} (hH : H.IsHermitian) (v : Fin k → ℂ) :
    star v ⬝ᵥ H *ᵥ v = (qform H v : ℂ) := by
  have hst : star (star v ⬝ᵥ H *ᵥ v) = star v ⬝ᵥ H *ᵥ v := (herm_dot_comm hH v v).symm
  have him := congrArg Complex.im hst
  simp only [Complex.star_def, Complex.conj_im] at him
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

lemma qform_smul {k : ℕ} (H : Sq k) (c : ℂ) (v : Fin k → ℂ) :
    qform H (c • v) = ‖c‖ ^ 2 * qform H v := by
  unfold qform
  rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

lemma qform_add {k : ℕ} {H : Sq k} (hH : H.IsHermitian) (u v : Fin k → ℂ) :
    qform H (u + v) = qform H u + qform H v + 2 * (star u ⬝ᵥ H *ᵥ v).re := by
  unfold qform
  rw [star_add, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, herm_dot_comm hH u v]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

lemma qform_lincomb {k : ℕ} {H : Sq k} (hH : H.IsHermitian) (a b : ℂ) (u v : Fin k → ℂ) :
    qform H (a • u + b • v) =
      ‖a‖ ^ 2 * qform H u + ‖b‖ ^ 2 * qform H v +
        2 * (star a * b * (star u ⬝ᵥ H *ᵥ v)).re := by
  rw [qform_add hH, qform_smul, qform_smul]
  congr 1
  rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc]

lemma qform_conj {k : ℕ} (H Q : Sq k) (v : Fin k → ℂ) :
    qform (Qᴴ * H * Q) v = qform H (Q *ᵥ v) := by
  unfold qform
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

lemma norm_sq_eq_dot {k : ℕ} (v : Fin k → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : Fin k, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]

lemma norm_sq_nonneg {k : ℕ} (v : Fin k → ℂ) : 0 ≤ (star v ⬝ᵥ v).re := by
  rw [norm_sq_eq_dot]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma norm_sq_pos_iff {k : ℕ} (v : Fin k → ℂ) :
    0 < (star v ⬝ᵥ v).re ↔ v ≠ 0 := by
  rw [norm_sq_eq_dot]
  constructor
  · intro h hv; subst hv; simp at h
  · intro hv
    have hnn : 0 ≤ ∑ i : Fin k, ‖v i‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    refine lt_of_le_of_ne hnn fun he => hv (funext fun i => ?_)
    have hi := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖v j‖).mp he.symm i (mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

lemma dot_self_real {k : ℕ} (v : Fin k → ℂ) :
    star v ⬝ᵥ v = ((star v ⬝ᵥ v).re : ℂ) := by
  simpa only [qform, Matrix.one_mulVec] using qform_real (isHermitian_one : (1 : Sq k).IsHermitian) v

lemma normalize_vec {k : ℕ} {v : Fin k → ℂ} (hv : v ≠ 0) :
    let r : ℝ := Real.sqrt (star v ⬝ᵥ v).re
    0 < r ∧ (star (((r⁻¹ : ℝ) : ℂ) • v) ⬝ᵥ (((r⁻¹ : ℝ) : ℂ) • v)).re = 1 := by
  have hp : 0 < (star v ⬝ᵥ v).re := (norm_sq_pos_iff v).mpr hv
  refine ⟨Real.sqrt_pos.mpr hp, ?_⟩
  have h1 : qform 1 ((((Real.sqrt (star v ⬝ᵥ v).re)⁻¹ : ℝ) : ℂ) • v) = 1 := by
    rw [qform_smul]
    simp only [qform, Matrix.one_mulVec, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  simpa only [qform, Matrix.one_mulVec] using h1

/-- Extend any unit vector `u : Fin k → ℂ` to a unitary matrix `Q` whose `i₀`-th column is `u`,
via an explicit algebraic Householder reflection. -/
theorem exists_unitary_col {k : ℕ} (i₀ : Fin k) (u : Fin k → ℂ) (hu : (star u ⬝ᵥ u).re = 1) :
    ∃ Q : Sq k, Q ∈ unitaryGroup (Fin k) ℂ ∧ Q *ᵥ Pi.single i₀ (1 : ℂ) = u := by
  let e : Fin k → ℂ := Pi.single i₀ (1 : ℂ)
  let ω : ℂ := if h : u i₀ = 0 then 1 else -(star (u i₀) / ((‖u i₀‖ : ℝ) : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    by_cases h0 : u i₀ = 0
    · simp [ω, h0]
    · simp only [ω, h0, ↓reduceDIte, norm_neg, norm_div, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
  have hω_mul : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hω_norm]; norm_num
  have hω_mul' : ω * star ω = 1 := by rw [mul_comm]; exact hω_mul
  have hωu : ω * u i₀ = -((‖u i₀‖ : ℝ) : ℂ) := by
    by_cases h0 : u i₀ = 0
    · simp [ω, h0]
    · simp only [ω, h0, ↓reduceDIte]
      have hn : ((‖u i₀‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [neg_mul, div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, sq, Complex.ofReal_mul, mul_div_cancel_left₀ _ hn]
  let v : Fin k → ℂ := ω • u - e
  have hv_norm : star v ⬝ᵥ v = ((2 * (1 + ‖u i₀‖) : ℝ) : ℂ) := by
    have he_dot : star e ⬝ᵥ e = 1 := by simp [e, dotProduct, Pi.single_apply]
    have hu_dot : star u ⬝ᵥ u = 1 := by rw [dot_self_real, hu, Complex.ofReal_one]
    have heu : star e ⬝ᵥ u = u i₀ := by simp [e, dotProduct, Pi.single_apply]
    have hue : star u ⬝ᵥ e = star (u i₀) := by simp [e, dotProduct, Pi.single_apply]
    have hωu' : star ω * star (u i₀) = -((‖u i₀‖ : ℝ) : ℂ) := by
      have := congrArg star hωu
      simpa [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal] using this
    simp only [v, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, he_dot, hue, heu, hu_dot]
    have hexp : ω * (star ω * 1 - u i₀) - (star ω * star (u i₀) - 1) =
        (ω * star ω) - (ω * u i₀) - (star ω * star (u i₀)) + 1 := by ring
    rw [hexp, hω_mul', hωu, hωu']
    push_cast; ring
  let d : ℝ := 2 * (1 + ‖u i₀‖)
  have hd_pos : 0 < d := by dsimp only [d]; linarith [norm_nonneg (u i₀)]
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  let R : Sq k := 1 - (((2 / d : ℝ) : ℂ)) • vecMulVec v (star v)
  have hRh : Rᴴ = R := by
    have hvv : (vecMulVec v (star v))ᴴ = vecMulVec v (star v) :=
      (posSemidef_vecMulVec_self_star v).isHermitian.eq
    simp only [R, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hvv,
      Complex.star_def, Complex.conj_ofReal]
  have hRR : R * R = 1 := by
    have hsq : vecMulVec v (star v) * vecMulVec v (star v) = (d : ℂ) • vecMulVec v (star v) := by
      ext p q
      simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply, smul_eq_mul]
      calc ∑ r, v p * star (v r) * (v r * star (v q))
          = v p * (∑ r, star (v r) * v r) * star (v q) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              exact sum_congr rfl fun r _ => by ring
        _ = (d : ℂ) * (v p * star (v q)) := by
              change v p * (star v ⬝ᵥ v) * star (v q) = _
              rw [hv_norm]; ring
    simp only [R, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hsq, smul_smul]
    have hc : (((2 / d : ℝ) : ℂ)) * ((((2 / d : ℝ) : ℂ)) * (d : ℂ)) =
        (((2 / d : ℝ) : ℂ)) + (((2 / d : ℝ) : ℂ)) := by
      push_cast; field_simp [hdC]; ring
    rw [hc, add_smul]
    abel
  have hRe : R *ᵥ e = ω • u := by
    have hve : star v ⬝ᵥ e = -((1 + ‖u i₀‖ : ℝ) : ℂ) := by
      have h1 : star u ⬝ᵥ e = star (u i₀) := by simp [e, dotProduct, Pi.single_apply]
      have h2 : star e ⬝ᵥ e = 1 := by simp [e, dotProduct, Pi.single_apply]
      have hωu' : star ω * star (u i₀) = -((‖u i₀‖ : ℝ) : ℂ) := by
        have := congrArg star hωu
        simpa [star_mul, mul_comm, Complex.star_def, Complex.conj_ofReal] using this
      simp only [v, star_sub, star_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul, h1, h2, hωu']
      push_cast; ring
    have hvv_e : vecMulVec v (star v) *ᵥ e = (star v ⬝ᵥ e) • v := by
      funext p
      simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    simp only [R, sub_mulVec, one_mulVec, smul_mulVec, hvv_e, hve, smul_smul]
    have hcoef : (((2 / d : ℝ) : ℂ)) * (-((1 + ‖u i₀‖ : ℝ) : ℂ)) = -1 := by
      dsimp only [d]; push_cast; field_simp [hdC]
    rw [hcoef, neg_one_smul, sub_neg_eq_add]
    dsimp only [v]; abel
  let Q : Sq k := star ω • R
  refine ⟨Q, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff']
    change Qᴴ * Q = 1
    simp only [Q, conjTranspose_smul, star_star, hRh, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hRR, hω_mul, one_smul]
  · change (star ω • R) *ᵥ e = u
    rw [smul_mulVec, hRe, smul_smul, hω_mul, one_smul]

private noncomputable def crossC (a b : Fin 3 → ℂ) : Fin 3 → ℂ
  | 0 => star (a 1 * b 2 - a 2 * b 1)
  | 1 => star (a 2 * b 0 - a 0 * b 2)
  | 2 => star (a 0 * b 1 - a 1 * b 0)

private lemma complex_cross_orth (a b : Fin 3 → ℂ) :
    star a ⬝ᵥ crossC a b = 0 ∧ star b ⬝ᵥ crossC a b = 0 := by
  constructor <;>
    (simp only [crossC, dotProduct, Fin.sum_univ_three, Pi.star_apply, star_sub, star_mul]; ring)

private lemma complex_cross_zero_iff {a b : Fin 3 → ℂ} (ha : (star a ⬝ᵥ a).re = 1) :
    crossC a b = 0 ↔ b = (star a ⬝ᵥ b) • a := by
  constructor
  · intro h0
    have h0' : a 1 * b 2 - a 2 * b 1 = 0 := by
      have := congrArg star (congrFun h0 0)
      simpa [crossC] using this
    have h1' : a 2 * b 0 - a 0 * b 2 = 0 := by
      have := congrArg star (congrFun h0 1)
      simpa [crossC] using this
    have h2' : a 0 * b 1 - a 1 * b 0 = 0 := by
      have := congrArg star (congrFun h0 2)
      simpa [crossC] using this
    have ha1 : star (a 0) * a 0 + star (a 1) * a 1 + star (a 2) * a 2 = 1 := by
      have := dot_self_real a
      rw [ha, Complex.ofReal_one] at this
      simpa only [dotProduct, Fin.sum_univ_three, Pi.star_apply] using this
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_three, Pi.star_apply]
    fin_cases i
    · change b 0 = _ * a 0
      linear_combination -b 0 * ha1 - star (a 1) * h2' + star (a 2) * h1'
    · change b 1 = _ * a 1
      linear_combination -b 1 * ha1 + star (a 0) * h2' - star (a 2) * h0'
    · change b 2 = _ * a 2
      linear_combination -b 2 * ha1 - star (a 0) * h1' + star (a 1) * h0'
  · intro hb
    rw [hb]
    funext i
    fin_cases i
    · simp only [crossC, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      change star (a 1 * ((star a ⬝ᵥ b) * a 2) - a 2 * ((star a ⬝ᵥ b) * a 1)) = 0
      rw [show a 1 * ((star a ⬝ᵥ b) * a 2) - a 2 * ((star a ⬝ᵥ b) * a 1) = 0 by ring, star_zero]
    · simp only [crossC, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      change star (a 2 * ((star a ⬝ᵥ b) * a 0) - a 0 * ((star a ⬝ᵥ b) * a 2)) = 0
      rw [show a 2 * ((star a ⬝ᵥ b) * a 0) - a 0 * ((star a ⬝ᵥ b) * a 2) = 0 by ring, star_zero]
    · simp only [crossC, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      change star (a 0 * ((star a ⬝ᵥ b) * a 1) - a 1 * ((star a ⬝ᵥ b) * a 0)) = 0
      rw [show a 0 * ((star a ⬝ᵥ b) * a 1) - a 1 * ((star a ⬝ᵥ b) * a 0) = 0 by ring, star_zero]

private lemma exists_unit_phase_re_zero (z : ℂ) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ (ω * z).re = 0 := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · let ω : ℂ := Complex.I * star z / ((‖z‖ : ℝ) : ℂ)
    refine ⟨ω, ?_, ?_⟩
    · simp only [ω, norm_div, norm_mul, Complex.norm_I, one_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hz)]
    · have hmul : ω * z = Complex.I * ((‖z‖ : ℝ) : ℂ) := by
        dsimp only [ω]
        have hn : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        rw [div_mul_eq_mul_div, mul_assoc, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, sq, Complex.ofReal_mul, ← mul_assoc, mul_div_cancel_right₀ _ hn]
      rw [hmul, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring

/-! ## Section 2: Segment Lemmas & Au-Yeung–Poon Theorem (`n ≥ 3`) -/

/-- Elementary 2D segment lemma: for Hermitian `B, C` on `ℂ^k` and unit `x, y` with
`⟨x, B x⟩ = ⟨y, B y⟩ = 0` and `⟨x, C x⟩ ≥ 0 ≥ ⟨y, C y⟩`, there is a unit `z` in `span{x, y}`
with `⟨z, B z⟩ = 0` and `⟨z, C z⟩ = 0`. -/
theorem two_matrix_segment {k : ℕ} {B C : Sq k} (hB : B.IsHermitian) (_hC : C.IsHermitian)
    {x y : Fin k → ℂ} (hx : (star x ⬝ᵥ x).re = 1) (hy : (star y ⬝ᵥ y).re = 1)
    (hBx : qform B x = 0) (hBy : qform B y = 0)
    (hCx : 0 ≤ qform C x) (hCy : qform C y ≤ 0) :
    ∃ z : Fin k → ℂ, (star z ⬝ᵥ z).re = 1 ∧
      qform B z = 0 ∧ qform C z = 0 ∧
      ∃ α β : ℂ, z = α • x + β • y := by
  by_cases hCx0 : qform C x = 0
  · exact ⟨x, hx, hBx, hCx0, 1, 0, by simp⟩
  by_cases hCy0 : qform C y = 0
  · exact ⟨y, hy, hBy, hCy0, 0, 1, by simp⟩
  have hCx_pos : 0 < qform C x := lt_of_le_of_ne hCx (Ne.symm hCx0)
  have hCy_neg : qform C y < 0 := lt_of_le_of_ne hCy hCy0
  obtain ⟨ω, hω1, hωre⟩ := exists_unit_phase_re_zero (star x ⬝ᵥ B *ᵥ y)
  let γ : ℝ → Fin k → ℂ := fun t => ((Real.cos t : ℝ) : ℂ) • x + (((Real.sin t : ℝ) : ℂ) * ω) • y
  have hγ_ne (t : ℝ) : γ t ≠ 0 := by
    intro h0
    have hcos_sin : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    by_cases hs : Real.sin t = 0
    · have hc : Real.cos t ≠ 0 := by intro hc0; rw [hc0, hs] at hcos_sin; norm_num at hcos_sin
      have h0' : (((Real.cos t : ℝ) : ℂ)) • x = 0 := by
        simpa only [γ, hs, Complex.ofReal_zero, zero_mul, zero_smul, add_zero] using h0
      have hx0 : x = 0 := (smul_eq_zero.mp h0').resolve_left (Complex.ofReal_ne_zero.mpr hc)
      rw [hx0] at hx; simp at hx
    · have hne : (((Real.sin t : ℝ) : ℂ) * ω) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.mpr hs) (norm_ne_zero_iff.mp (by rw [hω1]; norm_num))
      let lam : ℂ := -(((Real.cos t : ℝ) : ℂ)) / (((Real.sin t : ℝ) : ℂ) * ω)
      have hy_eq : y = lam • x := by
        have h1 : (((Real.sin t : ℝ) : ℂ) * ω) • y = (-(((Real.cos t : ℝ) : ℂ))) • x := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
        have := congrArg (fun v => ((((Real.sin t : ℝ) : ℂ) * ω)⁻¹) • v) h1
        simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul, lam, div_eq_inv_mul] using this
      have hCy' : qform C y = ‖lam‖ ^ 2 * qform C x := by rw [hy_eq, qform_smul]
      nlinarith [sq_nonneg ‖lam‖]
  have hγ_B (t : ℝ) : qform B (γ t) = 0 := by
    dsimp only [γ]
    rw [qform_lincomb hB, hBx, hBy, mul_zero, mul_zero, add_zero, zero_add]
    have h1 : star (((Real.cos t : ℝ) : ℂ)) * (((Real.sin t : ℝ) : ℂ) * ω) * (star x ⬝ᵥ B *ᵥ y) =
        (((Real.cos t * Real.sin t : ℝ) : ℂ)) * (ω * (star x ⬝ᵥ B *ᵥ y)) := by
      rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    rw [h1, Complex.re_ofReal_mul, hωre, mul_zero, mul_zero]
  let f : ℝ → ℝ := fun t => qform C (γ t)
  have hf_cont : Continuous f := by
    have hγi (i : Fin k) : Continuous (fun t => γ t i) := by
      simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    unfold f qform
    simp only [mulVec, dotProduct]
    refine Complex.continuous_re.comp ?_
    refine continuous_finsetSum _ fun i _ => (hγi i).star.mul ?_
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (hγi j)
  have hf0 : f 0 = qform C x := by simp [f, γ]
  have hfpi : f (Real.pi / 2) = qform C y := by
    simp only [f, γ, Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero, zero_smul,
      zero_add, Complex.ofReal_one, one_mul, qform_smul, hω1, one_pow, one_mul]
  have hmem : (0 : ℝ) ∈ Set.Icc (f (Real.pi / 2)) (f 0) := ⟨by rw [hfpi]; linarith, by rw [hf0]; linarith⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    hf_cont.continuousOn hmem
  obtain ⟨_, hz_norm⟩ := normalize_vec (hγ_ne t)
  let r : ℝ := Real.sqrt (star (γ t) ⬝ᵥ γ t).re
  refine ⟨(((r⁻¹ : ℝ) : ℂ)) • γ t, hz_norm, ?_, ?_,
    (((r⁻¹ : ℝ) : ℂ)) * ((Real.cos t : ℝ) : ℂ),
    (((r⁻¹ : ℝ) : ℂ)) * (((Real.sin t : ℝ) : ℂ) * ω), ?_⟩
  · rw [qform_smul, hγ_B t, mul_zero]
  · rw [qform_smul, show qform C (γ t) = f t from rfl, ht, mul_zero]
  · simp only [γ, smul_add, smul_smul]

/-- Cubic real root existence via 1D IVT. -/
private lemma exists_cubic_root {a b c d : ℝ} (ha : a ≠ 0) :
    ∃ x : ℝ, a * x ^ 3 + b * x ^ 2 + c * x + d = 0 := by
  let f : ℝ → ℝ := fun x => a * x ^ 3 + b * x ^ 2 + c * x + d
  have hcont : Continuous f := by unfold f; fun_prop
  let R : ℝ := 1 + (|b| + |c| + |d|) / |a|
  have hR_ge : 1 ≤ R := le_add_of_nonneg_right (div_nonneg (by positivity) (abs_nonneg _))
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hR_bound : |b| * R ^ 2 + |c| * R + |d| < |a| * R ^ 3 := by
    have h1 : |b| * R ^ 2 + |c| * R + |d| ≤ (|b| + |c| + |d|) * R ^ 2 := by
      have hR2 : R ≤ R ^ 2 := by nlinarith
      have h1R2 : 1 ≤ R ^ 2 := by nlinarith
      nlinarith [abs_nonneg b, abs_nonneg c, abs_nonneg d]
    have h2 : |b| + |c| + |d| < |a| * R := by
      have hdef : |a| * R = |a| + (|b| + |c| + |d|) := by
        dsimp only [R]; rw [mul_add, mul_one, mul_div_cancel₀ _ ha_pos.ne']
      linarith
    have h3 : (|b| + |c| + |d|) * R ^ 2 < |a| * R * R ^ 2 :=
      mul_lt_mul_of_pos_right h2 (by positivity)
    linarith [show |a| * R * R ^ 2 = |a| * R ^ 3 by ring]
  have hneg_R : -R ≤ R := by linarith
  have htail (s : ℝ) (hs : |s| = R) : |b * s ^ 2 + c * s + d| ≤ |b| * R ^ 2 + |c| * R + |d| := by
    have h1 := abs_add_le (b * s ^ 2 + c * s) d
    have h2 := abs_add_le (b * s ^ 2) (c * s)
    rw [abs_mul, abs_mul, abs_pow, hs] at h2
    linarith
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos'
  · have hfa : |a| = -a := abs_of_neg ha_neg
    have hfR : f R < 0 := by
      have hle := (abs_le.mp (htail R (abs_of_nonneg (by linarith)))).2
      dsimp only [f]; rw [hfa] at hR_bound; linarith
    have hfmR : 0 < f (-R) := by
      have hge := (abs_le.mp (htail (-R) (by rw [abs_neg, abs_of_nonneg (by linarith)]))).1
      dsimp only [f]; rw [hfa] at hR_bound
      have : a * (-R) ^ 3 = -a * R ^ 3 := by ring
      linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc' hneg_R hcont.continuousOn ⟨hfR.le, hfmR.le⟩
    exact ⟨x, hx⟩
  · have hfa : |a| = a := abs_of_pos ha_pos'
    have hfR : 0 < f R := by
      have hge := (abs_le.mp (htail R (abs_of_nonneg (by linarith)))).1
      dsimp only [f]; rw [hfa] at hR_bound; linarith
    have hfmR : f (-R) < 0 := by
      have hle := (abs_le.mp (htail (-R) (by rw [abs_neg, abs_of_nonneg (by linarith)]))).2
      dsimp only [f]; rw [hfa] at hR_bound
      have : a * (-R) ^ 3 = -a * R ^ 3 := by ring
      linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hneg_R hcont.continuousOn ⟨hfmR.le, hfR.le⟩
    exact ⟨x, hx⟩

/-- Orthonormal basis expansion in `ℂ^3` from two orthonormal vectors `x, v` and `e3 = crossC x v`. -/
private lemma parseval_three {x v : Fin 3 → ℂ}
    (hx : (star x ⬝ᵥ x).re = 1) (hv : (star v ⬝ᵥ v).re = 1) (hxv : star x ⬝ᵥ v = 0) :
    let e3 := crossC x v
    (star e3 ⬝ᵥ e3).re = 1 ∧
    ∀ w : Fin 3 → ℂ, w = (star x ⬝ᵥ w) • x + (star v ⬝ᵥ w) • v + (star e3 ⬝ᵥ w) • e3 := by
  intro e3
  obtain ⟨hxe3, hve3⟩ := complex_cross_orth x v
  have hx1 : star x ⬝ᵥ x = 1 := by rw [dot_self_real, hx, Complex.ofReal_one]
  have hv1 : star v ⬝ᵥ v = 1 := by rw [dot_self_real, hv, Complex.ofReal_one]
  have hvx : star v ⬝ᵥ x = 0 := by rw [dot_conj_symm, hxv, star_zero]
  have he3x : star e3 ⬝ᵥ x = 0 := by rw [dot_conj_symm, hxe3, star_zero]
  have he3v : star e3 ⬝ᵥ v = 0 := by rw [dot_conj_symm, hve3, star_zero]
  have he3_dot : star e3 ⬝ᵥ e3 = 1 := by
    have hLag : star e3 ⬝ᵥ e3 = (star x ⬝ᵥ x) * (star v ⬝ᵥ v) - (star x ⬝ᵥ v) * (star v ⬝ᵥ x) := by
      simp only [e3, crossC, dotProduct, Fin.sum_univ_three, Pi.star_apply, star_star, star_sub, star_mul]
      ring
    rw [hLag, hx1, hv1, hxv]; ring
  have he3_re : (star e3 ⬝ᵥ e3).re = 1 := by rw [he3_dot, Complex.one_re]
  refine ⟨he3_re, fun w => ?_⟩
  let U : Sq 3 := fun i j => match j with | 0 => x i | 1 => v i | 2 => e3 i
  have hU : Uᴴ * U = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    fin_cases j <;> fin_cases k
    · change star x ⬝ᵥ x = if (0 : Fin 3) = 0 then 1 else 0; simpa using hx1
    · change star x ⬝ᵥ v = if (0 : Fin 3) = 1 then 1 else 0; simpa using hxv
    · change star x ⬝ᵥ e3 = if (0 : Fin 3) = 2 then 1 else 0; simpa using hxe3
    · change star v ⬝ᵥ x = if (1 : Fin 3) = 0 then 1 else 0; simpa using hvx
    · change star v ⬝ᵥ v = if (1 : Fin 3) = 1 then 1 else 0; simpa using hv1
    · change star v ⬝ᵥ e3 = if (1 : Fin 3) = 2 then 1 else 0; simpa using hve3
    · change star e3 ⬝ᵥ x = if (2 : Fin 3) = 0 then 1 else 0; simpa using he3x
    · change star e3 ⬝ᵥ v = if (2 : Fin 3) = 1 then 1 else 0; simpa using he3v
    · change star e3 ⬝ᵥ e3 = if (2 : Fin 3) = 2 then 1 else 0; simpa using he3_dot
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp (mem_unitaryGroup_iff'.mpr hU)
  have hw : w = U *ᵥ (Uᴴ *ᵥ w) := by rw [mulVec_mulVec, hUU, one_mulVec]
  have hUw (j : Fin 3) : (Uᴴ *ᵥ w) j = match j with
      | 0 => star x ⬝ᵥ w | 1 => star v ⬝ᵥ w | 2 => star e3 ⬝ᵥ w := by
    fin_cases j <;> rfl
  conv_lhs => rw [hw]
  funext i
  rw [mulVec, dotProduct, Fin.sum_univ_three, hUw 0, hUw 1, hUw 2]
  simp only [dotProduct, Fin.sum_univ_three, U, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- Algebraic cancellation identity for the quadratic square-root path in `three_matrix_of_null_plane`. -/
private lemma quad_root_cancel {β0 q : ℝ} {p e0 : ℂ} (hβ : 0 < β0) (he0 : ‖e0‖ = 1)
    (hD : 0 ≤ ‖p‖ ^ 2 - β0 * q) :
    let α : ℂ := (-p + e0 * ((Real.sqrt (‖p‖ ^ 2 - β0 * q) : ℝ) : ℂ)) / (β0 : ℂ)
    ‖α‖ ^ 2 * β0 + q + 2 * (star α * p).re = 0 := by
  intro α
  let R : ℝ := Real.sqrt (‖p‖ ^ 2 - β0 * q)
  have hR2 : R ^ 2 = ‖p‖ ^ 2 - β0 * q := Real.sq_sqrt hD
  have hβ_ne : β0 ≠ 0 := hβ.ne'
  have hre_sq (a : ℂ) : (star a * a).re = ‖a‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hnum : ‖-p + e0 * (R : ℂ)‖ ^ 2 = ‖p‖ ^ 2 + R ^ 2 - 2 * R * (star e0 * p).re := by
    rw [← hre_sq, star_add, star_neg, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hc : (star p * e0).re = (star e0 * p).re := by
      have h1 : star (star e0 * p) = star p * e0 := by simp [star_mul, mul_comm]
      have h2 : (star e0 * p).re = (star p * e0).re := by
        simpa only [Complex.star_def, Complex.conj_re] using congrArg Complex.re h1
      exact h2.symm
    have h1 : (star p * p).re = ‖p‖ ^ 2 := hre_sq p
    have h2 : (star e0 * (R : ℂ) * (e0 * (R : ℂ))).re = R ^ 2 := by
      rw [show star e0 * (R : ℂ) * (e0 * (R : ℂ)) = ((R ^ 2 : ℝ) : ℂ) * (star e0 * e0) by
        push_cast; ring, Complex.re_ofReal_mul, hre_sq, he0, one_pow, mul_one]
    have h3 : (star p * (e0 * (R : ℂ))).re = R * (star e0 * p).re := by
      rw [show star p * (e0 * (R : ℂ)) = (R : ℂ) * (star p * e0) by ring,
        Complex.re_ofReal_mul, hc]
    have h4 : (star e0 * (R : ℂ) * p).re = R * (star e0 * p).re := by
      rw [show star e0 * (R : ℂ) * p = (R : ℂ) * (star e0 * p) by ring,
        Complex.re_ofReal_mul]
    have hexp : (-starRingEnd ℂ p + (R : ℂ) * starRingEnd ℂ e0) * (-p + e0 * (R : ℂ)) =
        star p * p + star e0 * (R : ℂ) * (e0 * (R : ℂ)) -
        star p * (e0 * (R : ℂ)) - star e0 * (R : ℂ) * p := by
      simp only [Complex.star_def]; ring
    rw [hexp, Complex.sub_re, Complex.sub_re, Complex.add_re, h1, h2, h3, h4]
    simp only [Complex.star_def]; ring
  have hα_sq : ‖α‖ ^ 2 * β0 = (‖p‖ ^ 2 + R ^ 2 - 2 * R * (star e0 * p).re) / β0 := by
    dsimp only [α]
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg hβ.le, hnum]
    field_simp [hβ_ne]
  have hαp : (star α * p).re = (-‖p‖ ^ 2 + R * (star e0 * p).re) / β0 := by
    dsimp only [α]
    have hst : star ((-p + e0 * (R : ℂ)) / (β0 : ℂ)) * p =
        ((β0⁻¹ : ℝ) : ℂ) * (-(star p * p) + (R : ℂ) * (star e0 * p)) := by
      rw [star_div₀, star_add, star_neg, star_mul, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_ofReal, div_eq_inv_mul, Complex.ofReal_inv]
      ring
    rw [hst, Complex.re_ofReal_mul, Complex.add_re, Complex.neg_re, hre_sq p,
      Complex.re_ofReal_mul, div_eq_inv_mul]
  rw [hα_sq, hαp, hR2]
  field_simp [hβ_ne]; ring

/-- Helper for `three_matrix_segment`: given Hermitian `H, B, C` on `ℂ^3`, unit `x, y` with
`H, B` vanishing on `x, y` and `⟨x, C x⟩ > 0 > ⟨y, C y⟩`, and a unit `v ⊥ x` such that `H`
vanishes identically on `span{x, v}`, find a unit `z` where `H, B, C` all vanish. -/
private theorem three_matrix_of_null_plane {H B C : Sq 3}
    (hH : H.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian)
    {x y v : Fin 3 → ℂ}
    (hx : (star x ⬝ᵥ x).re = 1) (hy : (star y ⬝ᵥ y).re = 1) (hv : (star v ⬝ᵥ v).re = 1)
    (hxv : star x ⬝ᵥ v = 0)
    (hHx : qform H x = 0) (hHv : qform H v = 0) (hHxv : star x ⬝ᵥ H *ᵥ v = 0)
    (hHy : qform H y = 0) (hBx : qform B x = 0) (hBy : qform B y = 0)
    (hCx : 0 < qform C x) (hCy : qform C y < 0) :
    ∃ z : Fin 3 → ℂ, (star z ⬝ᵥ z).re = 1 ∧
      qform H z = 0 ∧ qform B z = 0 ∧ qform C z = 0 := by
  have hspan_done (p q : Fin 3 → ℂ)
      (hp : (star p ⬝ᵥ p).re = 1) (hq : (star q ⬝ᵥ q).re = 1)
      (hHp : qform H p = 0) (hHq : qform H q = 0) (hHpq : star p ⬝ᵥ H *ᵥ q = 0)
      (hBp : qform B p = 0) (hBq : qform B q = 0)
      (hCp : 0 ≤ qform C p) (hCq : qform C q ≤ 0) :
      ∃ z : Fin 3 → ℂ, (star z ⬝ᵥ z).re = 1 ∧ qform H z = 0 ∧ qform B z = 0 ∧ qform C z = 0 := by
    obtain ⟨z, hz, hBz, hCz, α, β, rfl⟩ := two_matrix_segment hB hC hp hq hBp hBq hCp hCq
    refine ⟨α • p + β • q, hz, ?_, hBz, hCz⟩
    rw [qform_lincomb hH, hHp, hHq, hHpq]; simp
  let e3 : Fin 3 → ℂ := crossC x v
  obtain ⟨hxe3, hve3⟩ := complex_cross_orth x v
  obtain ⟨_, hparseval⟩ := parseval_three hx hv hxv
  have hHx_eq : H *ᵥ x = (star e3 ⬝ᵥ H *ᵥ x) • e3 := by
    have h1 : star x ⬝ᵥ H *ᵥ x = 0 := by rw [qform_real hH, hHx, Complex.ofReal_zero]
    have h2 : star v ⬝ᵥ H *ᵥ x = 0 := by rw [herm_dot_comm hH, hHxv, star_zero]
    conv_lhs => rw [hparseval (H *ᵥ x)]
    rw [h1, h2, zero_smul, zero_smul, add_zero, zero_add]
  have hHv_eq : H *ᵥ v = (star e3 ⬝ᵥ H *ᵥ v) • e3 := by
    have h1 : star v ⬝ᵥ H *ᵥ v = 0 := by rw [qform_real hH, hHv, Complex.ofReal_zero]
    conv_lhs => rw [hparseval (H *ᵥ v)]
    rw [hHxv, h1, zero_smul, zero_smul, add_zero, zero_add]
  let h1 : ℂ := star e3 ⬝ᵥ H *ᵥ x
  let h2 : ℂ := star e3 ⬝ᵥ H *ᵥ v
  by_cases hh1 : h1 = 0
  · have hHx0 : H *ᵥ x = 0 := by rw [hHx_eq, show star e3 ⬝ᵥ H *ᵥ x = h1 from rfl, hh1, zero_smul]
    have hHxy : star x ⬝ᵥ H *ᵥ y = 0 := by rw [herm_dot_mulVec hH, hHx0, star_zero, zero_dotProduct]
    exact hspan_done x y hx hy hHx hHy hHxy hBx hBy hCx.le hCy.le
  by_cases hye3 : star e3 ⬝ᵥ y = 0
  · have hHxy : star x ⬝ᵥ H *ᵥ y = 0 := by
      rw [hparseval y, hye3, zero_smul, add_zero, mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        dotProduct_add, dotProduct_smul, dotProduct_smul, hHxv,
        qform_real hH x, hHx, Complex.ofReal_zero]
      simp
    exact hspan_done x y hx hy hHx hHy hHxy hBx hBy hCx.le hCy.le
  let u0 : Fin 3 → ℂ := h2 • x - h1 • v
  have hvx : star v ⬝ᵥ x = 0 := by rw [dot_conj_symm, hxv, star_zero]
  have hv1 : star v ⬝ᵥ v = 1 := by rw [dot_self_real, hv, Complex.ofReal_one]
  have hu0_ne : u0 ≠ 0 := by
    intro h0
    have hdot := congrArg (fun w => star v ⬝ᵥ w) h0
    simp only [u0, dotProduct_sub, dotProduct_smul, hvx, hv1, smul_eq_mul, mul_zero,
      mul_one, zero_sub, dotProduct_zero, neg_eq_zero] at hdot
    exact hh1 hdot
  have hHu0 : H *ᵥ u0 = 0 := by
    rw [show u0 = h2 • x - h1 • v from rfl, mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hHx_eq, hHv_eq, smul_smul, smul_smul]
    change (h2 * h1) • e3 - (h1 * h2) • e3 = 0
    rw [mul_comm h2 h1, sub_self]
  obtain ⟨hr_pos, hu_norm⟩ := normalize_vec hu0_ne
  let r : ℝ := Real.sqrt (star u0 ⬝ᵥ u0).re
  let u : Fin 3 → ℂ := (((r⁻¹ : ℝ) : ℂ)) • u0
  have hHu : H *ᵥ u = 0 := by rw [show u = _ from rfl, Matrix.mulVec_smul, hHu0, smul_zero]
  have hHu_q : qform H u = 0 := by simp [qform, hHu]
  have hHu_dot (w : Fin 3 → ℂ) : star u ⬝ᵥ H *ᵥ w = 0 := by
    rw [herm_dot_mulVec hH, hHu, star_zero, zero_dotProduct]
  have hH_xu : star x ⬝ᵥ H *ᵥ u = 0 := by rw [hHu, dotProduct_zero]
  by_cases hBu : qform B u = 0
  · rcases le_total (qform C u) 0 with hCu | hCu
    · exact hspan_done x u hx hu_norm hHx hHu_q hH_xu hBx hBu hCx.le hCu
    · exact hspan_done u y hu_norm hy hHu_q hHy (hHu_dot y) hBu hBy hCu hCy.le
  suffices hpos_case : ∀ B' : Sq 3, B'.IsHermitian → qform B' x = 0 → qform B' y = 0 →
      0 < qform B' u →
      ∃ z : Fin 3 → ℂ, (star z ⬝ᵥ z).re = 1 ∧ qform H z = 0 ∧ qform B' z = 0 ∧ qform C z = 0 by
    rcases lt_or_gt_of_ne hBu with hneg | hpos
    · have hqneg (v' : Fin 3 → ℂ) : qform (-B) v' = -qform B v' := by
        simp [qform, Matrix.neg_mulVec]
      obtain ⟨z, hz, hHz, hBz, hCz⟩ := hpos_case (-B) hB.neg
        (by rw [hqneg, hBx, neg_zero]) (by rw [hqneg, hBy, neg_zero]) (by rw [hqneg]; linarith)
      exact ⟨z, hz, hHz, by rw [hqneg] at hBz; linarith, hCz⟩
    · exact hpos_case B hB hBx hBy hpos
  intro B' hB' hB'x hB'y hβ_pos
  let β0 : ℝ := qform B' u
  obtain ⟨ω0, hω0_norm, hω0_re⟩ := exists_unit_phase_re_zero (star x ⬝ᵥ H *ᵥ y)
  let ω : ℂ := if (ω0 * (star x ⬝ᵥ B' *ᵥ y)).re ≤ 0 then ω0 else -ω0
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]; split_ifs <;> simp [hω0_norm]
  have hω_H : (ω * (star x ⬝ᵥ H *ᵥ y)).re = 0 := by
    dsimp only [ω]; split_ifs <;> simp [hω0_re]
  have hω_B : (ω * (star x ⬝ᵥ B' *ᵥ y)).re ≤ 0 := by
    dsimp only [ω]; split_ifs with h
    · exact h
    · simp only [neg_mul, Complex.neg_re]; linarith
  let w : ℝ → Fin 3 → ℂ := fun t => ((Real.cos t : ℝ) : ℂ) • x + (((Real.sin t : ℝ) : ℂ) * ω) • y
  let p : ℝ → ℂ := fun t => star u ⬝ᵥ B' *ᵥ w t
  let q : ℝ → ℝ := fun t => qform B' (w t)
  have hq_nonpos (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) : q t ≤ 0 := by
    dsimp only [q, w]
    rw [qform_lincomb hB', hB'x, hB'y, mul_zero, mul_zero, add_zero, zero_add]
    have h1' : star ((Real.cos t : ℝ) : ℂ) * (((Real.sin t : ℝ) : ℂ) * ω) * (star x ⬝ᵥ B' *ᵥ y) =
        (((Real.cos t * Real.sin t : ℝ) : ℂ)) * (ω * (star x ⬝ᵥ B' *ᵥ y)) := by
      rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    rw [h1', Complex.re_ofReal_mul]
    have hcs : 0 ≤ Real.cos t * Real.sin t :=
      mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht1⟩)
        (Real.sin_nonneg_of_mem_Icc ⟨ht0, by linarith [Real.pi_pos]⟩)
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonneg_of_nonpos hcs hω_B)
  let s0 : ℂ := star u ⬝ᵥ B' *ᵥ x
  let e0 : ℂ := if h : s0 = 0 then 1 else s0 / ((‖s0‖ : ℝ) : ℂ)
  have he0_norm : ‖e0‖ = 1 := by
    dsimp only [e0]; split_ifs with h
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  let D : ℝ → ℝ := fun t => ‖p t‖ ^ 2 - β0 * q t
  have hD_nn (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) : 0 ≤ D t := by
    dsimp only [D]
    have hmul := mul_nonpos_of_nonneg_of_nonpos hβ_pos.le (hq_nonpos t ht0 ht1)
    linarith [sq_nonneg ‖p t‖]
  let α : ℝ → ℂ := fun t => (-p t + e0 * ((Real.sqrt (D t) : ℝ) : ℂ)) / (β0 : ℂ)
  let z : ℝ → Fin 3 → ℂ := fun t => α t • u + w t
  have hz_ne (t : ℝ) : z t ≠ 0 := by
    intro h0
    have hcs : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    have he3x : star e3 ⬝ᵥ x = 0 := by rw [dot_conj_symm, hxe3, star_zero]
    have he3v : star e3 ⬝ᵥ v = 0 := by rw [dot_conj_symm, hve3, star_zero]
    have he3u : star e3 ⬝ᵥ u = 0 := by simp [u, u0, dotProduct_smul, dotProduct_sub, he3x, he3v]
    have he3z := congrArg (fun a => star e3 ⬝ᵥ a) h0
    simp only [z, w, dotProduct_add, dotProduct_smul, he3u, he3x, smul_eq_mul, mul_zero,
      zero_add, dotProduct_zero] at he3z
    have hsin0 : Real.sin t = 0 := by
      have h1' := (mul_eq_zero.mp he3z).resolve_right hye3
      have h2' := (mul_eq_zero.mp h1').resolve_right (norm_ne_zero_iff.mp (by rw [hω_norm]; norm_num))
      exact Complex.ofReal_eq_zero.mp h2'
    have hvu : star v ⬝ᵥ u = -(((r⁻¹ : ℝ) : ℂ) * h1) := by
      simp [u, u0, dotProduct_smul, dotProduct_sub, hvx, hv1]
    have hvz := congrArg (fun a => star v ⬝ᵥ a) h0
    simp only [z, w, hsin0, Complex.ofReal_zero, zero_mul, zero_smul, add_zero,
      dotProduct_add, dotProduct_smul, hvx, smul_eq_mul, mul_zero, dotProduct_zero] at hvz
    have hvu_ne : star v ⬝ᵥ u ≠ 0 := by
      rw [hvu, neg_ne_zero]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hr_pos.ne')) hh1
    have hα0 : α t = 0 := (mul_eq_zero.mp hvz).resolve_right hvu_ne
    have hcos0 : Real.cos t = 0 := by
      have hxz := congrArg (fun a => star x ⬝ᵥ a) h0
      have hx1 : star x ⬝ᵥ x = 1 := by rw [dot_self_real, hx, Complex.ofReal_one]
      simp only [z, w, hsin0, hα0, Complex.ofReal_zero, zero_mul, zero_smul, add_zero, zero_add,
        dotProduct_smul, hx1, smul_eq_mul, mul_one, dotProduct_zero] at hxz
      exact Complex.ofReal_eq_zero.mp hxz
    rw [hcos0, hsin0] at hcs; norm_num at hcs
  have hz_H (t : ℝ) : qform H (z t) = 0 := by
    dsimp only [z]
    rw [qform_add hH, qform_smul, hHu_q, mul_zero, zero_add, star_smul, smul_dotProduct,
      hHu_dot (w t), smul_zero, Complex.zero_re, mul_zero, add_zero]
    dsimp only [w]
    rw [qform_lincomb hH, hHx, hHy, mul_zero, mul_zero, add_zero, zero_add]
    have h1' : star ((Real.cos t : ℝ) : ℂ) * (((Real.sin t : ℝ) : ℂ) * ω) * (star x ⬝ᵥ H *ᵥ y) =
        (((Real.cos t * Real.sin t : ℝ) : ℂ)) * (ω * (star x ⬝ᵥ H *ᵥ y)) := by
      rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    rw [h1', Complex.re_ofReal_mul, hω_H, mul_zero, mul_zero]
  have hz_B' (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 2) : qform B' (z t) = 0 := by
    dsimp only [z]
    rw [qform_add hB', qform_smul, star_smul, smul_dotProduct, smul_eq_mul]
    exact quad_root_cancel hβ_pos he0_norm (hD_nn t ht0 ht1)
  have hz0 : z 0 = x := by
    have hα0 : α 0 = 0 := by
      have hp0 : p 0 = s0 := by simp [p, w, s0]
      have hq0 : q 0 = 0 := by simp [q, w, hB'x]
      have hD0 : D 0 = ‖s0‖ ^ 2 := by simp [D, hp0, hq0]
      dsimp only [α]
      rw [hp0, hD0, Real.sqrt_sq (norm_nonneg s0)]
      dsimp only [e0]; split_ifs with hs
      · simp [hs]
      · have hn : ((‖s0‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hs)
        rw [div_mul_cancel₀ _ hn, neg_add_cancel, zero_div]
    simp [z, hα0, w]
  have hf_cont : Continuous (fun t => qform C (z t)) := by
    have hw_cont (i : Fin 3) : Continuous (fun t => w t i) := by
      simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    have hp_cont : Continuous p := by
      unfold p
      simp only [mulVec, dotProduct]
      refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (hw_cont j)
    have hq_cont : Continuous q := by
      unfold q qform
      simp only [mulVec, dotProduct]
      refine Complex.continuous_re.comp ?_
      refine continuous_finsetSum _ fun i _ => (hw_cont i).star.mul ?_
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (hw_cont j)
    have hα_cont : Continuous α := by
      have hD_cont : Continuous D := (hp_cont.norm.pow 2).sub (continuous_const.mul hq_cont)
      exact (hp_cont.neg.add (continuous_const.mul
        (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hD_cont)))).div_const _
    have hz_cont (i : Fin 3) : Continuous (fun t => z t i) := by
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (hα_cont.mul continuous_const).add (hw_cont i)
    unfold qform
    simp only [mulVec, dotProduct]
    refine Complex.continuous_re.comp ?_
    refine continuous_finsetSum _ fun i _ => (hz_cont i).star.mul ?_
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (hz_cont j)
  rcases le_total (qform C (z (Real.pi / 2))) 0 with hEnd | hEnd
  · have hmem : (0 : ℝ) ∈ Set.Icc (qform C (z (Real.pi / 2))) (qform C (z 0)) :=
      ⟨hEnd, by rw [hz0]; exact hCx.le⟩
    obtain ⟨t, ht_mem, ht_zero⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      hf_cont.continuousOn hmem
    dsimp only at ht_zero
    obtain ⟨_, hzn⟩ := normalize_vec (hz_ne t)
    let r' : ℝ := Real.sqrt (star (z t) ⬝ᵥ z t).re
    refine ⟨(((r'⁻¹ : ℝ) : ℂ)) • z t, hzn, ?_, ?_, ?_⟩
    · rw [qform_smul, hz_H t, mul_zero]
    · rw [qform_smul, hz_B' t ht_mem.1 ht_mem.2, mul_zero]
    · rw [qform_smul, ht_zero, mul_zero]
  · obtain ⟨_, hz1n⟩ := normalize_vec (hz_ne (Real.pi / 2))
    let r' : ℝ := Real.sqrt (star (z (Real.pi / 2)) ⬝ᵥ z (Real.pi / 2)).re
    let z1 : Fin 3 → ℂ := (((r'⁻¹ : ℝ) : ℂ)) • z (Real.pi / 2)
    have hz1_H : qform H z1 = 0 := by rw [qform_smul, hz_H, mul_zero]
    have hz1_B' : qform B' z1 = 0 := by
      rw [qform_smul, hz_B' (Real.pi / 2) (by positivity) le_rfl, mul_zero]
    have hz1_C : 0 ≤ qform C z1 := by rw [qform_smul]; exact mul_nonneg (sq_nonneg _) hEnd
    have hH_z1y : star z1 ⬝ᵥ H *ᵥ y = 0 := by
      have hwpi : w (Real.pi / 2) = ω • y := by simp [w]
      have hzpi : z (Real.pi / 2) = α (Real.pi / 2) • u + ω • y := by simp [z, hwpi]
      simp only [z1, hzpi, star_smul, star_add, smul_dotProduct, add_dotProduct,
        hHu_dot y, smul_zero, zero_add, qform_real hH y, hHy, Complex.ofReal_zero]
    obtain ⟨z', hz'n, hB'z', hCz', a, b, rfl⟩ :=
      two_matrix_segment hB' hC hz1n hy hz1_B' hB'y hz1_C hCy.le
    refine ⟨a • z1 + b • y, hz'n, ?_, hB'z', hCz'⟩
    rw [qform_lincomb hH, hz1_H, hHy, hH_z1y]; simp

/-- 3×3 Segment Lemma: for any three Hermitian `3 × 3` matrices `A, B, C` and unit `x, y`
with `⟨x, A x⟩ = ⟨y, A y⟩ = 0`, `⟨x, B x⟩ = ⟨y, B y⟩ = 0`, and `⟨x, C x⟩ ≥ 0 ≥ ⟨y, C y⟩`,
there exists a unit `z : Fin 3 → ℂ` with `⟨z, A z⟩ = ⟨z, B z⟩ = ⟨z, C z⟩ = 0`. -/
theorem three_matrix_segment {A B C : Sq 3}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian)
    {x y : Fin 3 → ℂ} (hx : (star x ⬝ᵥ x).re = 1) (hy : (star y ⬝ᵥ y).re = 1)
    (hAx : qform A x = 0) (hAy : qform A y = 0)
    (hBx : qform B x = 0) (hBy : qform B y = 0)
    (hCx : 0 ≤ qform C x) (hCy : qform C y ≤ 0) :
    ∃ z : Fin 3 → ℂ, (star z ⬝ᵥ z).re = 1 ∧
      qform A z = 0 ∧ qform B z = 0 ∧ qform C z = 0 := by
  by_cases hCx0 : qform C x = 0
  · exact ⟨x, hx, hAx, hBx, hCx0⟩
  by_cases hCy0 : qform C y = 0
  · exact ⟨y, hy, hAy, hBy, hCy0⟩
  have hCx_pos : 0 < qform C x := lt_of_le_of_ne hCx (Ne.symm hCx0)
  have hCy_neg : qform C y < 0 := lt_of_le_of_ne hCy hCy0
  let v0 : Fin 3 → ℂ := crossC x (A *ᵥ x)
  let v1 : Fin 3 → ℂ := crossC x (B *ᵥ x)
  obtain ⟨hxv0, hAxv0⟩ := complex_cross_orth x (A *ᵥ x)
  obtain ⟨hxv1, hBxv1⟩ := complex_cross_orth x (B *ᵥ x)
  have hqsub (lam : ℝ) (u : Fin 3 → ℂ) :
      qform (A - (lam : ℂ) • B) u = qform A u - lam * qform B u := by
    simp only [qform, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
  have hker_close (lam : ℝ) (h0 : (A - (lam : ℂ) • B) *ᵥ x = 0) :
      ∃ z : Fin 3 → ℂ, (star z ⬝ᵥ z).re = 1 ∧ qform A z = 0 ∧ qform B z = 0 ∧ qform C z = 0 := by
    let H := A - (lam : ℂ) • B
    have hH : H.IsHermitian := hA.sub (by
      rw [IsHermitian, conjTranspose_smul, hB.eq, Complex.star_def, Complex.conj_ofReal])
    have hHx : qform H x = 0 := by unfold qform; rw [h0, dotProduct_zero, Complex.zero_re]
    have hHy : qform H y = 0 := by rw [show H = A - (lam : ℂ) • B from rfl, hqsub, hAy, hBy]; ring
    have hHxy : star x ⬝ᵥ H *ᵥ y = 0 := by rw [herm_dot_mulVec hH, h0, star_zero, zero_dotProduct]
    obtain ⟨z, hz, hBz, hCz, α, β, rfl⟩ := two_matrix_segment hB hC hx hy hBx hBy hCx hCy
    have hHz : qform H (α • x + β • y) = 0 := by rw [qform_lincomb hH, hHx, hHy, hHxy]; simp
    refine ⟨α • x + β • y, hz, ?_, hBz, hCz⟩
    rw [show H = A - (lam : ℂ) • B from rfl, hqsub, hBz] at hHz
    linarith
  by_cases hv1 : v1 = 0
  · have hBx0 : B *ᵥ x = 0 := by
      have := (complex_cross_zero_iff hx).mp hv1
      rw [qform_real hB, hBx, Complex.ofReal_zero, zero_smul] at this
      exact this
    have hBxy : star x ⬝ᵥ B *ᵥ y = 0 := by rw [herm_dot_mulVec hB, hBx0, star_zero, zero_dotProduct]
    obtain ⟨z, hz, hAz, hCz, α, β, rfl⟩ := two_matrix_segment hA hC hx hy hAx hAy hCx hCy
    refine ⟨α • x + β • y, hz, hAz, ?_, hCz⟩
    rw [qform_lincomb hB, hBx, hBy, hBxy]; simp
  by_cases hBv1 : qform B v1 = 0
  · obtain ⟨_, hv1_norm⟩ := normalize_vec hv1
    let r : ℝ := Real.sqrt (star v1 ⬝ᵥ v1).re
    let v : Fin 3 → ℂ := (((r⁻¹ : ℝ) : ℂ)) • v1
    have hxv : star x ⬝ᵥ v = 0 := by dsimp only [v]; rw [dotProduct_smul, hxv1, smul_zero]
    have hBv : qform B v = 0 := by rw [qform_smul, hBv1, mul_zero]
    have hBxv : star x ⬝ᵥ B *ᵥ v = 0 := by
      rw [herm_dot_mulVec hB]; dsimp only [v]; rw [dotProduct_smul, hBxv1, smul_zero]
    obtain ⟨z, hz, hBz, hAz, hCz⟩ :=
      three_matrix_of_null_plane hB hA hC hx hy hv1_norm hxv hBx hBv hBxv hBy hAx hAy hCx_pos hCy_neg
    exact ⟨z, hz, hAz, hBz, hCz⟩
  let c3 : ℝ := -qform B v1
  let c2 : ℝ := qform A v1 + 2 * (star v0 ⬝ᵥ B *ᵥ v1).re
  let c1 : ℝ := -(2 * (star v0 ⬝ᵥ A *ᵥ v1).re + qform B v0)
  let c0 : ℝ := qform A v0
  obtain ⟨lam, hlam⟩ := exists_cubic_root (a := c3) (b := c2) (c := c1) (d := c0) (neg_ne_zero.mpr hBv1)
  let H : Sq 3 := A - (lam : ℂ) • B
  have hH : H.IsHermitian := hA.sub (by
    rw [IsHermitian, conjTranspose_smul, hB.eq, Complex.star_def, Complex.conj_ofReal])
  let w : Fin 3 → ℂ := v0 - (lam : ℂ) • v1
  have hw_cross : w = crossC x (H *ᵥ x) := by
    have hHx_i (j : Fin 3) : (H *ᵥ x) j = (A *ᵥ x) j - (lam : ℂ) * (B *ᵥ x) j := by
      simp [H, Matrix.sub_mulVec, Matrix.smul_mulVec]
    funext i
    fin_cases i
    · change star (x 1 * (A *ᵥ x) 2 - x 2 * (A *ᵥ x) 1) -
        (lam : ℂ) * star (x 1 * (B *ᵥ x) 2 - x 2 * (B *ᵥ x) 1) =
        star (x 1 * (H *ᵥ x) 2 - x 2 * (H *ᵥ x) 1)
      rw [hHx_i 1, hHx_i 2]; simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    · change star (x 2 * (A *ᵥ x) 0 - x 0 * (A *ᵥ x) 2) -
        (lam : ℂ) * star (x 2 * (B *ᵥ x) 0 - x 0 * (B *ᵥ x) 2) =
        star (x 2 * (H *ᵥ x) 0 - x 0 * (H *ᵥ x) 2)
      rw [hHx_i 0, hHx_i 2]; simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    · change star (x 0 * (A *ᵥ x) 1 - x 1 * (A *ᵥ x) 0) -
        (lam : ℂ) * star (x 0 * (B *ᵥ x) 1 - x 1 * (B *ᵥ x) 0) =
        star (x 0 * (H *ᵥ x) 1 - x 1 * (H *ᵥ x) 0)
      rw [hHx_i 0, hHx_i 1]; simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
  by_cases hw0 : w = 0
  · rw [hw_cross] at hw0
    have hHx_eq := (complex_cross_zero_iff hx).mp hw0
    have hHx_q : qform H x = 0 := by rw [show H = A - (lam : ℂ) • B from rfl, hqsub, hAx, hBx]; ring
    rw [qform_real hH, hHx_q, Complex.ofReal_zero, zero_smul] at hHx_eq
    exact hker_close lam hHx_eq
  have hHw : qform H w = 0 := by
    have hq_exp (M : Sq 3) (hM : M.IsHermitian) :
        qform M w = qform M v0 + lam ^ 2 * qform M v1 - 2 * lam * (star v0 ⬝ᵥ M *ᵥ v1).re := by
      have hw_lc : w = (1 : ℂ) • v0 + (-(lam : ℂ)) • v1 := by simp [w, sub_eq_add_neg]
      rw [hw_lc, qform_lincomb hM]
      simp only [norm_one, one_pow, one_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        star_one, neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
      ring
    rw [show H = A - (lam : ℂ) • B from rfl, hqsub, hq_exp A hA, hq_exp B hB]
    dsimp only [c3, c2, c1, c0] at hlam
    linarith only [hlam]
  obtain ⟨_, hwn⟩ := normalize_vec hw0
  let r : ℝ := Real.sqrt (star w ⬝ᵥ w).re
  let v : Fin 3 → ℂ := (((r⁻¹ : ℝ) : ℂ)) • w
  have hxv : star x ⬝ᵥ v = 0 := by
    dsimp only [v, w]; rw [dotProduct_smul, dotProduct_sub, dotProduct_smul, hxv0, hxv1]; simp
  have hHx : qform H x = 0 := by rw [show H = A - (lam : ℂ) • B from rfl, hqsub, hAx, hBx]; ring
  have hHy : qform H y = 0 := by rw [show H = A - (lam : ℂ) • B from rfl, hqsub, hAy, hBy]; ring
  have hHv : qform H v = 0 := by rw [qform_smul, hHw, mul_zero]
  have hHxv : star x ⬝ᵥ H *ᵥ v = 0 := by
    have h1' := (complex_cross_orth x (H *ᵥ x)).2
    rw [← hw_cross] at h1'
    rw [herm_dot_mulVec hH]; dsimp only [v]; rw [dotProduct_smul, h1', smul_zero]
  obtain ⟨z, hz, hHz, hBz, hCz⟩ :=
    three_matrix_of_null_plane hH hB hC hx hy hwn hxv hHx hHv hHxv hHy hBx hBy hCx_pos hCy_neg
  refine ⟨z, hz, ?_, hBz, hCz⟩
  rw [show H = A - (lam : ℂ) • B from rfl, hqsub, hBz] at hHz
  linarith

/-- Orthogonal basis completion in `ℝ^3` for any nonzero vector `(v1, v2, v3)`. -/
private lemma orth_frame_R3 {v1 v2 v3 : ℝ} (hv : ¬(v1 = 0 ∧ v2 = 0 ∧ v3 = 0)) :
    ∃ (a1 a2 a3 b1 b2 b3 : ℝ),
      a1 * v1 + a2 * v2 + a3 * v3 = 0 ∧
      b1 * v1 + b2 * v2 + b3 * v3 = 0 ∧
      ∀ w1 w2 w3 : ℝ,
        a1 * w1 + a2 * w2 + a3 * w3 = 0 →
        b1 * w1 + b2 * w2 + b3 * w3 = 0 →
        v1 * w1 + v2 * w2 + v3 * w3 = 0 → w1 = 0 ∧ w2 = 0 ∧ w3 = 0 := by
  by_cases hv12 : v1 = 0 ∧ v2 = 0
  · have hv3 : v3 ≠ 0 := fun h => hv ⟨hv12.1, hv12.2, h⟩
    refine ⟨1, 0, 0, 0, 1, 0, by simp [hv12.1, hv12.2], by simp [hv12.1, hv12.2], ?_⟩
    intro w1 w2 w3 ha hb hc
    have h1' : w1 = 0 := by linarith
    have h2' : w2 = 0 := by linarith
    rw [hv12.1, hv12.2, h1', h2'] at hc
    exact ⟨h1', h2', (mul_eq_zero.mp (by linarith)).resolve_left hv3⟩
  · have hv12_pos : 0 < v1 ^ 2 + v2 ^ 2 := by
      by_contra! hle
      exact hv12 ⟨by nlinarith [sq_nonneg v1, sq_nonneg v2],
        by nlinarith [sq_nonneg v1, sq_nonneg v2]⟩
    have hv_pos : 0 < v1 ^ 2 + v2 ^ 2 + v3 ^ 2 := by linarith [sq_nonneg v3]
    refine ⟨-v2, v1, 0, -v1 * v3, -v2 * v3, v1 ^ 2 + v2 ^ 2, by ring, by ring, ?_⟩
    intro w1 w2 w3 ha hb hc
    have hsq : (v1 ^ 2 + v2 ^ 2) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) * (w1 ^ 2 + w2 ^ 2 + w3 ^ 2) =
        (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) * (-v2 * w1 + v1 * w2 + 0 * w3) ^ 2 +
        (-v1 * v3 * w1 + -v2 * v3 * w2 + (v1 ^ 2 + v2 ^ 2) * w3) ^ 2 +
        (v1 ^ 2 + v2 ^ 2) * (v1 * w1 + v2 * w2 + v3 * w3) ^ 2 := by ring
    rw [ha, hb, hc] at hsq
    have hsum0 : w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = 0 := by
      have hpos : 0 < (v1 ^ 2 + v2 ^ 2) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := mul_pos hv12_pos hv_pos
      nlinarith only [hsq, hpos]
    exact ⟨by nlinarith [sq_nonneg w1, sq_nonneg w2, sq_nonneg w3],
      by nlinarith [sq_nonneg w1, sq_nonneg w2, sq_nonneg w3],
      by nlinarith [sq_nonneg w1, sq_nonneg w2, sq_nonneg w3]⟩

/-- Embed any two unit vectors `x, y ∈ ℂ^n` (`n ≥ 3`) into the first 3 columns of a unitary `Q ∈ U(n)`. -/
private lemma exists_unitary_span3 {n : ℕ} (hn : 3 ≤ n) {x y : Fin n → ℂ}
    (hx : (star x ⬝ᵥ x).re = 1) (hy : (star y ⬝ᵥ y).re = 1) :
    ∃ Q : Sq n, Q ∈ unitaryGroup (Fin n) ℂ ∧
      ∃ x3 y3 : Fin 3 → ℂ, (star x3 ⬝ᵥ x3).re = 1 ∧ (star y3 ⬝ᵥ y3).re = 1 ∧
        x = Q *ᵥ (fun i => if hi : i.val < 3 then x3 ⟨i.val, hi⟩ else 0) ∧
        y = Q *ᵥ (fun i => if hi : i.val < 3 then y3 ⟨i.val, hi⟩ else 0) := by
  have hn0 : 0 < n := by omega
  obtain ⟨Q1, hQ1u, hQ1x⟩ := exists_unitary_col ⟨0, hn0⟩ x hx
  have hQ1_star : Q1ᴴ * Q1 = 1 := mem_unitaryGroup_iff'.mp hQ1u
  have hQ1_mul : Q1 * Q1ᴴ = 1 := mem_unitaryGroup_iff.mp hQ1u
  let y1 : Fin n → ℂ := Q1ᴴ *ᵥ y
  have hy1_norm : (star y1 ⬝ᵥ y1).re = 1 := by
    have h1 := qform_conj (1 : Sq n) Q1 y1
    rw [Matrix.mul_one, hQ1_star] at h1
    have h2 : Q1 *ᵥ y1 = y := by dsimp only [y1]; rw [mulVec_mulVec, hQ1_mul, one_mulVec]
    rw [h2] at h1
    have hy' : qform 1 y = 1 := by simpa [qform] using hy
    simpa [qform] using h1.trans hy'
  let tail : Fin (n - 1) → ℂ := fun j => y1 ⟨j.val + 1, by omega⟩
  by_cases htail : tail = 0
  · let y3 : Fin 3 → ℂ := fun k => match k with | 0 => y1 ⟨0, hn0⟩ | 1 => 0 | 2 => 0
    refine ⟨Q1, hQ1u, ![1, 0, 0], y3, by simp [dotProduct, Fin.sum_univ_three], ?_, ?_, ?_⟩
    · have hy1_zero (i : Fin n) (hi : i.val ≠ 0) : y1 i = 0 := by
        have := congrFun htail ⟨i.val - 1, by omega⟩
        simpa [tail, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)] using this
      have hsum : (star y1 ⬝ᵥ y1).re = ‖y1 ⟨0, hn0⟩‖ ^ 2 := by
        rw [norm_sq_eq_dot, Finset.sum_eq_single ⟨0, hn0⟩]
        · intro i _ hi; rw [hy1_zero i (fun h => hi (Fin.ext h)), norm_zero, zero_pow (by decide)]
        · intro h; exact absurd (mem_univ _) h
      rw [hsum] at hy1_norm
      rw [norm_sq_eq_dot, Fin.sum_univ_three]
      simp only [y3, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
      exact hy1_norm
    · rw [← hQ1x]; congr 1; funext i
      by_cases hi : i.val = 0
      · have hi' : i = ⟨0, hn0⟩ := Fin.ext hi
        subst hi'; simp
      · by_cases h3 : i.val < 3
        · have : i.val = 1 ∨ i.val = 2 := by omega
          rcases this with h | h
          · simp [h, Fin.ext_iff]
          · simp [h, Fin.ext_iff]
        · simp [h3, Fin.ext_iff, hi]
    · have hy1_zero (i : Fin n) (hi : i.val ≠ 0) : y1 i = 0 := by
        have := congrFun htail ⟨i.val - 1, by omega⟩
        simpa [tail, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)] using this
      have hQ1y : y = Q1 *ᵥ y1 := by dsimp only [y1]; rw [mulVec_mulVec, hQ1_mul, one_mulVec]
      conv_lhs => rw [hQ1y]
      congr 1; funext i
      by_cases hi : i.val = 0
      · have hi' : i = ⟨0, hn0⟩ := Fin.ext hi
        subst hi'; simp [y3]
      · by_cases h3 : i.val < 3
        · have : i.val = 1 ∨ i.val = 2 := by omega
          rcases this with h | h <;> simp [h, y3, hy1_zero i hi]
        · simp [h3, hy1_zero i hi]
  · obtain ⟨ht_pos, ht_norm⟩ := normalize_vec htail
    let s : ℝ := Real.sqrt (star tail ⬝ᵥ tail).re
    let utail : Fin (n - 1) → ℂ := (((s⁻¹ : ℝ) : ℂ)) • tail
    have hn1 : 0 < n - 1 := by omega
    obtain ⟨Q2, hQ2u, hQ2c⟩ := exists_unitary_col ⟨0, hn1⟩ utail ht_norm
    let B2 : Sq n := fun i j =>
      if hi : i.val = 0 then (if j.val = 0 then 1 else 0)
      else if hj : j.val = 0 then 0
      else Q2 ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
    have hB2u : B2 ∈ unitaryGroup (Fin n) ℂ := by
      rw [mem_unitaryGroup_iff']
      have hQ2s : Q2ᴴ * Q2 = 1 := mem_unitaryGroup_iff'.mp hQ2u
      ext i j
      change (∑ k : Fin n, star (B2 k i) * B2 k j) = if i = j then 1 else 0
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · have heq : i = j := Fin.ext (by omega)
        subst heq
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single ⟨0, hn0⟩]
        · simp [B2, hi]
        · intro k _ hk; have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
          simp [B2, hk0, hi]
        · intro h; exact absurd (mem_univ _) h
      · have hne : i ≠ j := fun h => hj (by rw [← h]; exact hi)
        rw [ite_eq_right hne]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k.val = 0 <;> simp [B2, hk, hi, hj]
      · have hne : i ≠ j := fun h => hi (by rw [h]; exact hj)
        rw [ite_eq_right hne]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : k.val = 0 <;> simp [B2, hk, hi, hj]
      · have hsum_tail : (∑ k : Fin n, star (B2 k i) * B2 k j) =
            ∑ l : Fin (n - 1), star (Q2 l ⟨i.val - 1, by omega⟩) * Q2 l ⟨j.val - 1, by omega⟩ := by
          let e : Fin (n - 1) ↪ Fin n :=
            ⟨fun l => ⟨l.val + 1, by omega⟩,
              fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
          have h1 : (∑ k : Fin n, star (B2 k i) * B2 k j) =
              ∑ k ∈ Finset.univ.erase ⟨0, hn0⟩, star (B2 k i) * B2 k j := by
            rw [Finset.sum_erase_eq_sub (mem_univ _)]; simp [B2, hi, hj]
          rw [h1]
          have hmap : Finset.univ.map e = Finset.univ.erase ⟨0, hn0⟩ := by
            ext k
            simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true, e]
            constructor
            · rintro ⟨l, rfl⟩ h0; have := congrArg Fin.val h0; simp at this
            · intro hk
              have hk0 : 0 < k.val := Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
              have hklt := k.isLt
              exact ⟨⟨k.val - 1, by omega⟩, Fin.ext (show (k.val - 1) + 1 = k.val by omega)⟩
          rw [← hmap, Finset.sum_map]
          refine Finset.sum_congr rfl fun l _ => ?_
          change star (B2 ⟨l.val + 1, by omega⟩ i) * B2 ⟨l.val + 1, by omega⟩ j = _
          simp [B2, hi, hj]
        rw [hsum_tail]
        have hq := congrFun (congrFun hQ2s ⟨i.val - 1, by omega⟩) ⟨j.val - 1, by omega⟩
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hq
        rw [hq]
        by_cases hij : i = j
        · subst hij; simp
        · have hij' : (⟨i.val - 1, by omega⟩ : Fin (n - 1)) ≠ ⟨j.val - 1, by omega⟩ := by
            intro h; apply hij
            have hval := congrArg Fin.val h
            have hi0 : 0 < i.val := Nat.pos_of_ne_zero hi
            have hj0 : 0 < j.val := Nat.pos_of_ne_zero hj
            exact Fin.ext (by dsimp at hval; omega)
          simp [hij, hij']
    let Q : Sq n := Q1 * B2
    have hQu : Q ∈ unitaryGroup (Fin n) ℂ := Submonoid.mul_mem _ hQ1u hB2u
    let x3 : Fin 3 → ℂ := ![1, 0, 0]
    let y3 : Fin 3 → ℂ := fun k => match k with | 0 => y1 ⟨0, hn0⟩ | 1 => (s : ℂ) | 2 => 0
    refine ⟨Q, hQu, x3, y3, by simp [x3, dotProduct, Fin.sum_univ_three], ?_, ?_, ?_⟩
    · have hs2 : s ^ 2 = ∑ l : Fin (n - 1), ‖tail l‖ ^ 2 := by
        dsimp only [s]; rw [Real.sq_sqrt (norm_sq_nonneg tail), norm_sq_eq_dot]
      have hy1_split : (star y1 ⬝ᵥ y1).re = ‖y1 ⟨0, hn0⟩‖ ^ 2 + s ^ 2 := by
        rw [norm_sq_eq_dot, hs2, ← Finset.add_sum_erase _ _ (mem_univ (⟨0, hn0⟩ : Fin n))]
        congr 1
        let e : Fin (n - 1) ↪ Fin n :=
          ⟨fun l => ⟨l.val + 1, by omega⟩,
            fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
        have hmap : Finset.univ.map e = Finset.univ.erase ⟨0, hn0⟩ := by
          ext k
          simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true, e]
          constructor
          · rintro ⟨l, rfl⟩ h0; have := congrArg Fin.val h0; simp at this
          · intro hk
            have hk0 : 0 < k.val := Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
            have hklt := k.isLt
            exact ⟨⟨k.val - 1, by omega⟩, Fin.ext (show (k.val - 1) + 1 = k.val by omega)⟩
        rw [← hmap, Finset.sum_map]; rfl
      rw [norm_sq_eq_dot, Fin.sum_univ_three]
      simp only [y3, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
      linarith
    · have hB2_e0 : B2 *ᵥ (fun i : Fin n => if hi : i.val < 3 then x3 ⟨i.val, hi⟩ else 0) =
          Pi.single ⟨0, hn0⟩ (1 : ℂ) := by
        funext i
        rw [mulVec, dotProduct, Finset.sum_eq_single ⟨0, hn0⟩]
        · by_cases hi : i.val = 0
          · have hi' : i = ⟨0, hn0⟩ := Fin.ext hi; subst hi'; simp [B2, x3]
          · simp [B2, hi, x3, Fin.ext_iff]
        · intro j _ hj
          have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
          by_cases h3 : j.val < 3
          · have : j.val = 1 ∨ j.val = 2 := by omega
            rcases this with h | h <;> simp [h, x3]
          · simp [h3]
        · intro h; exact absurd (mem_univ _) h
      rw [show Q *ᵥ _ = Q1 *ᵥ (B2 *ᵥ _) from (mulVec_mulVec _ _ _).symm, hB2_e0, hQ1x]
    · have hB2_y3 : B2 *ᵥ (fun i : Fin n => if hi : i.val < 3 then y3 ⟨i.val, hi⟩ else 0) = y1 := by
        funext i
        have hsum : (B2 *ᵥ (fun j : Fin n => if hj : j.val < 3 then y3 ⟨j.val, hj⟩ else 0)) i =
            B2 i ⟨0, hn0⟩ * y1 ⟨0, hn0⟩ + B2 i ⟨1, by omega⟩ * (s : ℂ) := by
          rw [mulVec, dotProduct, Finset.sum_eq_add ⟨0, hn0⟩ ⟨1, by omega⟩]
          · simp [y3]
          · simp
          · rintro j _ ⟨hj0, hj1⟩
            have hne0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
            have hne1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
            by_cases h3 : j.val < 3
            · have hj2 : j.val = 2 := by omega
              simp [hj2, y3]
            · simp [h3]
          · intro h; exact absurd (mem_univ _) h
          · intro h; exact absurd (mem_univ _) h
        rw [hsum]
        by_cases hi : i.val = 0
        · have hi' : i = ⟨0, hn0⟩ := Fin.ext hi; subst hi'; simp [B2]
        · simp only [B2, hi, ↓reduceDIte]
          have h10 : ¬ ((1 : ℕ) = 0) := by decide
          simp only [h10, ↓reduceDIte, zero_mul, zero_add]
          have hcol0 := congrFun hQ2c ⟨i.val - 1, by omega⟩
          simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', mem_univ, ↓reduceIte] at hcol0
          have h0eq : (⟨1 - 1, by omega⟩ : Fin (n - 1)) = ⟨0, hn1⟩ := rfl
          rw [h0eq, hcol0]
          simp only [utail, tail, Pi.smul_apply, smul_eq_mul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
          calc (((s⁻¹ : ℝ) : ℂ) * y1 i) * (s : ℂ)
              = (((s⁻¹ * s : ℝ) : ℂ)) * y1 i := by push_cast; ring
            _ = y1 i := by rw [inv_mul_cancel₀ ht_pos.ne', Complex.ofReal_one, one_mul]
      have hQ1y : y = Q1 *ᵥ y1 := by dsimp only [y1]; rw [mulVec_mulVec, hQ1_mul, one_mulVec]
      rw [show Q *ᵥ _ = Q1 *ᵥ (B2 *ᵥ _) from (mulVec_mulVec _ _ _).symm, hB2_y3, ← hQ1y]

/-- Convexity of the joint numerical range of three Hermitian matrices on `ℂ^n` for `n ≥ 3`
(Au-Yeung & Poon 1979). -/
theorem au_yeung_poon_convex {n : ℕ} (hn : 3 ≤ n) {H1 H2 H3 : Sq n}
    (h1 : H1.IsHermitian) (h2 : H2.IsHermitian) (h3 : H3.IsHermitian)
    {x y : Fin n → ℂ} (hx : (star x ⬝ᵥ x).re = 1) (hy : (star y ⬝ᵥ y).re = 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ z : Fin n → ℂ, (star z ⬝ᵥ z).re = 1 ∧
      qform H1 z = (1 - t) * qform H1 x + t * qform H1 y ∧
      qform H2 z = (1 - t) * qform H2 x + t * qform H2 y ∧
      qform H3 z = (1 - t) * qform H3 x + t * qform H3 y := by
  let r1 := (1 - t) * qform H1 x + t * qform H1 y
  let r2 := (1 - t) * qform H2 x + t * qform H2 y
  let r3 := (1 - t) * qform H3 x + t * qform H3 y
  let v1 := qform H1 x - qform H1 y
  let v2 := qform H2 x - qform H2 y
  let v3 := qform H3 x - qform H3 y
  by_cases hv : v1 = 0 ∧ v2 = 0 ∧ v3 = 0
  · obtain ⟨hv1, hv2, hv3⟩ := hv
    have he1 : qform H1 x = qform H1 y := sub_eq_zero.mp hv1
    have he2 : qform H2 x = qform H2 y := sub_eq_zero.mp hv2
    have he3 : qform H3 x = qform H3 y := sub_eq_zero.mp hv3
    exact ⟨x, hx, by rw [he1]; ring, by rw [he2]; ring, by rw [he3]; ring⟩
  obtain ⟨a1, a2, a3, b1, b2, b3, hav, hbv, hinv⟩ := orth_frame_R3 hv
  let K1 : Sq n := H1 - (r1 : ℂ) • 1
  let K2 : Sq n := H2 - (r2 : ℂ) • 1
  let K3 : Sq n := H3 - (r3 : ℂ) • 1
  have hK_herm {H : Sq n} (hH : H.IsHermitian) (r : ℝ) : (H - (r : ℂ) • (1 : Sq n)).IsHermitian :=
    hH.sub (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal])
  have hK1 := hK_herm h1 r1
  have hK2 := hK_herm h2 r2
  have hK3 := hK_herm h3 r3
  have hqK {H : Sq n} {u : Fin n → ℂ} (hu : (star u ⬝ᵥ u).re = 1) (r : ℝ) :
      qform (H - (r : ℂ) • 1) u = qform H u - r := by
    simp only [qform, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul, hu, mul_one]
  let A' : Sq n := (a1 : ℂ) • K1 + (a2 : ℂ) • K2 + (a3 : ℂ) • K3
  let B' : Sq n := (b1 : ℂ) • K1 + (b2 : ℂ) • K2 + (b3 : ℂ) • K3
  let C' : Sq n := (v1 : ℂ) • K1 + (v2 : ℂ) • K2 + (v3 : ℂ) • K3
  have hlin_herm (p1 p2 p3 : ℝ) :
      ((p1 : ℂ) • K1 + (p2 : ℂ) • K2 + (p3 : ℂ) • K3).IsHermitian := by
    have hs {M : Sq n} (hM : M.IsHermitian) (p : ℝ) : ((p : ℂ) • M).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, hM.eq, Complex.star_def, Complex.conj_ofReal]
    exact ((hs hK1 p1).add (hs hK2 p2)).add (hs hK3 p3)
  have hq_lin (p1 p2 p3 : ℝ) (u : Fin n → ℂ) :
      qform ((p1 : ℂ) • K1 + (p2 : ℂ) • K2 + (p3 : ℂ) • K3) u =
        p1 * qform K1 u + p2 * qform K2 u + p3 * qform K3 u := by
    simp only [qform, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  obtain ⟨Q, hQu, x3, y3, hx3, hy3, hx_eq, hy_eq⟩ := exists_unitary_span3 hn hx hy
  let emb : Fin 3 → Fin n := Fin.castLE hn
  let pad : (Fin 3 → ℂ) → (Fin n → ℂ) := fun u i => if hi : i.val < 3 then u ⟨i.val, hi⟩ else 0
  have hq_sub (M : Sq n) (u : Fin 3 → ℂ) :
      qform ((Qᴴ * M * Q).submatrix emb emb) u = qform M (Q *ᵥ pad u) := by
    rw [← qform_conj M Q (pad u)]
    unfold qform
    congr 1
    simp only [dotProduct, mulVec, Pi.star_apply, submatrix_apply, emb, Fin.castLE]
    let e : Fin 3 ↪ Fin n := ⟨Fin.castLE hn, Fin.castLE_injective hn⟩
    have hpad_sum (f : Fin n → ℂ) : (∑ i : Fin n, f i * pad u i) = ∑ i : Fin 3, f (e i) * u i := by
      have h1' : (∑ i : Fin n, f i * pad u i) = ∑ i ∈ Finset.univ.map e, f i * pad u i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have hge : ¬ i.val < 3 := fun hlt => hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, mem_univ _, Fin.ext rfl⟩)
        simp [pad, hge]
      rw [h1', Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      change f (Fin.castLE hn i) * pad u (Fin.castLE hn i) = f (Fin.castLE hn i) * u i
      simp only [pad, Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta]
    have hpad_outer (g : Fin n → ℂ) : (∑ i : Fin n, star (pad u i) * g i) =
        ∑ i : Fin 3, star (u i) * g (e i) := by
      have h1' : (∑ i : Fin n, star (pad u i) * g i) = ∑ i ∈ Finset.univ.map e, star (pad u i) * g i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have hge : ¬ i.val < 3 := fun hlt => hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, mem_univ _, Fin.ext rfl⟩)
        simp [pad, hge]
      rw [h1', Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      change star (pad u (Fin.castLE hn i)) * g (Fin.castLE hn i) = star (u i) * g (Fin.castLE hn i)
      simp only [pad, Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta]
    rw [hpad_outer]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpad_sum]; rfl
  let A3 : Sq 3 := (Qᴴ * A' * Q).submatrix emb emb
  let B3 : Sq 3 := (Qᴴ * B' * Q).submatrix emb emb
  let C3 : Sq 3 := (Qᴴ * C' * Q).submatrix emb emb
  have hA3x : qform A3 x3 = 0 := by
    rw [hq_sub, ← hx_eq, hq_lin, hqK hx, hqK hx, hqK hx]
    have : a1 * (qform H1 x - r1) + a2 * (qform H2 x - r2) + a3 * (qform H3 x - r3) =
        t * (a1 * v1 + a2 * v2 + a3 * v3) := by dsimp only [r1, r2, r3, v1, v2, v3]; ring
    rw [this, hav, mul_zero]
  have hA3y : qform A3 y3 = 0 := by
    rw [hq_sub, ← hy_eq, hq_lin, hqK hy, hqK hy, hqK hy]
    have : a1 * (qform H1 y - r1) + a2 * (qform H2 y - r2) + a3 * (qform H3 y - r3) =
        -(1 - t) * (a1 * v1 + a2 * v2 + a3 * v3) := by dsimp only [r1, r2, r3, v1, v2, v3]; ring
    rw [this, hav, mul_zero]
  have hB3x : qform B3 x3 = 0 := by
    rw [hq_sub, ← hx_eq, hq_lin, hqK hx, hqK hx, hqK hx]
    have : b1 * (qform H1 x - r1) + b2 * (qform H2 x - r2) + b3 * (qform H3 x - r3) =
        t * (b1 * v1 + b2 * v2 + b3 * v3) := by dsimp only [r1, r2, r3, v1, v2, v3]; ring
    rw [this, hbv, mul_zero]
  have hB3y : qform B3 y3 = 0 := by
    rw [hq_sub, ← hy_eq, hq_lin, hqK hy, hqK hy, hqK hy]
    have : b1 * (qform H1 y - r1) + b2 * (qform H2 y - r2) + b3 * (qform H3 y - r3) =
        -(1 - t) * (b1 * v1 + b2 * v2 + b3 * v3) := by dsimp only [r1, r2, r3, v1, v2, v3]; ring
    rw [this, hbv, mul_zero]
  have hC3x : 0 ≤ qform C3 x3 := by
    rw [hq_sub, ← hx_eq, hq_lin, hqK hx, hqK hx, hqK hx]
    have : v1 * (qform H1 x - r1) + v2 * (qform H2 x - r2) + v3 * (qform H3 x - r3) =
        t * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := by dsimp only [r1, r2, r3, v1, v2, v3]; ring
    rw [this]; positivity
  have hC3y : qform C3 y3 ≤ 0 := by
    rw [hq_sub, ← hy_eq, hq_lin, hqK hy, hqK hy, hqK hy]
    have : v1 * (qform H1 y - r1) + v2 * (qform H2 y - r2) + v3 * (qform H3 y - r3) =
        -(1 - t) * (v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := by dsimp only [r1, r2, r3, v1, v2, v3]; ring
    rw [this]
    have h1t : 0 ≤ 1 - t := by linarith
    nlinarith [sq_nonneg v1, sq_nonneg v2, sq_nonneg v3]
  obtain ⟨z3, hz3, hA3z, hB3z, hC3z⟩ :=
    three_matrix_segment ((conj_herm (hlin_herm a1 a2 a3) Q).submatrix emb)
      ((conj_herm (hlin_herm b1 b2 b3) Q).submatrix emb)
      ((conj_herm (hlin_herm v1 v2 v3) Q).submatrix emb)
      hx3 hy3 hA3x hA3y hB3x hB3y hC3x hC3y
  let z : Fin n → ℂ := Q *ᵥ pad z3
  have hz_norm : (star z ⬝ᵥ z).re = 1 := by
    have := hq_sub 1 z3
    have h1' : ((Qᴴ * (1 : Sq n) * Q).submatrix emb emb) = 1 := by
      have hQ := mem_unitaryGroup_iff'.mp hQu
      change Qᴴ * Q = 1 at hQ
      rw [Matrix.mul_one, hQ]
      ext i j; simp [submatrix_apply, emb, Matrix.one_apply, Fin.ext_iff]
    rw [h1'] at this
    have hz3' : qform 1 z3 = 1 := by simpa [qform] using hz3
    simpa [qform, z] using this.symm.trans hz3'
  rw [hq_sub, hq_lin] at hA3z hB3z hC3z
  obtain ⟨hK1z, hK2z, hK3z⟩ := hinv (qform K1 z) (qform K2 z) (qform K3 z) hA3z hB3z hC3z
  rw [hqK hz_norm] at hK1z hK2z hK3z
  exact ⟨z, hz_norm, by linarith, by linarith, by linarith⟩

/-- Au-Yeung–Poon theorem: three traceless Hermitian `n × n` matrices (`n ≥ 3`) have a common
unit zero-expectation vector. -/
theorem au_yeung_poon_zero {n : ℕ} (hn : 3 ≤ n) {H1 H2 H3 : Sq n}
    (h1 : H1.IsHermitian) (h2 : H2.IsHermitian) (h3 : H3.IsHermitian)
    (ht1 : H1.trace.re = 0) (ht2 : H2.trace.re = 0) (ht3 : H3.trace.re = 0) :
    ∃ u : Fin n → ℂ, (star u ⬝ᵥ u).re = 1 ∧
      qform H1 u = 0 ∧ qform H2 u = 0 ∧ qform H3 u = 0 := by
  have hprefix : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∃ u : Fin n → ℂ, (star u ⬝ᵥ u).re = 1 ∧
        (k : ℝ) * qform H1 u = ∑ i : Fin n, (if i.val < k then (H1 i i).re else 0) ∧
        (k : ℝ) * qform H2 u = ∑ i : Fin n, (if i.val < k then (H2 i i).re else 0) ∧
        (k : ℝ) * qform H3 u = ∑ i : Fin n, (if i.val < k then (H3 i i).re else 0) := by
    intro k hk1
    induction k with
    | zero => omega
    | succ m ih =>
      intro hmn
      by_cases hm0 : m = 0
      · subst hm0
        let e0 : Fin n → ℂ := Pi.single ⟨0, by omega⟩ (1 : ℂ)
        have he0 : (star e0 ⬝ᵥ e0).re = 1 := by simp [e0, dotProduct, Pi.single_apply]
        have hqe (H : Sq n) : qform H e0 = (H ⟨0, by omega⟩ ⟨0, by omega⟩).re := by
          simp [qform, e0, mulVec, dotProduct, Pi.single_apply]
        have hsum (H : Sq n) : (∑ i : Fin n, if i.val < 1 then (H i i).re else 0) =
            (H ⟨0, by omega⟩ ⟨0, by omega⟩).re := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp
          · intro i _ hi
            have : ¬ i.val < 1 := by
              intro h; apply hi; have hv0 : i.val = 0 := by omega
              exact Fin.ext hv0
            simp [this]
          · intro h; exact absurd (mem_univ _) h
        refine ⟨e0, he0, ?_, ?_, ?_⟩ <;>
          (rw [Nat.zero_add, Nat.cast_one, one_mul, hqe, hsum])
      · obtain ⟨u, hu, hu1, hu2, hu3⟩ := ih (by omega) (by omega)
        let em : Fin n → ℂ := Pi.single ⟨m, by omega⟩ (1 : ℂ)
        have hem : (star em ⬝ᵥ em).re = 1 := by simp [em, dotProduct, Pi.single_apply]
        have hqe (H : Sq n) : qform H em = (H ⟨m, by omega⟩ ⟨m, by omega⟩).re := by
          simp [qform, em, mulVec, dotProduct, Pi.single_apply]
        let t : ℝ := 1 / ((m : ℝ) + 1)
        have ht0 : 0 ≤ t := by positivity
        have ht1' : t ≤ 1 := by
          dsimp only [t]; rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ m by positivity]
        obtain ⟨z, hz, hz1, hz2, hz3⟩ := au_yeung_poon_convex hn h1 h2 h3 hu hem ht0 ht1'
        have hstep (H : Sq n) (huH : (m : ℝ) * qform H u = ∑ i : Fin n, if i.val < m then (H i i).re else 0)
            (hzH : qform H z = (1 - t) * qform H u + t * qform H em) :
            ((m + 1 : ℕ) : ℝ) * qform H z = ∑ i : Fin n, if i.val < m + 1 then (H i i).re else 0 := by
          have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hlhs : ((m + 1 : ℕ) : ℝ) * qform H z = (m : ℝ) * qform H u + qform H em := by
            rw [hzH]; dsimp only [t]; push_cast; field_simp [hm1_pos.ne']; ring
          rw [hlhs, huH, hqe]
          have hadd : (∑ i : Fin n, if i.val < m + 1 then (H i i).re else 0) =
              (∑ i : Fin n, if i.val < m then (H i i).re else 0) +
              (∑ i : Fin n, if i = ⟨m, by omega⟩ then (H i i).re else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hlt : i.val < m
            · have hlt1 : i.val < m + 1 := by omega
              have hne : i ≠ ⟨m, by omega⟩ := fun h => by rw [h] at hlt; simp at hlt
              simp [hlt, hlt1, hne]
            · by_cases heq : i = ⟨m, by omega⟩
              · rw [heq]; simp
              · have hne_val : i.val ≠ m := fun h => heq (Fin.ext h)
                have hge : ¬ i.val < m + 1 := by omega
                simp [hlt, heq, hge]
          rw [hadd, Finset.sum_ite_eq']
          simp only [mem_univ, ↓reduceIte]
        exact ⟨z, hz, hstep H1 hu1 hz1, hstep H2 hu2 hz2, hstep H3 hu3 hz3⟩
  obtain ⟨u, hu, hu1, hu2, hu3⟩ := hprefix n (by omega) le_rfl
  have htr_eq (H : Sq n) (htH : H.trace.re = 0) :
      (∑ i : Fin n, if i.val < n then (H i i).re else 0) = 0 := by
    simpa only [Fin.is_lt, ↓reduceIte, Matrix.trace, Matrix.diag, Complex.re_sum] using htH
  rw [htr_eq H1 ht1] at hu1
  rw [htr_eq H2 ht2] at hu2
  rw [htr_eq H3 ht3] at hu3
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact ⟨u, hu, (mul_eq_zero.mp hu1).resolve_left hn_ne,
    (mul_eq_zero.mp hu2).resolve_left hn_ne, (mul_eq_zero.mp hu3).resolve_left hn_ne⟩

/-- Toeplitz–Hausdorff zero theorem in dimension 2: two traceless Hermitian `2 × 2` matrices
have a common unit zero-expectation vector. -/
theorem toeplitz_hausdorff_zero_2 {H1 H2 : Sq 2}
    (h1 : H1.IsHermitian) (h2 : H2.IsHermitian)
    (ht1 : H1.trace.re = 0) (ht2 : H2.trace.re = 0) :
    ∃ u : Fin 2 → ℂ, (star u ⬝ᵥ u).re = 1 ∧ qform H1 u = 0 ∧ qform H2 u = 0 := by
  obtain ⟨U, d, hU, hdiag⟩ := exists_cdiag_of_isHermitian h1
  let D : Sq 2 := diagonal (fun i => (d i : ℂ))
  have hU_mem : U ∈ unitaryGroup (Fin 2) ℂ := mem_unitaryGroup_iff'.mpr hU
  have hD_eq : Uᴴ * H1 * U = D := by
    change H1 = U * D * star U at hdiag
    rw [hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc,
      mem_unitaryGroup_iff'.mp hU_mem, Matrix.mul_one]
  have hd_sum : d 0 + d 1 = 0 := by
    have htr : D.trace.re = 0 := by rw [← hD_eq, trace_unitary_conj hU_mem H1]; exact ht1
    simpa [D, Matrix.trace, Fin.sum_univ_two] using htr
  let K : Sq 2 := Uᴴ * H2 * U
  have hK : K.IsHermitian := conj_herm h2 U
  have hK_tr : K.trace.re = 0 := by rw [show K = Uᴴ * H2 * U from rfl, trace_unitary_conj hU_mem H2]; exact ht2
  let s : ℝ := Real.sqrt 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let x : Fin 2 → ℂ := ![((s⁻¹ : ℝ) : ℂ), ((s⁻¹ : ℝ) : ℂ)]
  let y : Fin 2 → ℂ := ![((s⁻¹ : ℝ) : ℂ), -((s⁻¹ : ℝ) : ℂ)]
  have hx : (star x ⬝ᵥ x).re = 1 := by
    rw [norm_sq_eq_dot, Fin.sum_univ_two]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_pow, hs2]; norm_num
  have hy : (star y ⬝ᵥ y).re = 1 := by
    rw [norm_sq_eq_dot, Fin.sum_univ_two]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_pow, hs2]; norm_num
  have hDx : qform D x = 0 := by
    simp only [qform, D, x, mulVec_diagonal, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
    have : s⁻¹ * (d 0 * s⁻¹) + s⁻¹ * (d 1 * s⁻¹) = s⁻¹ ^ 2 * (d 0 + d 1) := by ring
    rw [this, hd_sum, mul_zero]
  have hDy : qform D y = 0 := by
    simp only [qform, D, y, mulVec_diagonal, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_neg, Complex.conj_ofReal,
      mul_neg, neg_mul, neg_neg, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
    have : s⁻¹ * (d 0 * s⁻¹) + s⁻¹ * (d 1 * s⁻¹) = s⁻¹ ^ 2 * (d 0 + d 1) := by ring
    rw [this, hd_sum, mul_zero]
  have hK_sum : qform K x + qform K y = 0 := by
    have hKsum : (K 0 0).re + (K 1 1).re = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using hK_tr
    have hx_val : star x ⬝ᵥ K *ᵥ x =
        ((s⁻¹ : ℝ) : ℂ) * (K 0 0 * ((s⁻¹ : ℝ) : ℂ) + K 0 1 * ((s⁻¹ : ℝ) : ℂ)) +
        ((s⁻¹ : ℝ) : ℂ) * (K 1 0 * ((s⁻¹ : ℝ) : ℂ) + K 1 1 * ((s⁻¹ : ℝ) : ℂ)) := by
      simp [x, mulVec, dotProduct, Fin.sum_univ_two]
    have hy_val : star y ⬝ᵥ K *ᵥ y =
        ((s⁻¹ : ℝ) : ℂ) * (K 0 0 * ((s⁻¹ : ℝ) : ℂ) + K 0 1 * -((s⁻¹ : ℝ) : ℂ)) +
        -((s⁻¹ : ℝ) : ℂ) * (K 1 0 * ((s⁻¹ : ℝ) : ℂ) + K 1 1 * -((s⁻¹ : ℝ) : ℂ)) := by
      simp [y, mulVec, dotProduct, Fin.sum_univ_two]
    have hsumC : star x ⬝ᵥ K *ᵥ x + star y ⬝ᵥ K *ᵥ y =
        (((2 * (s⁻¹) ^ 2 : ℝ) : ℂ)) * (K 0 0 + K 1 1) := by
      rw [hx_val, hy_val]; push_cast; ring
    change (star x ⬝ᵥ K *ᵥ x).re + (star y ⬝ᵥ K *ᵥ y).re = 0
    rw [← Complex.add_re, hsumC, Complex.re_ofReal_mul, Complex.add_re, hKsum, mul_zero]
  have hD_herm : D.IsHermitian := by rw [← hD_eq]; exact conj_herm h1 U
  have hex_z : ∃ z : Fin 2 → ℂ, (star z ⬝ᵥ z).re = 1 ∧ qform D z = 0 ∧ qform K z = 0 := by
    rcases le_total (qform K y) 0 with hKy | hKy
    · obtain ⟨z, hz, hDz, hKz, _⟩ := two_matrix_segment hD_herm hK hx hy hDx hDy (by linarith) hKy
      exact ⟨z, hz, hDz, hKz⟩
    · obtain ⟨z, hz, hDz, hKz, _⟩ := two_matrix_segment hD_herm hK hy hx hDy hDx hKy (by linarith)
      exact ⟨z, hz, hDz, hKz⟩
  obtain ⟨z, hz, hDz, hKz⟩ := hex_z
  refine ⟨U *ᵥ z, ?_, ?_, ?_⟩
  · have h1' := qform_conj (1 : Sq 2) U z
    rw [Matrix.mul_one, hU] at h1'
    have hz' : qform 1 z = 1 := by simpa [qform] using hz
    simpa [qform] using h1'.symm.trans hz'
  · rw [← qform_conj H1 U z, hD_eq]; exact hDz
  · rw [← qform_conj H2 U z]; exact hKz

/-- Inductive neutral-line unitary basis: given `n ≥ 2` and three traceless Hermitian `n × n`
matrices `H1, H2, H3`, there exists a unitary `Q ∈ U(n)` such that in the rotated basis
`H_k' = Qᴴ H_k Q`:
- `(H1' i i).re = 0` for all `i` with `2 ≤ i.val` (the `n - 2` neutral lines), and
- `(H2' i i).re = 0` and `(H3' i i).re = 0` for ALL `i : Fin n` (including `i = 0, 1`). -/
theorem exists_neutral_unitary : ∀ (n : ℕ), 2 ≤ n →
    ∀ (H1 H2 H3 : Sq n), H1.IsHermitian → H2.IsHermitian → H3.IsHermitian →
    H1.trace.re = 0 → H2.trace.re = 0 → H3.trace.re = 0 →
    ∃ Q : Sq n, Q ∈ unitaryGroup (Fin n) ℂ ∧
      (∀ i : Fin n, 2 ≤ i.val → ((Qᴴ * H1 * Q) i i).re = 0) ∧
      (∀ i : Fin n, ((Qᴴ * H2 * Q) i i).re = 0) ∧
      (∀ i : Fin n, ((Qᴴ * H3 * Q) i i).re = 0)
  | 0, hn, _, _, _, _, _, _, _, _, _ => by omega
  | 1, hn, _, _, _, _, _, _, _, _, _ => by omega
  | 2, _, H1, H2, H3, _, h2, h3, _, ht2, ht3 => by
      obtain ⟨u, hu, h2u, h3u⟩ := toeplitz_hausdorff_zero_2 h2 h3 ht2 ht3
      obtain ⟨Q, hQu, hQ0⟩ := exists_unitary_col (0 : Fin 2) u hu
      have hQ_tr (H : Sq 2) (ht : H.trace.re = 0) : ((Qᴴ * H * Q) 0 0).re + ((Qᴴ * H * Q) 1 1).re = 0 := by
        have h1 : (Qᴴ * H * Q).trace.re = 0 := by rw [trace_unitary_conj hQu H]; exact ht
        simpa [Matrix.trace, Fin.sum_univ_two] using h1
      have hQ_0 (H : Sq 2) : ((Qᴴ * H * Q) 0 0).re = qform H u := by
        rw [← hQ0, ← qform_conj H Q (Pi.single 0 1)]
        simp [qform, mulVec, dotProduct, Pi.single_apply]
      refine ⟨Q, hQu, fun i hi => by have := i.isLt; omega, ?_, ?_⟩
      · intro i
        have h0 : ((Qᴴ * H2 * Q) 0 0).re = 0 := by rw [hQ_0, h2u]
        have hs := hQ_tr H2 ht2
        fin_cases i
        · exact h0
        · change ((Qᴴ * H2 * Q) 1 1).re = 0; linarith
      · intro i
        have h0 : ((Qᴴ * H3 * Q) 0 0).re = 0 := by rw [hQ_0, h3u]
        have hs := hQ_tr H3 ht3
        fin_cases i
        · exact h0
        · change ((Qᴴ * H3 * Q) 1 1).re = 0; linarith
  | n + 3, _, H1, H2, H3, h1, h2, h3, ht1, ht2, ht3 => by
      obtain ⟨u, hu, h1u, h2u, h3u⟩ := au_yeung_poon_zero (n := n + 3) (by omega) h1 h2 h3 ht1 ht2 ht3
      let last : Fin (n + 3) := ⟨n + 2, by omega⟩
      obtain ⟨Q1, hQ1u, hQ1c⟩ := exists_unitary_col last u hu
      have hQ1_last (H : Sq (n + 3)) : ((Q1ᴴ * H * Q1) last last).re = qform H u := by
        rw [← hQ1c, ← qform_conj H Q1 (Pi.single last 1)]
        simp [qform, mulVec, dotProduct, Pi.single_apply]
      let emb : Fin (n + 2) → Fin (n + 3) := Fin.castSucc
      let K1 : Sq (n + 2) := (Q1ᴴ * H1 * Q1).submatrix emb emb
      let K2 : Sq (n + 2) := (Q1ᴴ * H2 * Q1).submatrix emb emb
      let K3 : Sq (n + 2) := (Q1ᴴ * H3 * Q1).submatrix emb emb
      have hK_tr {H : Sq (n + 3)} (htH : H.trace.re = 0) (hHu : qform H u = 0) :
          ((Q1ᴴ * H * Q1).submatrix emb emb).trace.re = 0 := by
        have htot : (Q1ᴴ * H * Q1).trace.re = 0 := by rw [trace_unitary_conj hQ1u H]; exact htH
        have hsplit : (Q1ᴴ * H * Q1).trace.re =
            ((Q1ᴴ * H * Q1).submatrix emb emb).trace.re + ((Q1ᴴ * H * Q1) last last).re := by
          simp only [Matrix.trace, Matrix.diag, Complex.re_sum, submatrix_apply, emb]
          exact Fin.sum_univ_castSucc (fun i => ((Q1ᴴ * H * Q1) i i).re)
        rw [hQ1_last, hHu, add_zero] at hsplit
        linarith
      obtain ⟨Q2, hQ2u, hQ2_1, hQ2_2, hQ2_3⟩ := exists_neutral_unitary (n + 2) (by omega) K1 K2 K3
        ((conj_herm h1 Q1).submatrix emb) ((conj_herm h2 Q1).submatrix emb)
        ((conj_herm h3 Q1).submatrix emb) (hK_tr ht1 h1u) (hK_tr ht2 h2u) (hK_tr ht3 h3u)
      let B2 : Sq (n + 3) := fun i j =>
        if hi : i.val < n + 2 then
          if hj : j.val < n + 2 then Q2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
        else if j.val < n + 2 then 0 else 1
      have hB2u : B2 ∈ unitaryGroup (Fin (n + 3)) ℂ := by
        rw [mem_unitaryGroup_iff']
        have hQ2s : Q2ᴴ * Q2 = 1 := mem_unitaryGroup_iff'.mp hQ2u
        ext i j
        change (∑ k : Fin (n + 3), star (B2 k i) * B2 k j) = if i = j then 1 else 0
        rw [Fin.sum_univ_castSucc]
        by_cases hi : i.val < n + 2 <;> by_cases hj : j.val < n + 2
        · have hterm_last : star (B2 (Fin.last (n + 2)) i) * B2 (Fin.last (n + 2)) j = 0 := by
            simp [B2, hi, hj]
          rw [hterm_last, add_zero]
          have hq := congrFun (congrFun hQ2s ⟨i.val, hi⟩) ⟨j.val, hj⟩
          simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hq
          have heq_sum : (∑ k : Fin (n + 2), star (B2 k.castSucc i) * B2 k.castSucc j) =
              ∑ k : Fin (n + 2), star (Q2 k ⟨i.val, hi⟩) * Q2 k ⟨j.val, hj⟩ :=
            Finset.sum_congr rfl fun k _ => by simp [B2, hi, hj, k.isLt]
          rw [heq_sum, hq]
          by_cases hij : i = j
          · subst hij; simp
          · have hij' : (⟨i.val, hi⟩ : Fin (n + 2)) ≠ ⟨j.val, hj⟩ := fun h =>
              hij (Fin.ext (by simpa using congrArg Fin.val h))
            simp [hij, hij']
        · have hne : i ≠ j := fun h => hj (by rw [← h]; exact hi)
          rw [ite_eq_right hne]; simp [B2, hi, hj]
        · have hne : i ≠ j := fun h => hi (by rw [h]; exact hj)
          rw [ite_eq_right hne]; simp [B2, hi, hj]
        · have hi' : i = last := Fin.ext (by have := i.isLt; dsimp only [last]; omega)
          have hj' : j = last := Fin.ext (by have := j.isLt; dsimp only [last]; omega)
          subst hi'; subst hj'; simp [B2, last]
      let Q : Sq (n + 3) := Q1 * B2
      have hQu : Q ∈ unitaryGroup (Fin (n + 3)) ℂ := Submonoid.mul_mem _ hQ1u hB2u
      have hdiag_lt (H : Sq (n + 3)) (i : Fin (n + 3)) (hi : i.val < n + 2) :
          ((Qᴴ * H * Q) i i).re = ((Q2ᴴ * (Q1ᴴ * H * Q1).submatrix emb emb * Q2) ⟨i.val, hi⟩ ⟨i.val, hi⟩).re := by
        have hcol : B2 *ᵥ Pi.single i (1 : ℂ) =
            fun k : Fin (n + 3) => if hk : k.val < n + 2 then Q2 ⟨k.val, hk⟩ ⟨i.val, hi⟩ else 0 := by
          funext k
          simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', mem_univ, ↓reduceIte, B2, hi, ↓reduceDIte]
        have h1' : ((Qᴴ * H * Q) i i).re = qform (Q1ᴴ * H * Q1) (B2 *ᵥ Pi.single i 1) := by
          rw [show Qᴴ * H * Q = B2ᴴ * (Q1ᴴ * H * Q1) * B2 by
            simp only [Q, conjTranspose_mul, Matrix.mul_assoc]]
          rw [← qform_conj (Q1ᴴ * H * Q1) B2 (Pi.single i 1)]
          simp [qform, mulVec, dotProduct, Pi.single_apply]
        have h2' : ((Q2ᴴ * (Q1ᴴ * H * Q1).submatrix emb emb * Q2) ⟨i.val, hi⟩ ⟨i.val, hi⟩).re =
            qform ((Q1ᴴ * H * Q1).submatrix emb emb) (Q2 *ᵥ Pi.single ⟨i.val, hi⟩ 1) := by
          rw [← qform_conj _ Q2 (Pi.single ⟨i.val, hi⟩ 1)]
          simp [qform, mulVec, dotProduct, Pi.single_apply]
        rw [h1', h2', hcol]
        have hcol2 : Q2 *ᵥ Pi.single ⟨i.val, hi⟩ (1 : ℂ) = fun k => Q2 k ⟨i.val, hi⟩ := by
          funext k; simp [mulVec, dotProduct, Pi.single_apply]
        rw [hcol2]
        unfold qform
        congr 1
        simp only [dotProduct, mulVec, Pi.star_apply, submatrix_apply, emb]
        rw [Fin.sum_univ_castSucc (n := n + 2)]
        have hlast0 : ¬ (Fin.last (n + 2)).val < n + 2 := by simp
        simp only [hlast0, ↓reduceDIte, star_zero, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Fin.val_castSucc, a.isLt, ↓reduceDIte, Fin.eta]
        congr 1
        rw [Fin.sum_univ_castSucc (n := n + 2)]
        simp only [hlast0, ↓reduceDIte, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Fin.val_castSucc, b.isLt, ↓reduceDIte, Fin.eta]
      have hdiag_last (H : Sq (n + 3)) : ((Qᴴ * H * Q) last last).re = qform H u := by
        have hcol : B2 *ᵥ Pi.single last (1 : ℂ) = Pi.single last (1 : ℂ) := by
          funext k
          simp only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', mem_univ, ↓reduceIte]
          by_cases hk : k.val < n + 2
          · have hne : k ≠ last := fun h => by rw [h] at hk; simp [last] at hk
            simp [B2, hk, last, hne]
          · have heq : k = last := Fin.ext (by have := k.isLt; dsimp only [last]; omega)
            subst heq; simp [B2, last]
        have h1' : ((Qᴴ * H * Q) last last).re = qform (Q1ᴴ * H * Q1) (B2 *ᵥ Pi.single last 1) := by
          rw [show Qᴴ * H * Q = B2ᴴ * (Q1ᴴ * H * Q1) * B2 by
            simp only [Q, conjTranspose_mul, Matrix.mul_assoc]]
          rw [← qform_conj (Q1ᴴ * H * Q1) B2 (Pi.single last 1)]
          simp [qform, mulVec, dotProduct, Pi.single_apply]
        rw [h1', hcol]
        simpa [qform, mulVec, dotProduct, Pi.single_apply] using hQ1_last H
      refine ⟨Q, hQu, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hlt : i.val < n + 2
        · rw [hdiag_lt H1 i hlt]; exact hQ2_1 ⟨i.val, hlt⟩ hi
        · have heq : i = last := Fin.ext (by have := i.isLt; dsimp only [last]; omega)
          subst heq; rw [hdiag_last H1, h1u]
      · intro i
        by_cases hlt : i.val < n + 2
        · rw [hdiag_lt H2 i hlt]; exact hQ2_2 ⟨i.val, hlt⟩
        · have heq : i = last := Fin.ext (by have := i.isLt; dsimp only [last]; omega)
          subst heq; rw [hdiag_last H2, h2u]
      · intro i
        by_cases hlt : i.val < n + 2
        · rw [hdiag_lt H3 i hlt]; exact hQ2_3 ⟨i.val, hlt⟩
        · have heq : i = last := Fin.ext (by have := i.isLt; dsimp only [last]; omega)
          subst heq; rw [hdiag_last H3, h3u]

/-! ## Section 3: Reduced Trace & Local Congruence Stationarity -/

/-- Reduced trace over the second tensor factor `ℂ^m`: `(TrB X)_{i,j} = ∑_k X_{(i,k),(j,k)}`. -/
noncomputable def TrB {n m : ℕ} (X : State n m) : Sq n :=
  fun i j => ∑ k : Fin m, X (i, k) (j, k)

lemma TrB_diag_re {n m : ℕ} (X : State n m) (i : Fin n) :
    (TrB X i i).re = blockTr X i := by
  simp [TrB, blockTr, piece, Matrix.trace, Complex.re_sum]

lemma trace_kron_one_mul {n m : ℕ} (B : Sq n) (X : State n m) :
    ((B ⊗ₖ (1 : Sq m)) * X).trace = (B * TrB X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    mem_univ, ↓reduceIte, TrB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

lemma trace_conj_re {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) :
    Aᴴ.trace.re = A.trace.re := by
  simp only [Matrix.trace, Matrix.diag, conjTranspose_apply, Complex.re_sum,
    Complex.star_def, Complex.conj_re]

/-- Universal local congruence stationarity: if `W` is BP with `Tr W = 1` and maximizes
`Re Tr(V * T)` over all unit-trace BP operators `V` with maximum value `R = Re Tr(W * T)`,
then `R • TrB W = TrB (W * T)`. -/
theorem stationary_TrB {n m : ℕ} {W T : State n m}
    (hw : IsProductPositive W) (hT : T.IsHermitian)
    (hwt : W.trace.re = 1)
    (hmax : ∀ V : State n m, IsProductPositive V →
      (V * T).trace.re ≤ (W * T).trace.re * V.trace.re) :
    (((W * T).trace.re : ℝ) : ℂ) • TrB W = TrB (W * T) := by
  let R : ℝ := (W * T).trace.re
  have hzero (B : Sq n) : (Bᴴ * ((R : ℂ) • TrB W - TrB (W * T))).trace.re = 0 := by
    let D : State n m := B ⊗ₖ (1 : Sq m)
    let X : State n m := Dᴴ * W + W * D
    let Y : State n m := Dᴴ * W * D
    have hlin : (R * X.trace.re - (X * T).trace.re) / 2 = 0 := by
      apply ThreeBudget.stationarity (R * Y.trace.re - (Y * T).trace.re)
      intro t
      have hbp := Budget.local_bp hw (1 + t • B)
      have hD : ((1 + t • B) ⊗ₖ (1 : Sq m)) = 1 + t • D := by
        rw [add_kronecker, one_kronecker_one, smul_kronecker]
      dsimp only at hbp
      rw [hD] at hbp
      have hid : (1 + t • D)ᴴ * W * (1 + t • D) = W + t • X + t ^ 2 • Y := by
        simp only [X, Y, conjTranspose_add, conjTranspose_one, conjTranspose_smul, star_trivial,
          add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
        module
      rw [hid] at hbp
      have hle := hmax _ hbp
      simp only [add_mul, Matrix.smul_mul, trace_add, trace_smul, Complex.add_re, Complex.real_smul,
        Complex.re_ofReal_mul, hwt] at hle
      change (W * T).trace.re + t * (X * T).trace.re + t ^ 2 * (Y * T).trace.re ≤
        R * (1 + t * X.trace.re + t ^ 2 * Y.trace.re) at hle
      dsimp only [R] at hle ⊢
      linarith only [hle]
    have hX0 : R * X.trace.re - (X * T).trace.re = 0 :=
      (div_eq_zero_iff.mp hlin).resolve_right (by norm_num)
    have hXtr : X.trace.re = 2 * (Bᴴ * TrB W).trace.re := by
      have h1 : (Dᴴ * W).trace = (Bᴴ * TrB W).trace := by
        have hDh : Dᴴ = Bᴴ ⊗ₖ (1 : Sq m) := by
          dsimp only [D]; rw [conjTranspose_kronecker, conjTranspose_one]
        rw [hDh, trace_kron_one_mul]
      have h2 : (W * D).trace.re = (Dᴴ * W).trace.re := by
        have : (W * D)ᴴ = Dᴴ * W := by rw [conjTranspose_mul, hw.1.eq]
        rw [← this, trace_conj_re]
      simp only [X, trace_add, Complex.add_re, h2, h1]; ring
    have hXT : (X * T).trace.re = 2 * (Bᴴ * TrB (W * T)).trace.re := by
      have h1 : (Dᴴ * W * T).trace = (Bᴴ * TrB (W * T)).trace := by
        have hDh : Dᴴ = Bᴴ ⊗ₖ (1 : Sq m) := by
          dsimp only [D]; rw [conjTranspose_kronecker, conjTranspose_one]
        rw [Matrix.mul_assoc, hDh, trace_kron_one_mul]
      have h2 : (W * D * T).trace.re = (Dᴴ * W * T).trace.re := by
        calc (W * D * T).trace.re = (T * W * D).trace.re := by
              rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
          _ = ((T * W * D)ᴴ).trace.re := (trace_conj_re _).symm
          _ = (Dᴴ * W * T).trace.re := by
              rw [conjTranspose_mul, conjTranspose_mul, hw.1.eq, hT.eq, Matrix.mul_assoc]
      simp only [X, add_mul, trace_add, Complex.add_re, h2, h1]; ring
    rw [Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul, smul_eq_mul,
      Complex.sub_re, Complex.re_ofReal_mul]
    rw [hXtr, hXT] at hX0
    linarith only [hX0]
  let M : Sq n := (R : ℂ) • TrB W - TrB (W * T)
  have hF2 : F2 M = 0 := by
    have h1 : (Mᴴ * M).trace.re = 0 := hzero M
    have h2 : (Mᴴ * M).trace.re = F2 M := by
      rw [← F2_adj M, ← F2_trace Mᴴ, conjTranspose_conjTranspose]
    linarith
  ext i j
  have hi := (sum_eq_zero_iff_of_nonneg fun a _ =>
    sum_nonneg fun b _ => sq_nonneg ‖M a b‖).mp hF2 i (mem_univ i)
  have hij := (sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖M i b‖).mp hi j (mem_univ j)
  have hM0 : M i j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
  exact sub_eq_zero.mp hM0

/-! ## Section 4: Block Trace-Norm Coupling Bounds (All `i, j`) -/

/-- Block trace-norm coupling bound for ALL `i, j : Fin n` (including `i = j`):
for any BP `W` and any `X : Sq m` with operator norm `Bdd 1 X`,
`|Re Tr(W_{ij} X)| ≤ √(blockTr W i * blockTr W j)`. -/
theorem piece_pair_bound {n m : ℕ} (hm : 0 < m) {W : State n m} (hw : IsProductPositive W)
    {X : Sq m} (hx : Bdd 1 X) (i j : Fin n) :
    |(piece W i j * X).trace.re| ≤ Real.sqrt (blockTr W i * blockTr W j) := by
  have hnn : 0 ≤ blockTr W i * blockTr W j := mul_nonneg (blockTr_pos hw i) (blockTr_pos hw j)
  apply abs_le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hnn]
  by_cases hij : i = j
  · subst hij
    have hpos : (piece W i i).PosSemidef := piece_pos hw i
    obtain ⟨U, d, hU, hdiag⟩ := exists_cdiag_of_isHermitian hpos.isHermitian
    let D : Sq m := diagonal (fun k => (d k : ℂ))
    have hU_mem : U ∈ unitaryGroup (Fin m) ℂ := mem_unitaryGroup_iff'.mpr hU
    have hD_eq : Uᴴ * piece W i i * U = D := by
      change piece W i i = U * D * star U at hdiag
      rw [hdiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul, Matrix.mul_assoc,
        mem_unitaryGroup_iff'.mp hU_mem, Matrix.mul_one]
    have hd_nn (k : Fin m) : 0 ≤ d k := by
      have hD_pos := hpos.conjTranspose_mul_mul_same U
      rw [hD_eq] at hD_pos
      simpa [D] using (Complex.nonneg_iff.mp (hD_pos.diag_nonneg (i := k))).1
    have htr : blockTr W i = ∑ k : Fin m, d k := by
      have h1 : (piece W i i).trace = D.trace := by
        change piece W i i = U * D * star U at hdiag
        rw [hdiag, Matrix.trace_mul_cycle, mem_unitaryGroup_iff'.mp hU_mem, Matrix.one_mul]
      have h1_re := congrArg Complex.re h1
      simpa [blockTr, D, Matrix.trace, Complex.re_sum] using h1_re
    have hval : (piece W i i * X).trace = ∑ k : Fin m, (d k : ℂ) * ((Uᴴ * X * U) k k) := by
      change piece W i i = U * D * star U at hdiag
      have htr_cyc : (piece W i i * X).trace = (D * (Uᴴ * X * U)).trace := by
        calc (piece W i i * X).trace
            = (U * (D * (Uᴴ * X))).trace := by
                rw [hdiag]; simp only [star_eq_conjTranspose, Matrix.mul_assoc]
          _ = (D * (Uᴴ * X) * U).trace := Matrix.trace_mul_comm _ _
          _ = (D * (Uᴴ * X * U)).trace := by rw [Matrix.mul_assoc]
      rw [htr_cyc]
      simp [D, Matrix.trace, Matrix.mul_apply, Matrix.diagonal]
    have hcol_norm (k : Fin m) : vn (fun r => U r k) = 1 := by
      have h1 : (Uᴴ * U) k k = 1 := by rw [hU]; simp
      have hsq : vn (fun r => U r k) ^ 2 = 1 := by
        rw [vn_sq]
        have heq : (star (fun r => U r k) ⬝ᵥ fun r => U r k) = (Uᴴ * U) k k := by
          simp [dotProduct, Matrix.mul_apply, conjTranspose_apply]
        rw [heq, h1, Complex.one_re]
      nlinarith [vn_nonneg (fun r => U r k)]
    have hterm (k : Fin m) : |((Uᴴ * X * U) k k).re| ≤ 1 := by
      have h1 : ‖(Uᴴ * X * U) k k‖ ≤ 1 := by
        rw [← entry_pair U X k k]
        simpa [hcol_norm k] using hx (fun r => U r k) (fun r => U r k)
      exact (Complex.abs_re_le_norm _).trans h1
    have habs : |(piece W i i * X).trace.re| ≤ blockTr W i := by
      rw [hval, Complex.re_sum, htr]
      calc |∑ k : Fin m, ((d k : ℂ) * (Uᴴ * X * U) k k).re|
          ≤ ∑ k : Fin m, |((d k : ℂ) * (Uᴴ * X * U) k k).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin m, d k := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Complex.re_ofReal_mul, abs_mul, abs_of_nonneg (hd_nn k)]
            exact mul_le_of_le_one_right (hd_nn k) (hterm k)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    simpa only [sq] using hsq
  · exact choi_pair hm hw hx hij

/-- Bessel inequality for two orthogonal vectors `p ⟂ q`. -/
private lemma bessel_two_orth {m : ℕ} (p q w : Fin m → ℂ) (hpq : star p ⬝ᵥ q = 0) :
    ∃ s1 s2 : ℝ, 0 ≤ s1 ∧ 0 ≤ s2 ∧ s1 ^ 2 + s2 ^ 2 ≤ vn w ^ 2 ∧
      ‖star p ⬝ᵥ w‖ ≤ vn p * s1 ∧ ‖star q ⬝ᵥ w‖ ≤ vn q * s2 := by
  let s1 : ℝ := if vn p = 0 then 0 else ‖star p ⬝ᵥ w‖ / vn p
  let s2 : ℝ := if vn q = 0 then 0 else ‖star q ⬝ᵥ w‖ / vn q
  have hs1_nn : 0 ≤ s1 := by
    dsimp only [s1]; split_ifs
    · exact le_rfl
    · exact div_nonneg (norm_nonneg _) (vn_nonneg p)
  have hs2_nn : 0 ≤ s2 := by
    dsimp only [s2]; split_ifs
    · exact le_rfl
    · exact div_nonneg (norm_nonneg _) (vn_nonneg q)
  have hcs (x : Fin m → ℂ) : ‖star x ⬝ᵥ w‖ ≤ vn x * vn w := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖x i‖) (fun i => ‖w i‖)
    have htri' : ‖star x ⬝ᵥ w‖ ≤ ∑ i : Fin m, ‖x i‖ * ‖w i‖ := by
      simpa [dotProduct, norm_mul, norm_star] using norm_sum_le Finset.univ (fun i => star (x i) * w i)
    have hsq : ‖star x ⬝ᵥ w‖ ^ 2 ≤ (vn x * vn w) ^ 2 := by
      rw [mul_pow, vn_sq, vn_sq, norm_sq_eq_dot, norm_sq_eq_dot]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri' 2).trans h
    exact le_of_sq_le_sq hsq (mul_nonneg (vn_nonneg x) (vn_nonneg w))
  have hp_b : ‖star p ⬝ᵥ w‖ ≤ vn p * s1 := by
    dsimp only [s1]; split_ifs with h0
    · have := hcs p; rw [h0, zero_mul] at this; linarith [norm_nonneg (star p ⬝ᵥ w)]
    · rw [mul_div_cancel₀ _ h0]
  have hq_b : ‖star q ⬝ᵥ w‖ ≤ vn q * s2 := by
    dsimp only [s2]; split_ifs with h0
    · have := hcs q; rw [h0, zero_mul] at this; linarith [norm_nonneg (star q ⬝ᵥ w)]
    · rw [mul_div_cancel₀ _ h0]
  have hpyth : s1 ^ 2 + s2 ^ 2 ≤ vn w ^ 2 := by
    by_cases hp0 : vn p = 0
    · have hs10 : s1 = 0 := by simp [s1, hp0]
      rw [hs10, zero_pow (by decide), zero_add]
      dsimp only [s2]; split_ifs with hq0
      · simpa using sq_nonneg (vn w)
      · rw [div_pow, div_le_iff₀ (sq_pos_of_pos ((vn_nonneg q).lt_of_ne' hq0))]
        have := pow_le_pow_left₀ (norm_nonneg _) (hcs q) 2
        rw [mul_pow] at this; linarith
    · by_cases hq0 : vn q = 0
      · have hs20 : s2 = 0 := by simp [s2, hq0]
        rw [hs20, zero_pow (by decide), add_zero]
        dsimp only [s1]; rw [ite_eq_right hp0, div_pow,
          div_le_iff₀ (sq_pos_of_pos ((vn_nonneg p).lt_of_ne' hp0))]
        have := pow_le_pow_left₀ (norm_nonneg _) (hcs p) 2
        rw [mul_pow] at this; linarith
      · let c1 : ℂ := (star p ⬝ᵥ w) / ((vn p ^ 2 : ℝ) : ℂ)
        let c2 : ℂ := (star q ⬝ᵥ w) / ((vn q ^ 2 : ℝ) : ℂ)
        let rem : Fin m → ℂ := w - c1 • p - c2 • q
        have hrem_nn : 0 ≤ (star rem ⬝ᵥ rem).re := norm_sq_nonneg rem
        have hqp : star q ⬝ᵥ p = 0 := by rw [dot_conj_symm, hpq, star_zero]
        have hpp : star p ⬝ᵥ p = ((vn p ^ 2 : ℝ) : ℂ) := by rw [dot_self_real, ← vn_sq]
        have hqq : star q ⬝ᵥ q = ((vn q ^ 2 : ℝ) : ℂ) := by rw [dot_self_real, ← vn_sq]
        have hrem_eq : (star rem ⬝ᵥ rem).re = vn w ^ 2 - s1 ^ 2 - s2 ^ 2 := by
          have h1 : star rem ⬝ᵥ rem =
              star w ⬝ᵥ w - star c1 * (star p ⬝ᵥ w) - star c2 * (star q ⬝ᵥ w) -
              c1 * star (star p ⬝ᵥ w) - c2 * star (star q ⬝ᵥ w) +
              star c1 * c1 * ((vn p ^ 2 : ℝ) : ℂ) + star c2 * c2 * ((vn q ^ 2 : ℝ) : ℂ) := by
            have hwp : star w ⬝ᵥ p = star (star p ⬝ᵥ w) := dot_conj_symm p w
            have hwq : star w ⬝ᵥ q = star (star q ⬝ᵥ w) := dot_conj_symm q w
            simp only [rem, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
              dotProduct_smul, smul_eq_mul, hpp, hqq, hpq, hqp, hwp, hwq]
            ring
          have ht1 : (star c1 * (star p ⬝ᵥ w)).re = s1 ^ 2 := by
            dsimp only [c1, s1]; rw [ite_eq_right hp0, star_div₀, Complex.star_def, Complex.conj_ofReal,
              div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_div,
              Complex.ofReal_re, div_pow]
          have ht2 : (star c2 * (star q ⬝ᵥ w)).re = s2 ^ 2 := by
            dsimp only [c2, s2]; rw [ite_eq_right hq0, star_div₀, Complex.star_def, Complex.conj_ofReal,
              div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_div,
              Complex.ofReal_re, div_pow]
          have hre_star (z : ℂ) : (star z).re = z.re := Complex.conj_re z
          have ht3 : (c1 * star (star p ⬝ᵥ w)).re = s1 ^ 2 := by
            rw [show c1 * star (star p ⬝ᵥ w) = star (star c1 * (star p ⬝ᵥ w)) by
              simp [star_mul, mul_comm], hre_star, ht1]
          have ht4 : (c2 * star (star q ⬝ᵥ w)).re = s2 ^ 2 := by
            rw [show c2 * star (star q ⬝ᵥ w) = star (star c2 * (star q ⬝ᵥ w)) by
              simp [star_mul, mul_comm], hre_star, ht2]
          have ht5 : (star c1 * c1 * ((vn p ^ 2 : ℝ) : ℂ)).re = s1 ^ 2 := by
            dsimp only [c1, s1]; rw [ite_eq_right hp0, star_div₀, Complex.star_def, Complex.conj_ofReal,
              div_mul_div_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
              ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re, div_pow]
            field_simp [hp0]
          have ht6 : (star c2 * c2 * ((vn q ^ 2 : ℝ) : ℂ)).re = s2 ^ 2 := by
            dsimp only [c2, s2]; rw [ite_eq_right hq0, star_div₀, Complex.star_def, Complex.conj_ofReal,
              div_mul_div_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
              ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re, div_pow]
            field_simp [hq0]
          rw [h1]
          simp only [Complex.add_re, Complex.sub_re, ht1, ht2, ht3, ht4, ht5, ht6, ← vn_sq]
          ring
        linarith
  exact ⟨s1, s2, hs1_nn, hs2_nn, hpyth, hp_b, hq_b⟩

/-- Operator-norm bound for a rank-2 sum `α c aᴴ + β d bᴴ` with `a ⟂ b` and `c ⟂ d`. -/
theorem orth_pair_bdd {m : ℕ} {a b c d : Fin m → ℂ}
    (hab : star a ⬝ᵥ b = 0) (hcd : star c ⬝ᵥ d = 0) (α β : ℝ) :
    Bdd (max (|α| * vn a * vn c) (|β| * vn b * vn d))
      ((α : ℂ) • vecMulVec c (star a) + (β : ℂ) • vecMulVec d (star b)) := by
  intro u v
  let M : ℝ := max (|α| * vn a * vn c) (|β| * vn b * vn d)
  have hM1 : |α| * vn a * vn c ≤ M := le_max_left _ _
  have hM2 : |β| * vn b * vn d ≤ M := le_max_right _ _
  have hM_nn : 0 ≤ M := (mul_nonneg (mul_nonneg (abs_nonneg α) (vn_nonneg a)) (vn_nonneg c)).trans hM1
  have hdot (p q : Fin m → ℂ) : star u ⬝ᵥ vecMulVec p (star q) *ᵥ v = (star u ⬝ᵥ p) * (star q ⬝ᵥ v) := by
    simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply]
    calc ∑ r, star (u r) * ∑ s, p r * star (q s) * v s
        = ∑ r, ∑ s, (star (u r) * p r) * (star (q s) * v s) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
      _ = (∑ r, star (u r) * p r) * (∑ s, star (q s) * v s) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, hdot, hdot, smul_eq_mul, smul_eq_mul]
  have htri : ‖(α : ℂ) * ((star u ⬝ᵥ c) * (star a ⬝ᵥ v)) +
      (β : ℂ) * ((star u ⬝ᵥ d) * (star b ⬝ᵥ v))‖ ≤
      |α| * ‖star u ⬝ᵥ c‖ * ‖star a ⬝ᵥ v‖ + |β| * ‖star u ⬝ᵥ d‖ * ‖star b ⬝ᵥ v‖ := by
    have h1 := norm_add_le ((α : ℂ) * ((star u ⬝ᵥ c) * (star a ⬝ᵥ v)))
      ((β : ℂ) * ((star u ⬝ᵥ d) * (star b ⬝ᵥ v)))
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith
  obtain ⟨r1, r2, hr1, hr2, hru, huc, hud⟩ := bessel_two_orth c d u hcd
  obtain ⟨t1, t2, ht1, ht2, htv, hva, hvb⟩ := bessel_two_orth a b v hab
  have hsym (x : Fin m → ℂ) : ‖star u ⬝ᵥ x‖ = ‖star x ⬝ᵥ u‖ := by
    rw [dot_conj_symm x u, norm_star]
  rw [hsym c, hsym d] at htri
  have h1 : |α| * ‖star c ⬝ᵥ u‖ * ‖star a ⬝ᵥ v‖ ≤ M * (r1 * t1) := by
    have hmul : ‖star c ⬝ᵥ u‖ * ‖star a ⬝ᵥ v‖ ≤ (vn c * r1) * (vn a * t1) :=
      mul_le_mul huc hva (norm_nonneg _) (mul_nonneg (vn_nonneg c) hr1)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (abs_nonneg α)
    have hmul3 : |α| * vn a * vn c * (r1 * t1) ≤ M * (r1 * t1) :=
      mul_le_mul_of_nonneg_right hM1 (mul_nonneg hr1 ht1)
    linarith only [hmul2, hmul3]
  have h2 : |β| * ‖star d ⬝ᵥ u‖ * ‖star b ⬝ᵥ v‖ ≤ M * (r2 * t2) := by
    have hmul : ‖star d ⬝ᵥ u‖ * ‖star b ⬝ᵥ v‖ ≤ (vn d * r2) * (vn b * t2) :=
      mul_le_mul hud hvb (norm_nonneg _) (mul_nonneg (vn_nonneg d) hr2)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (abs_nonneg β)
    have hmul3 : |β| * vn b * vn d * (r2 * t2) ≤ M * (r2 * t2) :=
      mul_le_mul_of_nonneg_right hM2 (mul_nonneg hr2 ht2)
    linarith only [hmul2, hmul3]
  have hcs_rt : r1 * t1 + r2 * t2 ≤ vn u * vn v := by
    have hsq : (r1 * t1 + r2 * t2) ^ 2 ≤ (vn u * vn v) ^ 2 := by
      have h1' : (r1 * t1 + r2 * t2) ^ 2 ≤ (r1 ^ 2 + r2 ^ 2) * (t1 ^ 2 + t2 ^ 2) := by
        nlinarith [sq_nonneg (r1 * t2 - r2 * t1)]
      have h2' : (r1 ^ 2 + r2 ^ 2) * (t1 ^ 2 + t2 ^ 2) ≤ vn u ^ 2 * vn v ^ 2 :=
        mul_le_mul hru htv (by positivity) (sq_nonneg _)
      rw [mul_pow]; linarith
    exact le_of_sq_le_sq hsq (mul_nonneg (vn_nonneg u) (vn_nonneg v))
  have hMcs := mul_le_mul_of_nonneg_left hcs_rt hM_nn
  linarith only [htri, h1, h2, hMcs]

/-- Orthogonal-pair block coupling bound (`PROOF_v13 §2`, `PROOF_v146 §1`, `PROOF_v148`):
for any BP `W`, any `i, j : Fin n`, any orthogonal pairs `a ⟂ b` and `c ⟂ d` in `ℂ^m`, and any `α, β : ℝ`:
`α Re ⟨a, W_{ij} c⟩ + β Re ⟨b, W_{ij} d⟩ ≤ √(w_i w_j) max(|α| ‖a‖ ‖c‖, |β| ‖b‖ ‖d‖)`. -/
theorem orth_coupling_bound {n m : ℕ} (hm : 0 < m) {W : State n m} (hw : IsProductPositive W)
    (i j : Fin n) {a b c d : Fin m → ℂ} (hab : star a ⬝ᵥ b = 0) (hcd : star c ⬝ᵥ d = 0)
    (α β : ℝ) :
    α * (star a ⬝ᵥ piece W i j *ᵥ c).re + β * (star b ⬝ᵥ piece W i j *ᵥ d).re ≤
      Real.sqrt (blockTr W i * blockTr W j) * max (|α| * vn a * vn c) (|β| * vn b * vn d) := by
  let M : ℝ := max (|α| * vn a * vn c) (|β| * vn b * vn d)
  let X : Sq m := (α : ℂ) • vecMulVec c (star a) + (β : ℂ) • vecMulVec d (star b)
  have htr : (piece W i j * X).trace.re =
      α * (star a ⬝ᵥ piece W i j *ᵥ c).re + β * (star b ⬝ᵥ piece W i j *ᵥ d).re := by
    have h1 (p q : Fin m → ℂ) : (piece W i j * vecMulVec p (star q)).trace = star q ⬝ᵥ piece W i j *ᵥ p := by
      rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    simp only [X, mul_add, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul, h1,
      Complex.add_re, Complex.re_ofReal_mul]
  have hbdd : Bdd M X := orth_pair_bdd hab hcd α β
  have hM_nn : 0 ≤ M := (mul_nonneg (mul_nonneg (abs_nonneg α) (vn_nonneg a)) (vn_nonneg c)).trans
    (le_max_left _ _)
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · have hX0 : X = 0 := by
      ext r s
      have h := hbdd (Pi.single r 1) (Pi.single s 1)
      rw [← hM0, zero_mul, zero_mul] at h
      have hval : star (Pi.single r (1 : ℂ)) ⬝ᵥ X *ᵥ Pi.single s (1 : ℂ) = X r s := by
        simp [mulVec, dotProduct, Pi.single_apply]
      rw [hval] at h
      exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    rw [← htr, hX0, Matrix.mul_zero, trace_zero, Complex.zero_re]
    exact mul_nonneg (Real.sqrt_nonneg _) hM_nn
  · have hbdd1 : Bdd 1 (((M⁻¹ : ℝ) : ℂ) • X) := by
      simpa only [inv_mul_cancel₀ hM_pos.ne'] using bdd_smul M⁻¹ (inv_nonneg.mpr hM_pos.le) hbdd
    have hp := (le_abs_self _).trans (piece_pair_bound hm hw hbdd1 i j)
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, htr] at hp
    have := mul_le_mul_of_nonneg_left hp hM_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul, mul_comm M] at this
    exact this

end NeutralLines
end OpenQuantumProblem15
