module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import Solution

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix Finset

namespace OpenQuantumProblem15
namespace NonVacuity

/-! ## Concrete Non-Vacuity Witnesses for All 10 Sealed Theorems (T1–T10)

This module lives strictly outside `comparator.json` and instantiates every one of the 10
flagship matrix-level theorems in `Solution.lean` on explicit, nontrivial concrete witnesses,
confirming that no hypothesis bundle is vacuous or inconsistent. -/

/-- Helper: maximally mixed state `ρ_mix = (1/4) • I` on `ℂ² ⊗ ℂ²`. -/
noncomputable def maxMix2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / 4 : ℝ) : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)

lemma maxMix2_isDensityMatrix : IsDensityMatrix maxMix2 := by
  refine ⟨Matrix.PosSemidef.one.smul (Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩), ?_⟩
  simp only [maxMix2, trace_smul, trace_one, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  norm_num

lemma maxMix2_isAbsolutelyPPT : IsAbsolutelyPPT maxMix2 := by
  intro U hU
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hconj : U * maxMix2 * star U = maxMix2 := by
    simp only [maxMix2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
  rw [hconj]
  have hpt : partialTranspose maxMix2 = maxMix2 := by
    ext ⟨i1, j1⟩ ⟨i2, j2⟩
    simp only [partialTranspose, maxMix2, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
    by_cases h1 : i1 = i2 <;> by_cases h2 : j1 = j2 <;> simp [h1, h2, eq_comm]
  unfold IsPPT
  rw [hpt]
  exact maxMix2_isDensityMatrix.1

/-- Helper: rank-2 orthogonal projector `P₂ = |0⟩⟨0| ⊗ I₂` on `ℂ² ⊗ ℂ²`. -/
def projRank2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal (fun p : Fin 2 × Fin 2 => if p.1 = 0 then (1 : ℂ) else 0)

lemma projRank2_props :
    projRank2.IsHermitian ∧ projRank2 * projRank2 = projRank2 ∧ projRank2.trace = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · ext p q; simp only [projRank2, conjTranspose_apply, diagonal_apply]
    by_cases hpq : p = q
    · subst hpq; by_cases h0 : p.1 = 0 <;> simp [h0]
    · simp [hpq, Ne.symm hpq]
  · ext p q
    simp only [projRank2, diagonal_mul_diagonal, diagonal_apply]
    by_cases hpq : p = q
    · subst hpq; by_cases h0 : p.1 = 0 <;> simp [h0]
    · simp [hpq]
  · simp only [projRank2, trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num

/-- Helper: genuine non-PSD unit-trace block-positive flip witness `W_flip = (1/2) • F₂` on `ℂ² ⊗ ℂ²`
with single strictly negative eigenvalue `-1/2` on the singlet `z_sing = (|01⟩ - |10⟩) / √2`. -/
noncomputable def flipWitness2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • flipOp 2

noncomputable def singletVec2 : Fin 2 × Fin 2 → ℂ :=
  fun p =>
    if p = (0, 1) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    else if p = (1, 0) then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    else 0

lemma flipWitness2_bp : IsProductPositive flipWitness2 := by
  refine ⟨?_, fun a b => ?_⟩
  · ext ⟨i1, j1⟩ ⟨i2, j2⟩
    simp only [flipWitness2, flipOp, conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul,
      Complex.star_def, Complex.conj_ofReal]
    by_cases h : i1 = j2 ∧ j1 = i2
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have h' : ¬ (i2 = j1 ∧ j2 = i1) := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
      simp [h, h']
  · have hquad : star (fun p : Fin 2 × Fin 2 => a p.1 * b p.2) ⬝ᵥ
        flipWitness2.mulVec (fun p => a p.1 * b p.2) =
        ((1 / 2 : ℝ) : ℂ) * (star (star a ⬝ᵥ b) * (star a ⬝ᵥ b)) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, flipWitness2, flipOp,
        Matrix.smul_apply, Pi.star_apply, smul_eq_mul, star_add, star_mul, star_star]
      simp; ring
    rw [hquad, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    positivity

lemma flipWitness2_trace : flipWitness2.trace.re = 1 := by
  have h : flipWitness2.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, flipWitness2,
      flipOp, Matrix.smul_apply, smul_eq_mul]
    simp; norm_num
  rw [h, Complex.one_re]

lemma singletVec2_norm : (star singletVec2 ⬝ᵥ singletVec2).re = 1 := by
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h : star singletVec2 ⬝ᵥ singletVec2 = 1 := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, singletVec2, Pi.star_apply]
    simp [hsq]; norm_num
  rw [h, Complex.one_re]

lemma flipWitness2_eig_singlet :
    flipWitness2.mulVec singletVec2 = (-((1 / 2 : ℝ) : ℂ)) • singletVec2 := by
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, flipWitness2, flipOp,
      singletVec2]

lemma flipWitness2_oneNeg :
    (flipWitness2 + ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec singletVec2 (star singletVec2)).PosSemidef := by
  let s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let e00 : Fin 2 × Fin 2 → ℂ := Pi.single (0, 0) 1
  let e11 : Fin 2 × Fin 2 → ℂ := Pi.single (1, 1) 1
  let sym01 : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) ∨ p = (1, 0) then s2 else 0
  have hsqc : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have heq : flipWitness2 + ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec singletVec2 (star singletVec2) =
      ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec e00 (star e00) +
      ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec e11 (star e11) +
      ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec sym01 (star sym01) := by
    ext ⟨i1, j1⟩ ⟨i2, j2⟩
    fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;>
      simp [flipWitness2, flipOp, singletVec2, e00, e11, sym01, s2, vecMulVec_apply, hsqc] <;>
      norm_num
  rw [heq]
  have h12 : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
  exact (((Matrix.posSemidef_vecMulVec_self_star e00).smul h12).add
    ((Matrix.posSemidef_vecMulVec_self_star e11).smul h12)).add
    ((Matrix.posSemidef_vecMulVec_self_star sym01).smul h12)

/-- Non-vacuity witness for **T1 (`purity_beyond_gurvits_barnum_1600x`)** on `ℂ² ⊗ ℂ²`. -/
theorem witness_T1_purity_1600x : IsAbsolutelySeparable maxMix2 := by
  refine purity_beyond_gurvits_barnum_1600x 2 2 le_rfl le_rfl maxMix2
    maxMix2_isDensityMatrix maxMix2_isAbsolutelyPPT ?_
  have htr : (maxMix2 * maxMix2).trace.re = (1 / 4 : ℝ) := by
    have h : (maxMix2 * maxMix2).trace = ((1 / 4 : ℝ) : ℂ) := by
      simp only [maxMix2, Matrix.mul_smul, Matrix.mul_one, trace_smul, trace_one,
        Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
      norm_num
    rw [h, Complex.ofReal_re]
  rw [htr]; norm_num

/-- Non-vacuity witness for **T2 (`bp_two_largest_eig_sum_all_dims`)** on `ℂ² ⊗ ℂ²` using
the genuinely non-PSD block-positive flip witness `W_flip = (1/2) • F₂` and rank-2 projector `P₂`. -/
theorem witness_T2_bp_two_largest :
    (flipWitness2 * projRank2).trace.re ≤ (1 + Real.sqrt 2) / 2 :=
  bp_two_largest_eig_sum_all_dims 2 2 le_rfl le_rfl flipWitness2 flipWitness2_bp
    flipWitness2_trace projRank2 projRank2_props.1 projRank2_props.2.1 projRank2_props.2.2

/-- Non-vacuity witness for **T3 (`two_dip_appt_as_all_dims`)** on `ℂ² ⊗ ℂ²`. -/
theorem witness_T3_two_dip_as :
    IsAbsolutelySeparable
      (((∑ _ : Fin 2 × Fin 2, (1 : ℝ) : ℝ)⁻¹ : ℂ) •
        Matrix.diagonal (fun _ : Fin 2 × Fin 2 => ((1 : ℝ) : ℂ))) := by
  have heq : (((∑ _ : Fin 2 × Fin 2, (1 : ℝ) : ℝ)⁻¹ : ℂ) •
      Matrix.diagonal (fun _ : Fin 2 × Fin 2 => ((1 : ℝ) : ℂ))) = maxMix2 := by
    ext p q
    simp only [maxMix2, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    by_cases hpq : p = q <;> simp [hpq]
  refine two_dip_appt_as_all_dims 2 2 le_rfl le_rfl 1 zero_lt_one (fun _ => (1 : ℝ))
    ⟨(0, 0), (0, 1), by simp, by norm_num, le_rfl, by norm_num, le_rfl, fun _ _ _ => rfl⟩ ?_
  rw [heq]; exact maxMix2_isAbsolutelyPPT

/-- Non-vacuity witness for **T4 (`single_neg_bp_spectral_bound_all_dims`)** on `ℂ² ⊗ ℂ²`
exercising the genuinely non-PSD branch `n_neg = 1/2 > 0`, `W_flip *ᵥ z_sing = -(1/2) • z_sing`,
at interior parameter `t = 1/2 ∈ [√2 - 1, 1]`. -/
theorem witness_T4_single_neg_spectral :
    (1 - (1 / 2 : ℝ) ^ 2) * (flipWitness2 * projRank2).trace.re +
      (2 * (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 2 - 1) * (1 / 2 : ℝ) ≤ 1 := by
  have htlo : Real.sqrt 2 - 1 ≤ (1 / 2 : ℝ) := by
    have h : Real.sqrt 2 ≤ (3 / 2 : ℝ) := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  exact single_neg_bp_spectral_bound_all_dims 2 2 le_rfl le_rfl
    flipWitness2 flipWitness2_bp flipWitness2_trace
    (1 / 2) (by norm_num) singletVec2 singletVec2_norm
    flipWitness2_oneNeg (Or.inr flipWitness2_eig_singlet)
    projRank2 projRank2_props.1 projRank2_props.2.1 projRank2_props.2.2
    (1 / 2) htlo (by norm_num)

/-- Non-vacuity witness for **T5 (`single_neg_bp_nonneg_on_appt_all_dims`)** on `ℂ² ⊗ ℂ²`
with genuinely non-PSD witness `W_flip = (1/2) • F₂` (`n_neg = 1/2 > 0`) and APPT state `maxMix2`. -/
theorem witness_T5_single_neg_appt : 0 ≤ (flipWitness2 * maxMix2).trace.re :=
  single_neg_bp_nonneg_on_appt_all_dims 2 2 le_rfl le_rfl flipWitness2 flipWitness2_bp
    ⟨1 / 2, singletVec2, by norm_num, flipWitness2_oneNeg⟩ maxMix2
    maxMix2_isDensityMatrix maxMix2_isAbsolutelyPPT

/-- Helper: orthogonal complement projector `I - |Ω_d⟩⟨Ω_d|` for `d ≥ 2`. -/
noncomputable def orthProjMaxEnt (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  1 - Matrix.vecMulVec (maxEntVec d) (star (maxEntVec d))

lemma maxEntVec_norm_sq {d : ℕ} (hd : 0 < d) : star (maxEntVec d) ⬝ᵥ maxEntVec d = 1 := by
  have hsq : (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (d : ℝ) : ℝ) : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_inv, Complex.ofReal_natCast]
  simp only [dotProduct, Fintype.sum_prod_type, maxEntVec, Pi.star_apply, apply_ite star,
    star_zero, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, ↓reduceIte,
    star_inv₀, Complex.star_def, Complex.conj_ofReal, hsq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  exact mul_inv_cancel₀ hdne

lemma orthProjMaxEnt_props {d : ℕ} (hd : 0 < d) :
    (orthProjMaxEnt d).IsHermitian ∧
    (orthProjMaxEnt d).mulVec (maxEntVec d) = 0 ∧
    (orthProjMaxEnt d).PosSemidef := by
  have hzz := maxEntVec_norm_sq hd
  have hPz_psd : (Matrix.vecMulVec (maxEntVec d) (star (maxEntVec d))).PosSemidef :=
    Matrix.posSemidef_vecMulVec_self_star (maxEntVec d)
  have hPz_id : Matrix.vecMulVec (maxEntVec d) (star (maxEntVec d)) *
      Matrix.vecMulVec (maxEntVec d) (star (maxEntVec d)) =
      Matrix.vecMulVec (maxEntVec d) (star (maxEntVec d)) := by
    ext p q; simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
    have h : ∑ r, maxEntVec d p * star (maxEntVec d r) * (maxEntVec d r * star (maxEntVec d q)) =
        (maxEntVec d p * star (maxEntVec d q)) * (star (maxEntVec d) ⬝ᵥ maxEntVec d) := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by simp only [Pi.star_apply]; ring
    rw [h, hzz, mul_one]
  have hH : (orthProjMaxEnt d).IsHermitian := isHermitian_one.sub hPz_psd.isHermitian
  have hid : orthProjMaxEnt d * orthProjMaxEnt d = orthProjMaxEnt d := by
    dsimp only [orthProjMaxEnt]; simp [sub_mul, mul_sub, hPz_id]
  refine ⟨hH, ?_, ?_⟩
  · funext p; dsimp only [orthProjMaxEnt]
    rw [Matrix.sub_mulVec, one_mulVec, Pi.sub_apply]
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Pi.zero_apply]
    have h : ∑ r, maxEntVec d p * star (maxEntVec d r) * maxEntVec d r =
        maxEntVec d p * (star (maxEntVec d) ⬝ᵥ maxEntVec d) := by
      rw [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by simp only [Pi.star_apply]; ring
    rw [h, hzz, mul_one, sub_self]
  · exact SingleNegHelpers.posSemidef_of_herm_idem hH hid

/-- Non-vacuity witness for **T6 (`conditional_purity_all_dims`)** on `ℂ² ⊗ ℂ²` with
`ψ = Ω₂`, `p = 1/2 < 1`, and nontrivial rank-3 projector `Z = I - |Ω₂⟩⟨Ω₂|`. -/
theorem witness_T6_conditional_purity_all_dims :
    (1 - (1 / 2 : ℝ) ^ 2) * (orthProjMaxEnt 2 * orthProjMaxEnt 2).trace.re ≤
      12 * ((orthProjMaxEnt 2).trace.re) ^ 2 := by
  have hprops := orthProjMaxEnt_props (by norm_num : 0 < 2)
  refine conditional_purity_all_dims 2 2 le_rfl le_rfl (maxEntVec 2)
    (by rw [maxEntVec_norm_sq (by norm_num), Complex.one_re])
    (1 / 2) (by norm_num) (by norm_num) ?_ (orthProjMaxEnt 2) hprops.1 hprops.2.1
    fun a b _ => (Complex.nonneg_iff.mp (hprops.2.2.dotProduct_mulVec_nonneg _)).1
  intro a b ha hb
  have hdot : star (fun q : Fin 2 × Fin 2 => a q.1 * b q.2) ⬝ᵥ maxEntVec 2 =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (star a ⬝ᵥ (fun i => star (b i))) := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, maxEntVec, Pi.star_apply,
      star_mul]
    simp; ring
  rw [hdot, map_mul, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by norm_num),
    ← Complex.sq_norm]
  have hcs := SingleNegHelpers.cauchy_schwarz_dot a (fun i => star (b i))
  have hb' : (star (fun i : Fin 2 => star (b i)) ⬝ᵥ (fun i : Fin 2 => star (b i))).re = 1 := by
    have : star (fun i : Fin 2 => star (b i)) ⬝ᵥ (fun i : Fin 2 => star (b i)) = star b ⬝ᵥ b := by
      simp only [dotProduct, Pi.star_apply, star_star]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this, hb]
  rw [ha, hb', one_mul] at hcs
  nlinarith only [hcs]

/-- Non-vacuity witness for **T7 (`conditional_purity_max_entangled_square`)** on `ℂ³ ⊗ ℂ³`
(`d = 3`, strengthened upper-bound constant `11/4`) with nontrivial rank-8 projector `Z = I - |Ω₃⟩⟨Ω₃|`. -/
theorem witness_T7_conditional_purity_square_d3 :
    (orthProjMaxEnt 3 * orthProjMaxEnt 3).trace.re ≤
      (((3 : ℝ) + 1) / ((3 : ℝ) - 1) + (3 : ℝ) / ((3 : ℝ) - 1) ^ 2) *
        ((orthProjMaxEnt 3).trace.re) ^ 2 := by
  have hprops := orthProjMaxEnt_props (by norm_num : 0 < 3)
  exact conditional_purity_max_entangled_square 3 le_rfl (orthProjMaxEnt 3)
    hprops.1 hprops.2.1 fun a b _ =>
      (Complex.nonneg_iff.mp (hprops.2.2.dotProduct_mulVec_nonneg _)).1

/-- Non-vacuity witness for **T8 (`bell_basis_separable_radii_3x3`)** at the extremal APPT
Bell-diagonal state `K = bellSharpState3 = (I + 2 |B_{0,0}⟩⟨B_{0,0}|) / 11` (`p_min = 1/11`). -/
theorem witness_T8_bell_radii_3x3 :
    IsSeparableCone (bellSharpState3 + 0) ∧ IsSeparable (bellSharpState3 + 0) := by
  let p : Fin 3 × Fin 3 → ℝ := fun q => if q = (0, 0) then 3 / 11 else 1 / 11
  have hKeq : bellDiagOp3 p = bellSharpState3 := by
    have hsum := Bell3.weylBellProj3_sum_eq_one
    have h1 : bellDiagOp3 p =
        ((1 / 11 : ℝ) : ℂ) • (∑ a : Fin 3, ∑ b : Fin 3, weylBellProj3 a b) +
        ((2 / 11 : ℝ) : ℂ) • weylBellProj3 0 0 := by
      unfold bellDiagOp3
      rw [Finset.smul_sum]
      simp_rw [Finset.smul_sum]
      ext x y
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_three, p]
      simp; ring
    rw [h1, hsum]; unfold bellSharpState3
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have h9 := bell_basis_radii_sharp_3x3
  have h8 := bell_basis_separable_radii_3x3 p (1 / 11) (by norm_num)
    (fun q => by dsimp only [p]; split_ifs <;> norm_num)
    (by rw [hKeq]; exact h9.1) (by rw [hKeq]; exact h9.2.1)
  rw [hKeq] at h8
  exact ⟨h8.1 0 isHermitian_zero (by simp; positivity),
    h8.2 0 isHermitian_zero (by simp) (by simp; positivity)⟩

/-- Non-vacuity witness for **T9 (`bell_basis_radii_sharp_3x3`)** exhibiting concrete perturbations
at radius `r = 1 / 20` inside both `(1/33, 1/11)` and `(1/(11√8), 1/11)`. -/
theorem witness_T9_bell_sharp_3x3 :
    (∃ E : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      E.IsHermitian ∧ (E * E).trace.re = (1 / 20 : ℝ) ^ 2 ∧
      (bellSharpState3 + E).PosSemidef ∧ ¬ IsSeparableCone (bellSharpState3 + E)) ∧
    (∃ E : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      E.IsHermitian ∧ E.trace = 0 ∧ (E * E).trace.re = (1 / 20 : ℝ) ^ 2 ∧
      IsDensityMatrix (bellSharpState3 + E) ∧ ¬ IsSeparable (bellSharpState3 + E)) := by
  have h9 := bell_basis_radii_sharp_3x3
  have hr2 : (1 / (11 * Real.sqrt 8) : ℝ) < (1 / 20 : ℝ) := by
    have hs8 : (2 : ℝ) < Real.sqrt 8 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hden : (20 : ℝ) < 11 * Real.sqrt 8 := by linarith
    exact one_div_lt_one_div_of_lt (by norm_num) hden
  exact ⟨h9.2.2.1 (1 / 20) (by norm_num) (by norm_num),
    h9.2.2.2 (1 / 20) hr2 (by norm_num)⟩

/-- Non-vacuity witness for **T10 (`cyclic_strict_ppt_obstruction_all_dims`)** at `d = 3`,
instantiating strict PPT, entanglement, the `3`-dimensional negative-definite subspace for
`cyclicTanahashiWitness 3`, and separability of a proper rank-2 local compression. -/
theorem witness_T10_cyclic_obstruction_d3 :
    let rho := cyclicObstructionState 3
    IsDensityMatrix rho ∧
    rho.PosDef ∧
    (partialTranspose rho).PosDef ∧
    ¬ IsSeparable rho ∧
    (∃ f : Fin 3 → (Fin 3 × Fin 3 → ℂ),
      LinearIndependent ℂ f ∧
      ∀ c : Fin 3 → ℂ, c ≠ 0 →
        (star (∑ i, c i • f i) ⬝ᵥ (cyclicTanahashiWitness 3).mulVec (∑ i, c i • f i)).re < 0) ∧
    IsSeparableCone
      (((Matrix.diagonal (fun i : Fin 3 => if i = 0 then (0 : ℂ) else 1)) ⊗ₖ
        (1 : Matrix (Fin 3) (Fin 3) ℂ)) * rho *
       ((Matrix.diagonal (fun i : Fin 3 => if i = 0 then (0 : ℂ) else 1)) ⊗ₖ
        (1 : Matrix (Fin 3) (Fin 3) ℂ))) := by
  have h10 := cyclic_strict_ppt_obstruction_all_dims 3 le_rfl
  dsimp only at h10 ⊢
  obtain ⟨hdm, hpd, hpt, hTbp, hTneg, hnotsep, hV, hcomp⟩ := h10
  obtain ⟨_, f, hli, hneg⟩ := hV (cyclicTanahashiWitness 3) hTbp hTneg
  let PA : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun i : Fin 3 => if i = 0 then (0 : ℂ) else 1)
  have hPAh : PA.IsHermitian := by
    ext i j; simp only [PA, conjTranspose_apply, diagonal_apply]
    by_cases hij : i = j
    · subst hij; by_cases h0 : i = 0 <;> simp [h0]
    · simp [hij, Ne.symm hij]
  have hPAid : PA * PA = PA := by
    ext i j; simp only [PA, diagonal_mul_diagonal, diagonal_apply]
    by_cases hij : i = j
    · subst hij; by_cases h0 : i = 0 <;> simp [h0]
    · simp [hij]
  have hPAtr : PA.trace.re < (3 : ℝ) := by
    have h : PA.trace = 2 := by simp [PA, trace_diagonal, Fin.sum_univ_three]; norm_num
    rw [h]; norm_num
  exact ⟨hdm, hpd, hpt, hnotsep, ⟨f, hli, hneg⟩,
    hcomp PA 1 hPAh hPAid isHermitian_one (Matrix.mul_one 1) (Or.inl hPAtr)⟩

end NonVacuity
end OpenQuantumProblem15
end
