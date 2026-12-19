module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.ConeDuality

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix

namespace OpenQuantumProblem15

namespace Bell3

theorem omega3_sq_add : omega3 ^ 2 + omega3 + 1 = 0 := by
  apply Complex.ext
  · simp [omega3, sq, Complex.mul_re]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [omega3, sq, Complex.mul_im]
    ring

theorem omega3_cube : omega3 ^ 3 = 1 := by
  have h := omega3_sq_add
  calc omega3 ^ 3 = (omega3 - 1) * (omega3 ^ 2 + omega3 + 1) + 1 := by ring
    _ = 1 := by rw [h, mul_zero, zero_add]

theorem star_omega3 : star omega3 = omega3 ^ 2 := by
  apply Complex.ext
  · simp [omega3, sq, Complex.mul_re]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  · simp [omega3, sq, Complex.mul_im]
    ring

theorem omega3_mul_star : omega3 * star omega3 = 1 := by
  rw [star_omega3, ← pow_succ', omega3_cube]

theorem star_omega3_pow (k : ℕ) : star (omega3 ^ k) = omega3 ^ (2 * k) := by
  rw [star_pow, star_omega3, ← pow_mul]

theorem omega3_pow_mod3 (k : ℕ) : omega3 ^ k = omega3 ^ (k % 3) := by
  conv_lhs => rw [← Nat.div_add_mod k 3, pow_add, pow_mul, omega3_cube, one_pow, one_mul]

theorem inv_sqrt3_mul_self :
    ((Real.sqrt 3 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹) = (3 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem inv_sqrt2_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = ((1 / 2 : ℝ) : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem star_inv_sqrt3 : star ((Real.sqrt 3 : ℂ)⁻¹) = (Real.sqrt 3 : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

theorem omega3_sum_fin3 (r : ℕ) :
    ∑ k : Fin 3, omega3 ^ (r * k.val) = if r % 3 = 0 then 3 else 0 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, pow_zero, mul_one]
  rw [omega3_pow_mod3 r, omega3_pow_mod3 (r * 2)]
  have hmod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hmod with h | h | h
  · have h2 : r * 2 % 3 = 0 := by omega
    simp [h, h2]
    ring
  · have h2 : r * 2 % 3 = 2 := by omega
    simp only [h, h2, show ¬(1 = 0) by decide, ↓reduceIte, pow_one]
    have hsum := omega3_sq_add
    linear_combination hsum
  · have h2 : r * 2 % 3 = 1 := by omega
    simp only [h, h2, show ¬(2 = 0) by decide, ↓reduceIte, pow_one]
    have hsum := omega3_sq_add
    linear_combination hsum

theorem weylBellVec3_orthonormal (a b c d : Fin 3) :
    star (weylBellVec3 a b) ⬝ᵥ weylBellVec3 c d = if (a, b) = (c, d) then 1 else 0 := by
  simp only [dotProduct, Pi.star_apply, weylBellVec3, Fintype.sum_prod_type]
  by_cases hbd : b = d
  · subst hbd
    have hinner (i : Fin 3) :
        ∑ j : Fin 3,
          star (if j.val = (i.val + b.val) % 3 then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * omega3 ^ (a.val * i.val) else 0) *
          (if j.val = (i.val + b.val) % 3 then ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * omega3 ^ (c.val * i.val) else 0) =
        (3 : ℂ)⁻¹ * omega3 ^ ((2 * a.val + c.val) * i.val) := by
      let j0 : Fin 3 := ⟨(i.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
      rw [Finset.sum_eq_single j0]
      · simp only [j0, ↓reduceIte, star_mul, star_omega3_pow, star_inv_sqrt3]
        calc omega3 ^ (2 * (a.val * i.val)) * (Real.sqrt 3 : ℂ)⁻¹ *
              ((Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ (c.val * i.val))
            = ((Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹) *
              (omega3 ^ (2 * a.val * i.val) * omega3 ^ (c.val * i.val)) := by
              rw [mul_assoc 2 a.val i.val]; ring
          _ = (3 : ℂ)⁻¹ * omega3 ^ ((2 * a.val + c.val) * i.val) := by
              rw [inv_sqrt3_mul_self, ← pow_add, ← add_mul]
      · intro j _ hj
        have hne : j.val ≠ (i.val + b.val) % 3 := fun he => hj (Fin.ext he)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ j0) h
    simp_rw [hinner, ← Finset.mul_sum, omega3_sum_fin3]
    by_cases hac : a = c
    · subst hac
      have hm : (2 * a.val + a.val) % 3 = 0 := by omega
      simp [hm]
    · have hm : (2 * a.val + c.val) % 3 ≠ 0 := by
        have ha := a.isLt; have hc := c.isLt
        intro h; apply hac; exact Fin.ext (by omega)
      simp [hm, hac]
  · rw [ite_eq_right (fun h => hbd (Prod.mk.inj h).2)]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h1 h2
    · exfalso; apply hbd; exact Fin.ext (by have := b.isLt; have := d.isLt; omega)
    · simp
    · simp
    · simp

theorem weylBellProj3_posSemidef (a b : Fin 3) : (weylBellProj3 a b).PosSemidef :=
  posSemidef_vecMulVec_self_star (weylBellVec3 a b)

theorem weylBellProj3_trace (a b : Fin 3) : (weylBellProj3 a b).trace = 1 := by
  rw [weylBellProj3, trace_vecMulVec, dotProduct_comm, weylBellVec3_orthonormal]
  simp

theorem weylBellProj3_mul (a b c d : Fin 3) :
    weylBellProj3 a b * weylBellProj3 c d = if (a, b) = (c, d) then weylBellProj3 a b else 0 := by
  ext p q
  simp only [weylBellProj3, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
  have h : ∑ r, weylBellVec3 a b p * star (weylBellVec3 a b r) *
      (weylBellVec3 c d r * star (weylBellVec3 c d q)) =
      weylBellVec3 a b p * (star (weylBellVec3 a b) ⬝ᵥ weylBellVec3 c d) *
      star (weylBellVec3 c d q) := by
    simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h, weylBellVec3_orthonormal]
  split_ifs with he
  · cases he; simp [vecMulVec_apply]
  · simp

theorem weylBellProj3_sum_eq_one :
    ∑ a : Fin 3, ∑ b : Fin 3, weylBellProj3 a b = 1 := by
  ext ⟨i1, j1⟩ ⟨i2, j2⟩
  simp only [Matrix.sum_apply, weylBellProj3, vecMulVec_apply, Pi.star_apply, weylBellVec3,
    Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_comm]
  let b1 : Fin 3 := ⟨(j1.val + 3 - i1.val) % 3, Nat.mod_lt _ (by decide)⟩
  have hb1 : ∀ b : Fin 3, j1.val = (i1.val + b.val) % 3 ↔ b = b1 := fun b => by
    have hi1 := i1.isLt; have hj1 := j1.isLt; have hb := b.isLt
    constructor
    · intro h; exact Fin.ext (by dsimp [b1]; omega)
    · intro h; subst h; dsimp [b1]; omega
  rw [Finset.sum_eq_single b1]
  · simp only [(hb1 b1).mpr rfl, ↓reduceIte]
    by_cases h2 : j2.val = (i2.val + b1.val) % 3
    · simp only [h2, ↓reduceIte]
      have hterm (a : Fin 3) :
          ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * omega3 ^ (a.val * i1.val) *
            star (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * omega3 ^ (a.val * i2.val)) =
          (3 : ℂ)⁻¹ * omega3 ^ ((i1.val + 2 * i2.val) * a.val) := by
        simp only [star_mul, star_omega3_pow, star_inv_sqrt3]
        calc (Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ (a.val * i1.val) *
              (omega3 ^ (2 * (a.val * i2.val)) * (Real.sqrt 3 : ℂ)⁻¹)
            = ((Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹) *
              (omega3 ^ (i1.val * a.val) * omega3 ^ (2 * i2.val * a.val)) := by
              rw [mul_comm a.val i1.val, show 2 * (a.val * i2.val) = 2 * i2.val * a.val by ring]
              ring
          _ = (3 : ℂ)⁻¹ * omega3 ^ ((i1.val + 2 * i2.val) * a.val) := by
              rw [inv_sqrt3_mul_self, ← pow_add, ← add_mul]
      simp_rw [hterm, ← Finset.mul_sum, omega3_sum_fin3]
      by_cases hi : i1 = i2
      · subst hi
        have hj : j1 = j2 := Fin.ext (by
          have := i1.isLt; have := j1.isLt; have := j2.isLt; dsimp [b1] at h2; omega)
        have hm : (i1.val + 2 * i1.val) % 3 = 0 := by omega
        simp [hm, hj]
      · have hm : (i1.val + 2 * i2.val) % 3 ≠ 0 := by
          have := i1.isLt; have := i2.isLt
          intro h; apply hi; exact Fin.ext (by omega)
        simp [hm, hi]
    · have hne : ¬ (i1 = i2 ∧ j1 = j2) := by
        rintro ⟨rfl, rfl⟩
        exact h2 ((hb1 b1).mpr rfl)
      simp [h2, hne]
  · intro b _ hb
    have h1 : j1.val ≠ (i1.val + b.val) % 3 := fun h => hb ((hb1 b).mp h)
    simp [h1]
  · intro h; exact absurd (Finset.mem_univ b1) h

/-- The sharpness state `K = (I + 2 |B_{0,0}⟩⟨B_{0,0}|) / 11` is a density matrix. -/
theorem bellSharpState3_isDensityMatrix : IsDensityMatrix bellSharpState3 := by
  refine ⟨?_, ?_⟩
  · unfold bellSharpState3
    refine (Matrix.PosSemidef.one.add
      ((weylBellProj3_posSemidef 0 0).smul (by norm_num : (0 : ℂ) ≤ 2))).smul ?_
    exact_mod_cast (show (0 : ℝ) ≤ 1 / 11 by norm_num)
  · unfold bellSharpState3
    rw [trace_smul, trace_add, trace_one, trace_smul, weylBellProj3_trace]
    simp [Fintype.card_prod]
    norm_num

/-- `bellSharpState3` is APPT. -/
theorem bellSharpState3_isAbsolutelyPPT : IsAbsolutelyPPT bellSharpState3 := by
  intro U hU
  have hU1 : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have hconj : U * bellSharpState3 * star U =
      ((1 / 11 : ℝ) : ℂ) •
        (1 + (2 : ℂ) • vecMulVec (U.mulVec (weylBellVec3 0 0))
          (star (U.mulVec (weylBellVec3 0 0)))) := by
    unfold bellSharpState3
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, Matrix.mul_one, hU1,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    congr 1
    rw [weylBellProj3]
    ext p q
    simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Pi.star_apply,
      star_sum, star_mul, Finset.mul_sum, Finset.sum_mul, Matrix.star_apply]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have hunit : (star (U.mulVec (weylBellVec3 0 0)) ⬝ᵥ U.mulVec (weylBellVec3 0 0)).re = 1 := by
    have hUU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
    rw [GurvitsBarnum.Contr.quad_conjTranspose_mul, hUU, one_mulVec, weylBellVec3_orthonormal]
    simp
  unfold IsPPT
  rw [hconj]
  have hpt : partialTranspose
      (((1 / 11 : ℝ) : ℂ) •
        (1 + (2 : ℂ) • vecMulVec (U.mulVec (weylBellVec3 0 0))
          (star (U.mulVec (weylBellVec3 0 0))))) =
      ((1 / 11 : ℝ) : ℂ) •
        (1 + (2 : ℂ) • partialTranspose
          (vecMulVec (U.mulVec (weylBellVec3 0 0)) (star (U.mulVec (weylBellVec3 0 0))))) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [partialTranspose, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
      Prod.mk.injEq, smul_eq_mul]
    by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2, eq_comm]
  rw [hpt]
  exact (ConeDuality.posSemidef_one_add_two_pt_rankOne _ hunit).smul
    (by exact_mod_cast (show (0 : ℝ) ≤ 1 / 11 by norm_num))

/-- Internal sharpness witness vector `φ = (|01⟩ - |10⟩) / √2` on `ℂ^3 ⊗ ℂ^3`. -/
noncomputable def phi01 : Fin 3 × Fin 3 → ℂ :=
  fun p =>
    if p = (0, 1) then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    else if p = (1, 0) then -((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
    else 0

/-- Internal witness `W = (|φ⟩⟨φ|)^Γ` (block-positive, trace 1, Frobenius norm 1). -/
noncomputable def witnessW : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  partialTranspose (vecMulVec phi01 (star phi01))

theorem witnessW_bp : IsProductPositive witnessW :=
  ConeDuality.partialTranspose_rankOne_bp phi01

theorem witnessW_entries (p q : Fin 3 × Fin 3) :
    witnessW p q =
      if (p = (0, 1) ∧ q = (0, 1)) ∨ (p = (1, 0) ∧ q = (1, 0)) then ((1 / 2 : ℝ) : ℂ)
      else if (p = (0, 0) ∧ q = (1, 1)) ∨ (p = (1, 1) ∧ q = (0, 0)) then -((1 / 2 : ℝ) : ℂ)
      else 0 := by
  have hsq2 := inv_sqrt2_mul_self
  rcases p with ⟨i, j⟩
  rcases q with ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [witnessW, partialTranspose, vecMulVec_apply, phi01, hsq2]

theorem witnessW_trace : witnessW.trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_three,
    witnessW_entries]
  norm_num

theorem witnessW_sq_trace : (witnessW * witnessW).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_three, witnessW_entries]
  norm_num

theorem witnessW_dot_proj00 : (witnessW * weylBellProj3 0 0).trace = -((1 / 3 : ℝ) : ℂ) := by
  have hsq3 : (Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ = ((1 / 3 : ℝ) : ℂ) := by
    rw [inv_sqrt3_mul_self]; norm_num
  have hp00 (p q : Fin 3 × Fin 3) :
      weylBellProj3 0 0 p q =
        if p.1 = p.2 ∧ q.1 = q.2 then ((1 / 3 : ℝ) : ℂ) else 0 := by
    rcases p with ⟨i, j⟩; rcases q with ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [weylBellProj3, vecMulVec_apply, weylBellVec3, hsq3]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_three, witnessW_entries, hp00]
  norm_num

theorem witnessW_dot_K : (witnessW * bellSharpState3).trace = ((1 / 33 : ℝ) : ℂ) := by
  unfold bellSharpState3
  rw [Matrix.mul_smul, mul_add, Matrix.mul_one, Matrix.mul_smul, trace_smul, trace_add,
    trace_smul, witnessW_trace, witnessW_dot_proj00]
  norm_num

private theorem star_mul_self_nonneg (z : ℂ) : (0 : ℂ) ≤ star z * z := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.nonneg_iff]
  exact ⟨sq_nonneg _, rfl⟩

theorem witnessW_le_one : (1 - witnessW).PosSemidef := by
  have hH : (1 - witnessW).IsHermitian :=
    Matrix.isHermitian_one.sub witnessW_bp.1
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v => ?_⟩
  have hexp : star v ⬝ᵥ (1 - witnessW).mulVec v =
      (1 / 2 : ℂ) * (star (v (0, 0) + v (1, 1)) * (v (0, 0) + v (1, 1))) +
      (1 / 2 : ℂ) * (star (v (0, 0)) * v (0, 0) + star (v (1, 1)) * v (1, 1) +
        star (v (0, 1)) * v (0, 1) + star (v (1, 0)) * v (1, 0)) +
      (star (v (0, 2)) * v (0, 2) + star (v (1, 2)) * v (1, 2) +
        star (v (2, 0)) * v (2, 0) + star (v (2, 1)) * v (2, 1) +
        star (v (2, 2)) * v (2, 2)) := by
    simp only [dotProduct, mulVec, Pi.star_apply, Matrix.sub_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_three, witnessW_entries]
    norm_num
    ring
  rw [hexp]
  have hhalf : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
    rw [Complex.nonneg_iff]; exact ⟨by norm_num, by simp⟩
  refine add_nonneg (add_nonneg (mul_nonneg hhalf (star_mul_self_nonneg _)) ?_) ?_
  · exact mul_nonneg hhalf
      (add_nonneg (add_nonneg (add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _))
        (star_mul_self_nonneg _)) (star_mul_self_nonneg _))
  · exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (star_mul_self_nonneg _)
      (star_mul_self_nonneg _)) (star_mul_self_nonneg _)) (star_mul_self_nonneg _))
      (star_mul_self_nonneg _)

theorem witnessW_ge_neg_one : (1 + witnessW).PosSemidef := by
  have hH : (1 + witnessW).IsHermitian :=
    Matrix.isHermitian_one.add witnessW_bp.1
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v => ?_⟩
  have hexp : star v ⬝ᵥ (1 + witnessW).mulVec v =
      (1 / 2 : ℂ) * (star (v (0, 0) - v (1, 1)) * (v (0, 0) - v (1, 1))) +
      (1 / 2 : ℂ) * (star (v (0, 0)) * v (0, 0) + star (v (1, 1)) * v (1, 1)) +
      (3 / 2 : ℂ) * (star (v (0, 1)) * v (0, 1) + star (v (1, 0)) * v (1, 0)) +
      (star (v (0, 2)) * v (0, 2) + star (v (1, 2)) * v (1, 2) +
        star (v (2, 0)) * v (2, 0) + star (v (2, 1)) * v (2, 1) +
        star (v (2, 2)) * v (2, 2)) := by
    simp only [dotProduct, mulVec, Pi.star_apply, Matrix.add_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_three, witnessW_entries]
    norm_num
    ring
  rw [hexp]
  have hhalf : (0 : ℂ) ≤ (1 / 2 : ℂ) := by
    rw [Complex.nonneg_iff]; exact ⟨by norm_num, by simp⟩
  have h32 : (0 : ℂ) ≤ (3 / 2 : ℂ) := by
    rw [Complex.nonneg_iff]; exact ⟨by norm_num, by simp⟩
  refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg hhalf (star_mul_self_nonneg _))
    (mul_nonneg hhalf (add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _))))
    (mul_nonneg h32 (add_nonneg (star_mul_self_nonneg _) (star_mul_self_nonneg _)))) ?_
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (star_mul_self_nonneg _)
    (star_mul_self_nonneg _)) (star_mul_self_nonneg _)) (star_mul_self_nonneg _))
    (star_mul_self_nonneg _)

end Bell3

/-- Theorem 9 (`bell_basis_radii_sharp_3x3`): exact sharpness of both `1/33` and `1/(11√8)` at
`bellSharpState3 = (I + 2 |B_{0,0}⟩⟨B_{0,0}|) / 11`. -/
theorem bell_basis_radii_sharp_3x3_proof :
    IsDensityMatrix bellSharpState3 ∧
    IsAbsolutelyPPT bellSharpState3 ∧
    (∀ r : ℝ, (1 / 33 : ℝ) < r → r < (1 / 11 : ℝ) →
      ∃ E : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
        E.IsHermitian ∧ (E * E).trace.re = r ^ 2 ∧
        (bellSharpState3 + E).PosSemidef ∧ ¬ IsSeparableCone (bellSharpState3 + E)) ∧
    (∀ r : ℝ, (1 / (11 * Real.sqrt 8) : ℝ) < r → r < (1 / 11 : ℝ) →
      ∃ E : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
        E.IsHermitian ∧ E.trace = 0 ∧ (E * E).trace.re = r ^ 2 ∧
        IsDensityMatrix (bellSharpState3 + E) ∧ ¬ IsSeparable (bellSharpState3 + E)) := by
  refine ⟨Bell3.bellSharpState3_isDensityMatrix, Bell3.bellSharpState3_isAbsolutelyPPT, ?_, ?_⟩
  · -- Conic sharpness: E = -r • W
    intro r hrlo hrhi
    let E : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ := ((-r : ℝ) : ℂ) • Bell3.witnessW
    refine ⟨E, ?_, ?_, ?_, ?_⟩
    · rw [IsHermitian, conjTranspose_smul, Bell3.witnessW_bp.1.eq]
      simp [E]
    · simp only [E, Matrix.smul_mul, Matrix.mul_smul, trace_smul, Bell3.witnessW_sq_trace,
        smul_eq_mul, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    · -- K - r W = (1/11 - r) I + r (I - W) + (2/11) P_{00} ⪰ 0
      have hdecomp : bellSharpState3 + E =
          (((1 / 11 - r : ℝ) : ℂ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)) +
          ((r : ℂ) • (1 - Bell3.witnessW)) +
          (((2 / 11 : ℝ) : ℂ) • weylBellProj3 0 0) := by
        unfold bellSharpState3 E
        ext p q
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
          Complex.ofReal_ofNat]
        ring
      rw [hdecomp]
      refine (Matrix.PosSemidef.one.smul (by exact_mod_cast (show 0 ≤ 1 / 11 - r by linarith))).add
        (Bell3.witnessW_le_one.smul (by exact_mod_cast (show 0 ≤ r by linarith))) |>.add
        ((Bell3.weylBellProj3_posSemidef 0 0).smul (by exact_mod_cast (show (0 : ℝ) ≤ 2 / 11 by norm_num)))
    · refine ConeDuality.not_isSeparableCone_of_witness Bell3.witnessW_bp ?_
      rw [mul_add, trace_add, Bell3.witnessW_dot_K]
      simp only [E, Matrix.mul_smul, trace_smul, Bell3.witnessW_sq_trace, smul_eq_mul, mul_one,
        Complex.add_re, Complex.ofReal_re]
      linarith
  · -- Trace-1 sharpness: V = W - (1/9) I, E = -(r / √(8/9)) • V
    intro r hrlo hrhi
    let V : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
      Bell3.witnessW - ((1 / 9 : ℝ) : ℂ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    let vnorm : ℝ := Real.sqrt (8 / 9)
    have hvnorm_pos : 0 < vnorm := Real.sqrt_pos.mpr (by norm_num)
    have hvnorm_sq : vnorm ^ 2 = 8 / 9 := Real.sq_sqrt (by norm_num)
    let t : ℝ := r / vnorm
    let E : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ := ((-t : ℝ) : ℂ) • V
    have hVherm : V.IsHermitian := by
      refine Bell3.witnessW_bp.1.sub ?_
      rw [IsHermitian, conjTranspose_smul, conjTranspose_one]
      simp
    have hVtr : V.trace = 0 := by
      simp only [V, trace_sub, trace_smul, Bell3.witnessW_trace, trace_one, Fintype.card_prod,
        Fintype.card_fin, smul_eq_mul]
      norm_num
    have hWV : (Bell3.witnessW * V).trace = ((8 / 9 : ℝ) : ℂ) := by
      simp only [V, mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul,
        Bell3.witnessW_sq_trace, Bell3.witnessW_trace, smul_eq_mul]
      norm_num
    have hVV : (V * V).trace = ((8 / 9 : ℝ) : ℂ) := by
      have h1 : V * V = Bell3.witnessW * V - ((1 / 9 : ℝ) : ℂ) • V := by
        simp only [V, sub_mul, Matrix.smul_mul, Matrix.one_mul]
      rw [h1, trace_sub, trace_smul, hWV, hVtr, smul_zero, sub_zero]
    refine ⟨E, ?_, ?_, ?_, ?_, ?_⟩
    · rw [IsHermitian, conjTranspose_smul, hVherm.eq]; simp [E]
    · simp only [E, trace_smul, hVtr, smul_zero]
    · simp only [E, Matrix.smul_mul, Matrix.mul_smul, trace_smul, hVV, smul_eq_mul,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      have hne : vnorm ≠ 0 := hvnorm_pos.ne'
      calc (-t) * ((-t) * (8 / 9)) = (r / vnorm) ^ 2 * vnorm ^ 2 := by rw [hvnorm_sq]; ring
        _ = r ^ 2 := by field_simp [hne]
    · refine ⟨?_, ?_⟩
      · -- K - t (W - I/9) = (1/11 - (8/9) t) I + t (I - W) + (2/11) P_{00} ⪰ 0
        have hdecomp : bellSharpState3 + E =
            (((1 / 11 - (8 / 9) * t : ℝ) : ℂ) • (1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)) +
            ((t : ℂ) • (1 - Bell3.witnessW)) +
            (((2 / 11 : ℝ) : ℂ) • weylBellProj3 0 0) := by
          unfold bellSharpState3 E V
          ext p q
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div,
            Complex.ofReal_one, Complex.ofReal_ofNat]
          ring
        have hrpos : 0 < r := lt_trans (by positivity) hrlo
        have htpos : 0 < t := div_pos hrpos hvnorm_pos
        have hcoef : 0 ≤ 1 / 11 - (8 / 9) * t := by
          have h1 : (8 / 9) * t = r * vnorm := by
            unfold t
            have hne : vnorm ≠ 0 := hvnorm_pos.ne'
            calc (8 / 9) * (r / vnorm) = vnorm ^ 2 * (r / vnorm) := by rw [hvnorm_sq]
              _ = r * vnorm := by field_simp [hne]
          have hvlt : vnorm < 1 := by
            nlinarith [hvnorm_sq, hvnorm_pos]
          nlinarith
        rw [hdecomp]
        refine (Matrix.PosSemidef.one.smul (by exact_mod_cast hcoef)).add
          (Bell3.witnessW_le_one.smul (by exact_mod_cast htpos.le)) |>.add
          ((Bell3.weylBellProj3_posSemidef 0 0).smul
            (by exact_mod_cast (show (0 : ℝ) ≤ 2 / 11 by norm_num)))
      · rw [trace_add, Bell3.bellSharpState3_isDensityMatrix.2,
          show E.trace = 0 by simp only [E, trace_smul, hVtr, smul_zero], add_zero]
    · refine ConeDuality.not_isSeparable_of_witness Bell3.witnessW_bp ?_
      rw [mul_add, trace_add, Bell3.witnessW_dot_K]
      simp only [E, Matrix.mul_smul, trace_smul, hWV, smul_eq_mul,
        ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
      have h1 : (8 / 9) * t = r * vnorm := by
        unfold t
        have hne : vnorm ≠ 0 := hvnorm_pos.ne'
        calc (8 / 9) * (r / vnorm) = vnorm ^ 2 * (r / vnorm) := by rw [hvnorm_sq]
          _ = r * vnorm := by field_simp [hne]
      have hv : vnorm = Real.sqrt 8 / 3 := by
        unfold vnorm
        rw [Real.sqrt_div (by norm_num), show Real.sqrt 9 = 3 by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have hsq8 : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
      have hgt : 1 / 33 < r * vnorm := by
        rw [hv]
        have hmul := mul_lt_mul_of_pos_right hrlo hsq8
        have hL : 1 / (11 * Real.sqrt 8) * Real.sqrt 8 = 1 / 11 := by
          field_simp [hsq8.ne']
        linarith
      linarith

end OpenQuantumProblem15
end
