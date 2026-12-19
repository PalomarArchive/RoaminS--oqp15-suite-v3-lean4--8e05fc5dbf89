module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.BellSharp3x3

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix

namespace OpenQuantumProblem15.Bell3

/-! ### Local 3×3 Weyl–Clifford Operators and Weyl Twirling -/

/-- Local 3×3 Weyl matrix `U_{r,s} = Z^r X^s` with `(U_{r,s})_{i,j} = ω_3^{r i}` when `i = j + s mod 3`. -/
noncomputable def weylU (r s : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => if i.val = (j.val + s.val) % 3 then omega3 ^ (r.val * i.val) else 0

/-- Local 3×3 Fourier matrix `(F_3)_{i,j} = 3^{-1/2} ω_3^{i j}`. -/
noncomputable def fourier3 : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * omega3 ^ (i.val * j.val)

/-- Local 3×3 phase shear matrix `S_3 = diag(1, 1, ω_3)`. -/
noncomputable def shear3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal (fun k : Fin 3 => if k = 2 then omega3 else 1)

theorem omega3_pow_unit (k : ℕ) : omega3 ^ k * star (omega3 ^ k) = 1 := by
  rw [star_omega3_pow, ← pow_add, show k + 2 * k = 3 * k by ring, pow_mul, omega3_cube, one_pow]

/-- Action of `U_{r,s} ⊗ Ū_{r,s}` on `|B_{a,b}⟩`: exact eigenstate with eigenvalue `ω_3^{2 a s + 2 r b}`. -/
theorem weylTwirlOp_mulVec_bell (r s a b : Fin 3) :
    (weylU r s ⊗ₖ (weylU r s).map (starRingEnd ℂ)) *ᵥ weylBellVec3 a b =
      omega3 ^ (2 * a.val * s.val + 2 * r.val * b.val) • weylBellVec3 a b := by
  funext ⟨i, j⟩
  simp only [mulVec, dotProduct, kronecker_apply, Matrix.map_apply, weylU, weylBellVec3,
    Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  let k0 : Fin 3 := ⟨(i.val + 3 - s.val) % 3, Nat.mod_lt _ (by decide)⟩
  let l0 : Fin 3 := ⟨(j.val + 3 - s.val) % 3, Nat.mod_lt _ (by decide)⟩
  have hk0 : ∀ k : Fin 3, i.val = (k.val + s.val) % 3 ↔ k = k0 := fun k => by
    have := i.isLt; have := s.isLt; have := k.isLt
    constructor
    · intro h; exact Fin.ext (by dsimp [k0]; omega)
    · intro h; subst h; dsimp [k0]; omega
  have hl0 : ∀ l : Fin 3, j.val = (l.val + s.val) % 3 ↔ l = l0 := fun l => by
    have := j.isLt; have := s.isLt; have := l.isLt
    constructor
    · intro h; exact Fin.ext (by dsimp [l0]; omega)
    · intro h; subst h; dsimp [l0]; omega
  rw [Finset.sum_eq_single k0]
  · rw [Finset.sum_eq_single l0]
    · have hif_k : (if i.val = (k0.val + s.val) % 3 then omega3 ^ (r.val * i.val) else 0) =
          omega3 ^ (r.val * i.val) := by simp [(hk0 k0).mpr rfl]
      have hif_l : (if j.val = (l0.val + s.val) % 3 then omega3 ^ (r.val * j.val) else 0) =
          omega3 ^ (r.val * j.val) := by simp [(hl0 l0).mpr rfl]
      rw [hif_k, hif_l]
      have hcond : l0.val = (k0.val + b.val) % 3 ↔ j.val = (i.val + b.val) % 3 := by
        have := i.isLt; have := j.isLt; have := s.isLt; have := b.isLt
        dsimp [k0, l0]; omega
      by_cases hj : j.val = (i.val + b.val) % 3
      · rw [ite_eq_left (hcond.mpr hj), ite_eq_left hj]
        simp only [← Complex.star_def, star_omega3_pow]
        have hexp_all : ∀ (r s a b i j : Fin 3),
            j.val = (i.val + b.val) % 3 →
            (r.val * i.val + 2 * (r.val * j.val) + a.val * ((i.val + 3 - s.val) % 3)) % 3 =
            (2 * a.val * s.val + 2 * r.val * b.val + a.val * i.val) % 3 := by
          decide
        have hexp :
            (r.val * i.val + 2 * (r.val * j.val) + a.val * k0.val) % 3 =
            (2 * a.val * s.val + 2 * r.val * b.val + a.val * i.val) % 3 :=
          hexp_all r s a b i j hj
        calc omega3 ^ (r.val * i.val) * omega3 ^ (2 * (r.val * j.val)) *
              ((Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ (a.val * k0.val))
            = (Real.sqrt 3 : ℂ)⁻¹ *
                omega3 ^ (r.val * i.val + 2 * (r.val * j.val) + a.val * k0.val) := by
              rw [pow_add, pow_add]; ring
          _ = (Real.sqrt 3 : ℂ)⁻¹ *
                omega3 ^ (2 * a.val * s.val + 2 * r.val * b.val + a.val * i.val) := by
              rw [omega3_pow_mod3, hexp, ← omega3_pow_mod3]
          _ = omega3 ^ (2 * a.val * s.val + 2 * r.val * b.val) *
                ((Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ (a.val * i.val)) := by
              rw [pow_add]; ring
      · rw [ite_eq_right (hcond.not.mpr hj), ite_eq_right hj]; simp
    · intro l _ hl; simp [(hl0 l).not.mpr hl]
    · intro h; exact absurd (Finset.mem_univ l0) h
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ => ?_
    simp [(hk0 k).not.mpr hk]
  · intro h; exact absurd (Finset.mem_univ k0) h

/-- Weyl twirl of any product rank-1 projector `|x⊗y⟩⟨x⊗y|` equals the Bell-diagonal separable
operator `∑_{a,b} 9 |⟨B_{a,b} | x⊗y⟩|^2 P_{a,b}`. -/
theorem bellDiag_separable_of_product (x y : Fin 3 → ℂ) :
    GurvitsBarnum.IsSeparable
      (∑ a : Fin 3, ∑ b : Fin 3,
        ((9 * ‖star (weylBellVec3 a b) ⬝ᵥ (fun p => x p.1 * y p.2)‖ ^ 2 : ℝ) : ℂ) •
          weylBellProj3 a b) := by
  let S : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
    ∑ r : Fin 3, ∑ s : Fin 3,
      GurvitsBarnum.prodRankOne
        ((weylU r s).mulVec x) (((weylU r s).map (starRingEnd ℂ)).mulVec y)
  have hsep : GurvitsBarnum.IsSeparable S :=
    GurvitsBarnum.isSeparable_sum' Finset.univ fun r _ =>
      GurvitsBarnum.isSeparable_sum' Finset.univ fun s _ =>
        GurvitsBarnum.isSeparable_prodRankOne _ _
  suffices hEq : S = ∑ a : Fin 3, ∑ b : Fin 3,
      ((9 * ‖star (weylBellVec3 a b) ⬝ᵥ (fun p => x p.1 * y p.2)‖ ^ 2 : ℝ) : ℂ) •
        weylBellProj3 a b by
    rwa [← hEq]
  have hS_eq : S = ∑ r : Fin 3, ∑ s : Fin 3,
      (weylU r s ⊗ₖ (weylU r s).map (starRingEnd ℂ)) *
        GurvitsBarnum.prodRankOne x y *
        (weylU r s ⊗ₖ (weylU r s).map (starRingEnd ℂ))ᴴ := by
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [GurvitsBarnum.prodRankOne_eq, GurvitsBarnum.prodRankOne_eq]
    have hkv : GurvitsBarnum.kroneckerVec ((weylU r s).mulVec x)
        (((weylU r s).map (starRingEnd ℂ)).mulVec y) =
        (weylU r s ⊗ₖ (weylU r s).map (starRingEnd ℂ)).mulVec (GurvitsBarnum.kroneckerVec x y) := by
      funext ⟨i, j⟩
      simp only [GurvitsBarnum.kroneckerVec, mulVec, dotProduct, kronecker_apply,
        Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hkv]
    ext p q
    simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hS_decomp : ∀ M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      M = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        (star (weylBellVec3 a b) ⬝ᵥ M.mulVec (weylBellVec3 c d)) •
          vecMulVec (weylBellVec3 a b) (star (weylBellVec3 c d)) := fun M => by
    have h1 : M = (∑ a : Fin 3, ∑ b : Fin 3, weylBellProj3 a b) * M *
        (∑ c : Fin 3, ∑ d : Fin 3, weylBellProj3 c d) := by
      rw [weylBellProj3_sum_eq_one, Matrix.one_mul, Matrix.mul_one]
    conv_lhs => rw [h1]
    rw [Matrix.mul_assoc]
    simp only [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ext p q
    simp only [weylBellProj3, Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct, mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    refine Finset.sum_congr rfl fun v _ => by ring
  have hU_herm (r s : Fin 3) :
      (weylU r s ⊗ₖ (weylU r s).map (starRingEnd ℂ))ᴴ *
        (weylU r s ⊗ₖ (weylU r s).map (starRingEnd ℂ)) = 1 := by
    have hU : (weylU r s)ᴴ * weylU r s = 1 := by
      ext i j
      simp only [Matrix.mul_apply, conjTranspose_apply, weylU, Matrix.one_apply]
      let k0 : Fin 3 := ⟨(i.val + s.val) % 3, Nat.mod_lt _ (by decide)⟩
      rw [Finset.sum_eq_single k0]
      · have h1 : k0.val = (i.val + s.val) % 3 := rfl
        have h2 : k0.val = (j.val + s.val) % 3 ↔ i = j := by
          have := i.isLt; have := j.isLt; have := s.isLt
          dsimp [k0]
          constructor
          · intro h; exact Fin.ext (by omega)
          · intro h; subst h; rfl
        by_cases hij : i = j
        · subst hij
          simp only [h1, ↓reduceIte, star_omega3_pow]
          rw [← pow_add, show 2 * (r.val * k0.val) + r.val * k0.val = 3 * (r.val * k0.val) by ring,
            pow_mul, omega3_cube, one_pow]
        · rw [ite_eq_right (h2.not.mpr hij), ite_eq_right hij]; simp
      · intro k _ hk
        have hne : k.val ≠ (i.val + s.val) % 3 := fun h => hk (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ k0) h
    have hUbar : ((weylU r s).map (starRingEnd ℂ))ᴴ * (weylU r s).map (starRingEnd ℂ) = 1 := by
      ext i j
      have h := congrFun (congrFun hU i) j
      have hc := congrArg (starRingEnd ℂ) h
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply, Matrix.one_apply,
        map_sum, map_mul, Complex.star_def, starRingEnd_self_apply] at hc ⊢
      convert hc using 1
      split_ifs <;> simp
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hUbar, one_kronecker_one]
  have hU_adj_bell (r s a b : Fin 3) :
      (weylU r s ⊗ₖ (weylU r s).map (starRingEnd ℂ))ᴴ *ᵥ weylBellVec3 a b =
        star (omega3 ^ (2 * a.val * s.val + 2 * r.val * b.val)) • weylBellVec3 a b := by
    let T := weylU r s ⊗ₖ (weylU r s).map (starRingEnd ℂ)
    have h1 := congrArg (Tᴴ.mulVec) (weylTwirlOp_mulVec_bell r s a b)
    rw [mulVec_mulVec, hU_herm r s, one_mulVec, mulVec_smul] at h1
    have hinv : star (omega3 ^ (2 * a.val * s.val + 2 * r.val * b.val)) *
        omega3 ^ (2 * a.val * s.val + 2 * r.val * b.val) = 1 := by
      rw [mul_comm]; exact omega3_pow_unit _
    calc Tᴴ *ᵥ weylBellVec3 a b
        = (1 : ℂ) • (Tᴴ *ᵥ weylBellVec3 a b) := (one_smul _ _).symm
      _ = (star (omega3 ^ (2 * a.val * s.val + 2 * r.val * b.val)) *
            omega3 ^ (2 * a.val * s.val + 2 * r.val * b.val)) • (Tᴴ *ᵥ weylBellVec3 a b) := by
          rw [hinv]
      _ = star (omega3 ^ (2 * a.val * s.val + 2 * r.val * b.val)) •
            (omega3 ^ (2 * a.val * s.val + 2 * r.val * b.val) • (Tᴴ *ᵥ weylBellVec3 a b)) := by
          rw [smul_smul]
      _ = star (omega3 ^ (2 * a.val * s.val + 2 * r.val * b.val)) • weylBellVec3 a b := by
          rw [← h1]
  have hS_elem (a b c d : Fin 3) :
      star (weylBellVec3 a b) ⬝ᵥ S.mulVec (weylBellVec3 c d) =
        if (a, b) = (c, d) then
          ((9 * ‖star (weylBellVec3 a b) ⬝ᵥ (fun p => x p.1 * y p.2)‖ ^ 2 : ℝ) : ℂ)
        else 0 := by
    rw [hS_eq]
    simp only [Matrix.sum_mulVec, dotProduct_sum]
    have hterm (r s : Fin 3) :
        star (weylBellVec3 a b) ⬝ᵥ
          ((weylU r s ⊗ₖ (weylU r s).map (starRingEnd ℂ)) * GurvitsBarnum.prodRankOne x y *
            (weylU r s ⊗ₖ (weylU r s).map (starRingEnd ℂ))ᴴ).mulVec (weylBellVec3 c d) =
        omega3 ^ ((2 * a.val + c.val) * s.val) * omega3 ^ ((2 * b.val + d.val) * r.val) *
          ((star (weylBellVec3 a b) ⬝ᵥ GurvitsBarnum.kroneckerVec x y) *
            star (star (weylBellVec3 c d) ⬝ᵥ GurvitsBarnum.kroneckerVec x y)) := by
      let T := weylU r s ⊗ₖ (weylU r s).map (starRingEnd ℂ)
      change star (weylBellVec3 a b) ⬝ᵥ (T * GurvitsBarnum.prodRankOne x y * Tᴴ).mulVec (weylBellVec3 c d) = _
      have hleft : star (weylBellVec3 a b) ᵥ* T = star (Tᴴ *ᵥ weylBellVec3 a b) := by
        rw [star_mulVec, conjTranspose_conjTranspose]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hleft,
        hU_adj_bell r s a b, hU_adj_bell r s c d, star_smul, star_star, mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hquad : star (weylBellVec3 a b) ⬝ᵥ
          (GurvitsBarnum.prodRankOne x y).mulVec (weylBellVec3 c d) =
          (star (weylBellVec3 a b) ⬝ᵥ GurvitsBarnum.kroneckerVec x y) *
            star (star (weylBellVec3 c d) ⬝ᵥ GurvitsBarnum.kroneckerVec x y) := by
        rw [GurvitsBarnum.prodRankOne_eq]
        have h1 : (vecMulVec (GurvitsBarnum.kroneckerVec x y)
            (star (GurvitsBarnum.kroneckerVec x y))).mulVec (weylBellVec3 c d) =
            (star (GurvitsBarnum.kroneckerVec x y) ⬝ᵥ weylBellVec3 c d) •
              GurvitsBarnum.kroneckerVec x y := by
          funext p
          simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, dotProduct_smul, smul_eq_mul, mul_comm]
        congr 1
        simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star, mul_comm]
      rw [hquad, star_omega3_pow]
      have hexp_all : ∀ (a b c d r s : Fin 3),
          (2 * a.val * s.val + 2 * r.val * b.val + 2 * (2 * c.val * s.val + 2 * r.val * d.val)) % 3 =
          ((2 * a.val + c.val) * s.val + (2 * b.val + d.val) * r.val) % 3 := by
        decide
      have hexp :
          (2 * a.val * s.val + 2 * r.val * b.val + 2 * (2 * c.val * s.val + 2 * r.val * d.val)) % 3 =
          ((2 * a.val + c.val) * s.val + (2 * b.val + d.val) * r.val) % 3 :=
        hexp_all a b c d r s
      calc omega3 ^ (2 * a.val * s.val + 2 * r.val * b.val) *
            (omega3 ^ (2 * (2 * c.val * s.val + 2 * r.val * d.val)) *
              ((star (weylBellVec3 a b) ⬝ᵥ GurvitsBarnum.kroneckerVec x y) *
                star (star (weylBellVec3 c d) ⬝ᵥ GurvitsBarnum.kroneckerVec x y)))
          = omega3 ^ (2 * a.val * s.val + 2 * r.val * b.val +
              2 * (2 * c.val * s.val + 2 * r.val * d.val)) *
              ((star (weylBellVec3 a b) ⬝ᵥ GurvitsBarnum.kroneckerVec x y) *
                star (star (weylBellVec3 c d) ⬝ᵥ GurvitsBarnum.kroneckerVec x y)) := by
            rw [pow_add]; ring
        _ = omega3 ^ ((2 * a.val + c.val) * s.val + (2 * b.val + d.val) * r.val) *
              ((star (weylBellVec3 a b) ⬝ᵥ GurvitsBarnum.kroneckerVec x y) *
                star (star (weylBellVec3 c d) ⬝ᵥ GurvitsBarnum.kroneckerVec x y)) := by
            rw [omega3_pow_mod3, hexp, ← omega3_pow_mod3]
        _ = _ := by rw [pow_add]
    simp_rw [hterm]
    have hfactor :
        ∑ r : Fin 3, ∑ s : Fin 3,
          omega3 ^ ((2 * a.val + c.val) * s.val) * omega3 ^ ((2 * b.val + d.val) * r.val) *
            ((star (weylBellVec3 a b) ⬝ᵥ GurvitsBarnum.kroneckerVec x y) *
              star (star (weylBellVec3 c d) ⬝ᵥ GurvitsBarnum.kroneckerVec x y)) =
        (∑ r : Fin 3, omega3 ^ ((2 * b.val + d.val) * r.val)) *
          (∑ s : Fin 3, omega3 ^ ((2 * a.val + c.val) * s.val)) *
          ((star (weylBellVec3 a b) ⬝ᵥ GurvitsBarnum.kroneckerVec x y) *
            star (star (weylBellVec3 c d) ⬝ᵥ GurvitsBarnum.kroneckerVec x y)) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hfactor, omega3_sum_fin3, omega3_sum_fin3]
    by_cases he : (a, b) = (c, d)
    · rcases Prod.mk.inj he with ⟨rfl, rfl⟩
      have h1 : (2 * b.val + b.val) % 3 = 0 := by omega
      have h2 : (2 * a.val + a.val) % 3 = 0 := by omega
      simp only [h1, h2, ↓reduceIte, Complex.star_def, Complex.mul_conj',
        ← Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
      change (3 : ℂ) * 3 * ((‖star (weylBellVec3 a b) ⬝ᵥ (fun p => x p.1 * y p.2)‖ ^ 2 : ℝ) : ℂ) = _
      norm_num
    · have hne : (2 * b.val + d.val) % 3 ≠ 0 ∨ (2 * a.val + c.val) % 3 ≠ 0 := by
        have := a.isLt; have := b.isLt; have := c.isLt; have := d.isLt
        by_contra h
        push Not at h
        apply he
        exact Prod.ext (Fin.ext (show a.val = c.val by omega)) (Fin.ext (show b.val = d.val by omega))
      rcases hne with h1 | h2
      · simp [he, h1]
      · simp [he, h2]
  rw [hS_decomp S]
  simp_rw [hS_elem]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp [weylBellProj3]
    · intro d _ hd; simp [hd.symm]
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro c _ hc
    refine Finset.sum_eq_zero fun d _ => ?_
    simp [hc.symm]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Local conjugation preserves `GurvitsBarnum.IsSeparable`. -/
theorem isSeparable_local_conj {A B : Matrix (Fin 3) (Fin 3) ℂ}
    {M : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ}
    (hM : GurvitsBarnum.IsSeparable M) :
    GurvitsBarnum.IsSeparable ((A ⊗ₖ B) * M * (A ⊗ₖ B)ᴴ) := by
  obtain ⟨r, a, b, rfl⟩ := hM
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine GurvitsBarnum.isSeparable_sum' Finset.univ fun i _ => ?_
  have h1 : (A ⊗ₖ B) * GurvitsBarnum.prodRankOne (a i) (b i) * (A ⊗ₖ B)ᴴ =
      GurvitsBarnum.prodRankOne (A.mulVec (a i)) (B.mulVec (b i)) := by
    rw [GurvitsBarnum.prodRankOne_eq, GurvitsBarnum.prodRankOne_eq]
    have hkv : GurvitsBarnum.kroneckerVec (A.mulVec (a i)) (B.mulVec (b i)) =
        (A ⊗ₖ B).mulVec (GurvitsBarnum.kroneckerVec (a i) (b i)) := by
      funext ⟨p, q⟩
      simp only [GurvitsBarnum.kroneckerVec, mulVec, dotProduct, kronecker_apply,
        Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hkv]
    ext p q
    simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  rw [h1]
  exact GurvitsBarnum.isSeparable_prodRankOne _ _

/-- Conjugating `weylBellProj3 a b` by a local operator `T` mapping `|B_{a,b}⟩ ↦ phase • |B_{a',b'}⟩`
gives `weylBellProj3 a' b'`. -/
theorem conj_weylBellProj3_of_phase {T : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ}
    {a b a' b' : Fin 3} {phase : ℂ}
    (hphase : phase * star phase = 1)
    (hT : T.mulVec (weylBellVec3 a b) = phase • weylBellVec3 a' b') :
    T * weylBellProj3 a b * Tᴴ = weylBellProj3 a' b' := by
  ext p q
  have h1 : (T * weylBellProj3 a b * Tᴴ) p q =
      (T.mulVec (weylBellVec3 a b) p) * star (T.mulVec (weylBellVec3 a b) q) := by
    simp only [weylBellProj3, Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct,
      conjTranspose_apply, Pi.star_apply, star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  rw [h1, hT]
  simp only [weylBellProj3, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul]
  calc phase * weylBellVec3 a' b' p * (star (weylBellVec3 a' b' q) * star phase)
      = (phase * star phase) * (weylBellVec3 a' b' p * star (weylBellVec3 a' b' q)) := by ring
    _ = weylBellVec3 a' b' p * star (weylBellVec3 a' b' q) := by rw [hphase, one_mul]

/-- Local translation `I ⊗ (X^{db} Z^{da})` shifts `(a, b) ↦ (a + da, b + db)`. -/
theorem trans_mulVec_bell (da db a b : Fin 3) :
    ((1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ (weylU 0 db * weylU da 0)).mulVec (weylBellVec3 a b) =
      omega3 ^ (da.val * b.val) • weylBellVec3 (a + da) (b + db) := by
  funext ⟨i, j⟩
  simp only [mulVec, dotProduct, kronecker_apply, Matrix.one_apply, Matrix.mul_apply, weylU,
    weylBellVec3, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, one_mul]
    let l0 : Fin 3 := ⟨(i.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
    have hl0 : ∀ l : Fin 3, l.val = (i.val + b.val) % 3 ↔ l = l0 := fun l => by
      constructor
      · intro h; exact Fin.ext h
      · intro h; subst h; rfl
    rw [Finset.sum_eq_single l0]
    · simp only [(hl0 l0).mpr rfl, ↓reduceIte]
      rw [Finset.sum_eq_single l0]
      · have hmod0 : l0.val = ((i.val + b.val) % 3 + (0 : Fin 3).val) % 3 := by
          simp [l0]
        simp only [Fin.val_zero, zero_mul, pow_zero]
        rw [ite_eq_left (show l0.val = ((i.val + b.val) % 3 + 0) % 3 by simpa using hmod0)]
        have hcond_all : ∀ (i j b db : Fin 3),
            j.val = (((i.val + b.val) % 3) + db.val) % 3 ↔ j.val = (i.val + (b + db).val) % 3 := by
          decide
        have hcond : j.val = (l0.val + db.val) % 3 ↔ j.val = (i.val + (b + db).val) % 3 :=
          hcond_all i j b db
        by_cases hj : j.val = (i.val + (b + db).val) % 3
        · rw [ite_eq_left (hcond.mpr hj), ite_eq_left hj]
          have hexp_all : ∀ (i a b da : Fin 3),
              (da.val * ((i.val + b.val) % 3) + a.val * i.val) % 3 =
              (da.val * b.val + (a + da).val * i.val) % 3 := by
            decide
          have hexp :
              (da.val * l0.val + a.val * i.val) % 3 =
              (da.val * b.val + (a + da).val * i.val) % 3 := hexp_all i a b da
          calc (1 * omega3 ^ (da.val * l0.val)) * ((Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ (a.val * i.val))
              = (Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ (da.val * l0.val + a.val * i.val) := by
                rw [one_mul, pow_add]; ring
            _ = (Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ (da.val * b.val + (a + da).val * i.val) := by
                rw [omega3_pow_mod3, hexp, ← omega3_pow_mod3]
            _ = omega3 ^ (da.val * b.val) *
                  ((Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ ((a + da).val * i.val)) := by
                rw [pow_add]; ring
        · rw [ite_eq_right (hcond.not.mpr hj), ite_eq_right hj]; simp
      · intro m _ hm
        have hne : m.val ≠ (l0.val + (0 : Fin 3).val) % 3 := by
          simp only [Fin.val_zero, add_zero, Nat.mod_eq_of_lt l0.isLt]
          exact fun h => hm (Fin.ext h)
        rw [ite_eq_right hne]; simp
      · intro h; exact absurd (Finset.mem_univ l0) h
    · intro l _ hl; simp [(hl0 l).not.mpr hl]
    · intro h; exact absurd (Finset.mem_univ l0) h
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ => ?_
    simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Local Fourier `F_3 ⊗ F_3^*` maps `(a, b) ↦ (-b, a)`. -/
theorem fourier_mulVec_bell (a b : Fin 3) :
    (fourier3 ⊗ₖ fourier3.map (starRingEnd ℂ)).mulVec (weylBellVec3 a b) =
      omega3 ^ (2 * a.val * b.val) • weylBellVec3 (-b) a := by
  funext ⟨i, j⟩
  simp only [mulVec, dotProduct, kronecker_apply, Matrix.map_apply, fourier3, weylBellVec3,
    Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  have hsq3 := inv_sqrt3_mul_self
  have hinner (k : Fin 3) :
      ∑ l : Fin 3,
        (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * omega3 ^ (i.val * k.val) *
          (starRingEnd ℂ) (((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * omega3 ^ (j.val * l.val))) *
          (if l.val = (k.val + b.val) % 3 then
            ((Real.sqrt 3 : ℝ)⁻¹ : ℂ) * omega3 ^ (a.val * k.val) else 0) =
        (3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ *
          omega3 ^ (2 * j.val * b.val) * omega3 ^ ((i.val + 2 * j.val + a.val) * k.val) := by
    let l0 : Fin 3 := ⟨(k.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
    rw [Finset.sum_eq_single l0]
    · simp only [l0, ↓reduceIte, map_mul, ← Complex.star_def, star_omega3_pow, star_inv_sqrt3]
      have hexp :
          (i.val * k.val + 2 * (j.val * ((k.val + b.val) % 3)) + a.val * k.val) % 3 =
          (2 * j.val * b.val + (i.val + 2 * j.val + a.val) * k.val) % 3 := by
        revert i j k a b; decide
      calc (Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ (i.val * k.val) *
            ((Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ (2 * (j.val * ((k.val + b.val) % 3)))) *
            ((Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ (a.val * k.val))
          = ((Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹) *
              (Real.sqrt 3 : ℂ)⁻¹ *
              omega3 ^ (i.val * k.val + 2 * (j.val * ((k.val + b.val) % 3)) + a.val * k.val) := by
            rw [pow_add, pow_add]; ring
        _ = (3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ *
              omega3 ^ (2 * j.val * b.val + (i.val + 2 * j.val + a.val) * k.val) := by
            rw [hsq3, omega3_pow_mod3, hexp, ← omega3_pow_mod3]
        _ = _ := by rw [pow_add]; ring
    · intro l _ hl
      have hne : l.val ≠ (k.val + b.val) % 3 := fun h => hl (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ l0) h
  simp_rw [hinner, ← Finset.mul_sum, omega3_sum_fin3]
  have hcond_all : ∀ (i j a : Fin 3),
      (i.val + 2 * j.val + a.val) % 3 = 0 ↔ j.val = (i.val + a.val) % 3 := by
    decide
  have hcond : (i.val + 2 * j.val + a.val) % 3 = 0 ↔ j.val = (i.val + a.val) % 3 :=
    hcond_all i j a
  by_cases hj : j.val = (i.val + a.val) % 3
  · rw [ite_eq_left (hcond.mpr hj), ite_eq_left hj]
    have hexp_all : ∀ (i j a b : Fin 3),
        j.val = (i.val + a.val) % 3 →
        (2 * j.val * b.val) % 3 = (2 * a.val * b.val + (-b).val * i.val) % 3 := by
      decide
    have hexp : (2 * j.val * b.val) % 3 = (2 * a.val * b.val + (-b).val * i.val) % 3 :=
      hexp_all i j a b hj
    calc (3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ (2 * j.val * b.val) * 3
        = (3 : ℂ)⁻¹ * 3 * (Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ (2 * j.val * b.val) := by ring
      _ = (Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ (2 * a.val * b.val + (-b).val * i.val) := by
          rw [omega3_pow_mod3, hexp, ← omega3_pow_mod3]; norm_num
      _ = omega3 ^ (2 * a.val * b.val) *
            ((Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ ((-b).val * i.val)) := by
          rw [pow_add]; ring
  · rw [ite_eq_right (hcond.not.mpr hj), ite_eq_right hj]; simp

/-- Local phase shear `S_3 ⊗ S_3^*` maps `(a, b) ↦ (a - b, b)`. -/
theorem shear_mulVec_bell (a b : Fin 3) :
    (shear3 ⊗ₖ shear3.map (starRingEnd ℂ)).mulVec (weylBellVec3 a b) =
      (if b = 2 then omega3 ^ 2 else 1) • weylBellVec3 (a - b) b := by
  funext ⟨i, j⟩
  simp only [mulVec, dotProduct, kronecker_apply, Matrix.map_apply, shear3, weylBellVec3,
    Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, diagonal_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      by_cases hj : j.val = (i.val + b.val) % 3
      · simp only [hj, ↓reduceIte]
        have hphase (x : Fin 3) : (if x = 2 then omega3 else 1) = omega3 ^ (if x = 2 then 1 else 0) := by
          split_ifs <;> simp
        have hphase_bar (x : Fin 3) :
            (starRingEnd ℂ) (if x = 2 then omega3 else 1) =
              omega3 ^ (if x = 2 then 2 else 0) := by
          split_ifs
          · rw [← Complex.star_def, star_omega3]
          · simp
        have hphase_b : (if b = 2 then omega3 ^ 2 else 1) = omega3 ^ (if b = 2 then 2 else 0) := by
          split_ifs <;> simp
        rw [hphase i, hphase_bar j, hphase_b]
        have hexp_all : ∀ (i j a b : Fin 3),
            j.val = (i.val + b.val) % 3 →
            ((if i = 2 then 1 else 0) + (if j = 2 then 2 else 0) + a.val * i.val) % 3 =
            ((if b = 2 then 2 else 0) + (a - b).val * i.val) % 3 := by
          decide
        have hexp :
            ((if i = 2 then 1 else 0) + (if j = 2 then 2 else 0) + a.val * i.val) % 3 =
            ((if b = 2 then 2 else 0) + (a - b).val * i.val) % 3 :=
          hexp_all i j a b hj
        calc omega3 ^ (if i = 2 then 1 else 0) * omega3 ^ (if j = 2 then 2 else 0) *
              ((Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ (a.val * i.val))
            = (Real.sqrt 3 : ℂ)⁻¹ *
                omega3 ^ ((if i = 2 then 1 else 0) + (if j = 2 then 2 else 0) + a.val * i.val) := by
              rw [pow_add, pow_add]; ring
          _ = (Real.sqrt 3 : ℂ)⁻¹ *
                omega3 ^ ((if b = 2 then 2 else 0) + (a - b).val * i.val) := by
              rw [omega3_pow_mod3, hexp, ← omega3_pow_mod3]
          _ = omega3 ^ (if b = 2 then 2 else 0) *
                ((Real.sqrt 3 : ℂ)⁻¹ * omega3 ^ ((a - b).val * i.val)) := by
              rw [pow_add]; ring
      · simp [hj]
    · intro l _ hl; simp [Ne.symm hl]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ => ?_
    simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Diagonal weights `w q = Re Tr(W P_q)` of a block-positive operator `W` in the Weyl Bell basis. -/
noncomputable def bellWeights (W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    Fin 3 × Fin 3 → ℝ :=
  fun q => (W * weylBellProj3 q.1 q.2).trace.re

theorem bellWeights_sum {W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ}
    (hWtr : W.trace.re = 1) :
    ∑ q : Fin 3 × Fin 3, bellWeights W q = 1 := by
  simp only [bellWeights, ← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum]
  rw [Fintype.sum_prod_type, weylBellProj3_sum_eq_one, Matrix.mul_one, hWtr]

theorem bellWeights_dot (W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)
    (p : Fin 3 × Fin 3 → ℝ) :
    (W * bellDiagOp3 p).trace.re = ∑ q : Fin 3 × Fin 3, bellWeights W q * p q := by
  unfold bellDiagOp3 bellWeights
  rw [Fintype.sum_prod_type]
  simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, Complex.re_sum,
    smul_eq_mul, Complex.re_ofReal_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem bellWeights_nonneg_of_separable
    {W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ} (hW : IsProductPositive W)
    {c : Fin 3 × Fin 3 → ℝ}
    (hsep : GurvitsBarnum.IsSeparable
      (∑ a : Fin 3, ∑ b : Fin 3, (c (a, b) : ℂ) • weylBellProj3 a b)) :
    0 ≤ ∑ q : Fin 3 × Fin 3, c q * bellWeights W q := by
  have hb : GurvitsBarnum.IsBlockPositive W := hW.2
  have h := hb.trace_nonneg hsep
  rw [Matrix.mul_sum, trace_sum, Complex.re_sum] at h
  rw [Fintype.sum_prod_type]
  refine le_trans h (le_of_eq ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, bellWeights]

/-- Applying any affine permutation generated by translations, Fourier, and shear to the
coefficients of a separable Bell-diagonal matrix preserves separability. -/
theorem bellDiag_separable_comp_equiv
    {c : Fin 3 × Fin 3 → ℝ}
    (hsep : GurvitsBarnum.IsSeparable
      (∑ a : Fin 3, ∑ b : Fin 3, (c (a, b) : ℂ) • weylBellProj3 a b))
    (e : Equiv.Perm (Fin 3 × Fin 3))
    (A B : Matrix (Fin 3) (Fin 3) ℂ)
    (he : ∀ a b : Fin 3, (A ⊗ₖ B) * weylBellProj3 a b * (A ⊗ₖ B)ᴴ =
      weylBellProj3 (e (a, b)).1 (e (a, b)).2) :
    GurvitsBarnum.IsSeparable
      (∑ a : Fin 3, ∑ b : Fin 3, (c (e.symm (a, b)) : ℂ) • weylBellProj3 a b) := by
  have h1 := isSeparable_local_conj (A := A) (B := B) hsep
  have h2 : (A ⊗ₖ B) * (∑ a : Fin 3, ∑ b : Fin 3, (c (a, b) : ℂ) • weylBellProj3 a b) *
      (A ⊗ₖ B)ᴴ =
      ∑ a : Fin 3, ∑ b : Fin 3, (c (e.symm (a, b)) : ℂ) • weylBellProj3 a b := by
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, he]
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    have hcomp := Equiv.sum_comp e (fun q => (c (e.symm q) : ℂ) • weylBellProj3 q.1 q.2)
    rw [← hcomp]
    refine Finset.sum_congr rfl fun q _ => by simp
  rwa [h2] at h1

/-- Canonical translation equivalence `(a, b) ↦ (a + da, b + db)`. -/
def transEquiv (da db : Fin 3) : Equiv.Perm (Fin 3 × Fin 3) where
  toFun q := (q.1 + da, q.2 + db)
  invFun q := (q.1 - da, q.2 - db)
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp

/-- Canonical Fourier equivalence `(a, b) ↦ (-b, a)`. -/
def fourierEquiv : Equiv.Perm (Fin 3 × Fin 3) where
  toFun q := (-q.2, q.1)
  invFun q := (q.2, -q.1)
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp

/-- Canonical shear equivalence `(a, b) ↦ (a - b, b)`. -/
def shearEquiv : Equiv.Perm (Fin 3 × Fin 3) where
  toFun q := (q.1 - q.2, q.2)
  invFun q := (q.1 + q.2, q.2)
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp

theorem bellDiag_separable_trans (da db : Fin 3) {c : Fin 3 × Fin 3 → ℝ}
    (h : GurvitsBarnum.IsSeparable
      (∑ a : Fin 3, ∑ b : Fin 3, (c (a, b) : ℂ) • weylBellProj3 a b)) :
    GurvitsBarnum.IsSeparable
      (∑ a : Fin 3, ∑ b : Fin 3, (c ((transEquiv da db).symm (a, b)) : ℂ) • weylBellProj3 a b) :=
  bellDiag_separable_comp_equiv h (transEquiv da db) 1 (weylU 0 db * weylU da 0)
    fun a b => conj_weylBellProj3_of_phase (omega3_pow_unit _) (trans_mulVec_bell da db a b)

theorem bellDiag_separable_fourier {c : Fin 3 × Fin 3 → ℝ}
    (h : GurvitsBarnum.IsSeparable
      (∑ a : Fin 3, ∑ b : Fin 3, (c (a, b) : ℂ) • weylBellProj3 a b)) :
    GurvitsBarnum.IsSeparable
      (∑ a : Fin 3, ∑ b : Fin 3, (c (fourierEquiv.symm (a, b)) : ℂ) • weylBellProj3 a b) :=
  bellDiag_separable_comp_equiv h fourierEquiv fourier3 (fourier3.map (starRingEnd ℂ))
    fun a b => conj_weylBellProj3_of_phase (omega3_pow_unit _) (fourier_mulVec_bell a b)

theorem bellDiag_separable_shear {c : Fin 3 × Fin 3 → ℝ}
    (h : GurvitsBarnum.IsSeparable
      (∑ a : Fin 3, ∑ b : Fin 3, (c (a, b) : ℂ) • weylBellProj3 a b)) :
    GurvitsBarnum.IsSeparable
      (∑ a : Fin 3, ∑ b : Fin 3, (c (shearEquiv.symm (a, b)) : ℂ) • weylBellProj3 a b) :=
  bellDiag_separable_comp_equiv h shearEquiv shear3 (shear3.map (starRingEnd ℂ))
    fun a b => conj_weylBellProj3_of_phase
      (by split_ifs <;> [exact omega3_pow_unit 2; simp]) (shear_mulVec_bell a b)

/-! ### Four Canonical Separable Bell-Diagonal Templates -/

private theorem dot_bell_factor (x y : Fin 3 → ℂ) (a b : Fin 3) :
    9 * ‖star (weylBellVec3 a b) ⬝ᵥ (fun p => x p.1 * y p.2)‖ ^ 2 =
      3 * ‖∑ k : Fin 3, star (omega3 ^ (a.val * k.val)) *
        (x k * y ⟨(k.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩)‖ ^ 2 := by
  have heq : star (weylBellVec3 a b) ⬝ᵥ (fun p => x p.1 * y p.2) =
      (Real.sqrt 3 : ℂ)⁻¹ *
        ∑ k : Fin 3, star (omega3 ^ (a.val * k.val)) *
          (x k * y ⟨(k.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩) := by
    simp only [dotProduct, Pi.star_apply, weylBellVec3, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    let l0 : Fin 3 := ⟨(k.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩
    rw [Finset.sum_eq_single l0]
    · simp only [l0, ↓reduceIte, star_mul, star_inv_sqrt3]; ring
    · intro l _ hl
      have hne : l.val ≠ (k.val + b.val) % 3 := fun h => hl (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ l0) h
  have hinv3 : ‖(Real.sqrt 3 : ℂ)⁻¹‖ ^ 2 = (1 / 3 : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  rw [heq, norm_mul, mul_pow, hinv3]
  ring

private theorem norm_sq_re_im (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- Canonical vertical line `b = 0` is separable (`3 * ∑_a P_{a, 0}`). -/
theorem bellDiag_line0_sep :
    GurvitsBarnum.IsSeparable
      (∑ a : Fin 3, ∑ b : Fin 3,
        ((if b = 0 then (3 : ℝ) else 0 : ℝ) : ℂ) • weylBellProj3 a b) := by
  let e0 : Fin 3 → ℂ := ![1, 0, 0]
  have h := bellDiag_separable_of_product e0 e0
  have hnorm (a b : Fin 3) :
      9 * ‖star (weylBellVec3 a b) ⬝ᵥ (fun p => e0 p.1 * e0 p.2)‖ ^ 2 =
        if b = 0 then 3 else 0 := by
    rw [dot_bell_factor]
    fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, e0]
  simpa only [hnorm] using h

private theorem omega3_pow2_eq : omega3 ^ 2 = ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [omega3, sq]; linarith
  · simp [omega3, sq]; ring

private theorem omega3_pow4_eq : omega3 ^ 4 = omega3 := by
  rw [omega3_pow_mod3]; norm_num

private theorem omega3_pow8_eq : omega3 ^ 8 = omega3 ^ 2 := by
  rw [omega3_pow_mod3]

/-- Canonical pair template: weight `0` on `(0,0)`, `3` on `(1,0),(2,0)`, `1` on `b ≠ 0`. -/
theorem bellDiag_pair0_sep :
    GurvitsBarnum.IsSeparable
      (∑ a : Fin 3, ∑ b : Fin 3,
        ((if b = 0 then (if a = 0 then (0 : ℝ) else 3) else 1 : ℝ) : ℂ) • weylBellProj3 a b) := by
  let x : Fin 3 → ℂ := fun k => match k with | 0 => 1 | 1 => 1 | 2 => 0
  let y : Fin 3 → ℂ := fun k => match k with | 0 => 1 | 1 => -1 | 2 => 0
  have h := bellDiag_separable_of_product x y
  have hnorm (a b : Fin 3) :
      9 * ‖star (weylBellVec3 a b) ⬝ᵥ (fun p => x p.1 * y p.2)‖ ^ 2 =
        if b = 0 then (if a = 0 then 0 else 9) else 3 := by
    rw [dot_bell_factor]
    fin_cases a <;> fin_cases b
    all_goals
      simp only [Fin.sum_univ_three, x, y, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        star_omega3_pow]
      norm_num only [omega3_pow4_eq, omega3_pow8_eq, omega3_pow2_eq]
      rw [norm_sq_re_im]
      simp [omega3, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    all_goals norm_num
  have hscale : (1 / 3 : ℝ) • (∑ a : Fin 3, ∑ b : Fin 3,
      ((if b = 0 then (if a = 0 then (0 : ℝ) else 9) else 3 : ℝ) : ℂ) • weylBellProj3 a b) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        ((if b = 0 then (if a = 0 then (0 : ℝ) else 3) else 1 : ℝ) : ℂ) • weylBellProj3 a b := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ext p q
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    fin_cases a <;> fin_cases b <;> norm_num
  rw [← hscale]
  exact (GurvitsBarnum.IsSeparable.smul_nonneg (by simpa only [hnorm] using h) (by norm_num))

/-- Canonical 4-point cap template (`{(0,1), (0,2), (1,0), (2,0)}`): weight `5` on the cap,
`1` outside. -/
theorem bellDiag_cap0_sep :
    GurvitsBarnum.IsSeparable
      (∑ a : Fin 3, ∑ b : Fin 3,
        ((if (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0) then (5 : ℝ) else 1 : ℝ) : ℂ) •
          weylBellProj3 a b) := by
  let z : ℂ := ⟨1 / 6, Real.sqrt 11 / 6⟩
  let v : Fin 3 → ℂ := fun k => match k with | 0 => 1 | 1 => z | 2 => z
  have h := bellDiag_separable_of_product v v
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have h11_4 : Real.sqrt 11 ^ 4 = 121 := by
    calc Real.sqrt 11 ^ 4 = (Real.sqrt 11 ^ 2) ^ 2 := by ring
      _ = 121 := by rw [h11]; norm_num
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval (a b : Fin 3) :
      9 * ‖star (weylBellVec3 a b) ⬝ᵥ (fun p => v p.1 * v p.2)‖ ^ 2 =
        if (a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0) then 5 else 1 := by
    rw [dot_bell_factor]
    fin_cases a <;> fin_cases b
    all_goals
      simp only [Fin.sum_univ_three, v, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        star_omega3_pow]
      norm_num only [omega3_pow4_eq, omega3_pow8_eq, omega3_pow2_eq]
      rw [norm_sq_re_im]
      simp [z, omega3]
      ring_nf
      simp only [h11_4, h11, h3]
      norm_num
  simpa only [hval] using h

/-- Parseval identity for `Fin 3` Fourier sums:
`∑ a : Fin 3, ‖∑ k : Fin 3, star (ω_3^{a k}) * f k‖^2 = 3 * ∑ k : Fin 3, ‖f k‖^2`. -/
private theorem parseval_fin3 (f : Fin 3 → ℂ) :
    ∑ a : Fin 3, ‖∑ k : Fin 3, star (omega3 ^ (a.val * k.val)) * f k‖ ^ 2 =
      3 * ∑ k : Fin 3, ‖f k‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow,
    ← Complex.mul_conj', ← Complex.star_def, star_sum, star_mul, star_star]
  have hterm (a : Fin 3) :
      (∑ k : Fin 3, star (omega3 ^ (a.val * k.val)) * f k) *
        (∑ l : Fin 3, star (f l) * omega3 ^ (a.val * l.val)) =
      ∑ k : Fin 3, ∑ l : Fin 3,
        (f k * star (f l)) * omega3 ^ ((2 * k.val + l.val) * a.val) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [star_omega3_pow]
    calc omega3 ^ (2 * (a.val * k.val)) * f k * (star (f l) * omega3 ^ (a.val * l.val))
        = (f k * star (f l)) * (omega3 ^ (2 * k.val * a.val) * omega3 ^ (l.val * a.val)) := by
          rw [show 2 * (a.val * k.val) = 2 * k.val * a.val by ring, mul_comm a.val l.val]
          ring
      _ = (f k * star (f l)) * omega3 ^ ((2 * k.val + l.val) * a.val) := by
          rw [← pow_add, ← add_mul]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hswap (k : Fin 3) :
      ∑ a : Fin 3, ∑ l : Fin 3, (f k * star (f l)) * omega3 ^ ((2 * k.val + l.val) * a.val) =
      ∑ l : Fin 3, (f k * star (f l)) * ∑ a : Fin 3, omega3 ^ ((2 * k.val + l.val) * a.val) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
  simp_rw [hswap, omega3_sum_fin3]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · have hm : (2 * k.val + k.val) % 3 = 0 := by omega
    rw [ite_eq_left hm]; ring
  · intro l _ hl
    have hm : (2 * k.val + l.val) % 3 ≠ 0 := by
      have := k.isLt; have := l.isLt
      intro h; apply hl; exact Fin.ext (by omega)
    simp [hm]
  · intro h; exact absurd (Finset.mem_univ k) h

private noncomputable def triple0X (k : Fin 3) : ℂ :=
  match k with
  | 0 => 1
  | 1 => (((Real.sqrt 5)⁻¹ : ℝ) : ℂ)
  | 2 => ((((Real.sqrt 5)⁻¹ ^ 2 : ℝ) : ℂ))

private noncomputable def triple0Y (k : Fin 3) : ℂ :=
  match k with
  | 0 => 1
  | 1 => ((Real.sqrt 5 : ℝ) : ℂ)
  | 2 => 0

private noncomputable def triple0D (q : Fin 3 × Fin 3) : ℝ :=
  9 * ‖star (weylBellVec3 q.1 q.2) ⬝ᵥ (fun p => triple0X p.1 * triple0Y p.2)‖ ^ 2

private theorem triple0D_b0 (a : Fin 3) : triple0D (a, 0) = if a = 0 then 12 else 3 := by
  unfold triple0D
  rw [dot_bell_factor]
  have hxy1 : triple0X 1 * triple0Y 1 = 1 := by
    change (((Real.sqrt 5)⁻¹ : ℝ) : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ) = 1
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
      Complex.ofReal_one]
  have hsum_eq :
      ∑ k : Fin 3, star (omega3 ^ (a.val * k.val)) *
        (triple0X k * triple0Y ⟨(k.val + (0 : Fin 3).val) % 3, Nat.mod_lt _ (by decide)⟩) =
      1 + star (omega3 ^ a.val) := by
    rw [Fin.sum_univ_three]
    have h0 : (⟨((0 : Fin 3).val + (0 : Fin 3).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 := rfl
    have h1' : (⟨((1 : Fin 3).val + (0 : Fin 3).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 1 := rfl
    have h2' : (⟨((2 : Fin 3).val + (0 : Fin 3).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 2 := rfl
    rw [h0, h1', h2', hxy1]
    simp [triple0X, triple0Y]
  rw [hsum_eq]
  match a with
  | 0 =>
    simp only [Fin.val_zero, pow_zero, star_one, ↓reduceIte]
    rw [norm_sq_re_im]; norm_num
  | 1 =>
    simp only [Fin.val_one, pow_one, star_omega3, show ¬((1 : Fin 3) = 0) by decide, ↓reduceIte]
    rw [omega3_pow2_eq, norm_sq_re_im]
    simp [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  | 2 =>
    simp only [Fin.val_two, star_omega3_pow, show ¬((2 : Fin 3) = 0) by decide, ↓reduceIte]
    norm_num only [omega3_pow4_eq]
    rw [norm_sq_re_im]
    simp [omega3, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

private theorem triple0D_sum_b (b : Fin 3) :
    triple0D (0, b) + triple0D (1, b) + triple0D (2, b) =
      9 * ∑ k : Fin 3, ‖triple0X k * triple0Y ⟨(k.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩‖ ^ 2 := by
  have hparse := parseval_fin3
    (fun k : Fin 3 => triple0X k * triple0Y ⟨(k.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩)
  have hL : triple0D (0, b) + triple0D (1, b) + triple0D (2, b) =
      3 * ∑ a : Fin 3, ‖∑ k : Fin 3, star (omega3 ^ (a.val * k.val)) *
        (triple0X k * triple0Y ⟨(k.val + b.val) % 3, Nat.mod_lt _ (by decide)⟩)‖ ^ 2 := by
    simp only [Fin.sum_univ_three, triple0D, dot_bell_factor]
    ring
  rw [hL, hparse]; ring

private theorem triple0D_sum_b1 :
    triple0D (0, 1) + triple0D (1, 1) + triple0D (2, 1) = 1134 / 25 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hinv5 : ((Real.sqrt 5)⁻¹ : ℝ) ^ 2 = 1 / 5 := by rw [inv_pow, h5]; norm_num
  have hnorm_x0 : ‖triple0X 0‖ ^ 2 = 1 := by simp [triple0X]
  have hnorm_x1 : ‖triple0X 1‖ ^ 2 = 1 / 5 := by
    change ‖(((Real.sqrt 5)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 5
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hinv5]
  have hnorm_x2 : ‖triple0X 2‖ ^ 2 = 1 / 25 := by
    change ‖((((Real.sqrt 5)⁻¹ ^ 2 : ℝ) : ℂ))‖ ^ 2 = 1 / 25
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hinv5]; norm_num
  have hnorm_y0 : ‖triple0Y 0‖ ^ 2 = 1 := by simp [triple0Y]
  have hnorm_y1 : ‖triple0Y 1‖ ^ 2 = 5 := by
    change ‖((Real.sqrt 5 : ℝ) : ℂ)‖ ^ 2 = 5
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), h5]
  have hnorm_y2 : ‖triple0Y 2‖ ^ 2 = 0 := by simp [triple0Y]
  rw [triple0D_sum_b 1, Fin.sum_univ_three]
  have h0 : (⟨((0 : Fin 3).val + (1 : Fin 3).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 1 := rfl
  have h1' : (⟨((1 : Fin 3).val + (1 : Fin 3).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 2 := rfl
  have h2' : (⟨((2 : Fin 3).val + (1 : Fin 3).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 := rfl
  rw [h0, h1', h2']
  simp only [norm_mul, mul_pow, hnorm_x0, hnorm_x1, hnorm_x2, hnorm_y0, hnorm_y1, hnorm_y2]
  norm_num

private theorem triple0D_sum_b2 :
    triple0D (0, 2) + triple0D (1, 2) + triple0D (2, 2) = 18 / 5 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hinv5 : ((Real.sqrt 5)⁻¹ : ℝ) ^ 2 = 1 / 5 := by rw [inv_pow, h5]; norm_num
  have hnorm_x0 : ‖triple0X 0‖ ^ 2 = 1 := by simp [triple0X]
  have hnorm_x1 : ‖triple0X 1‖ ^ 2 = 1 / 5 := by
    change ‖(((Real.sqrt 5)⁻¹ : ℝ) : ℂ)‖ ^ 2 = 1 / 5
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hinv5]
  have hnorm_x2 : ‖triple0X 2‖ ^ 2 = 1 / 25 := by
    change ‖((((Real.sqrt 5)⁻¹ ^ 2 : ℝ) : ℂ))‖ ^ 2 = 1 / 25
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hinv5]; norm_num
  have hnorm_y0 : ‖triple0Y 0‖ ^ 2 = 1 := by simp [triple0Y]
  have hnorm_y1 : ‖triple0Y 1‖ ^ 2 = 5 := by
    change ‖((Real.sqrt 5 : ℝ) : ℂ)‖ ^ 2 = 5
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), h5]
  have hnorm_y2 : ‖triple0Y 2‖ ^ 2 = 0 := by simp [triple0Y]
  rw [triple0D_sum_b 2, Fin.sum_univ_three]
  have h0 : (⟨((0 : Fin 3).val + (2 : Fin 3).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 2 := rfl
  have h1' : (⟨((1 : Fin 3).val + (2 : Fin 3).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 0 := rfl
  have h2' : (⟨((2 : Fin 3).val + (2 : Fin 3).val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = 1 := rfl
  rw [h0, h1', h2']
  simp only [norm_mul, mul_pow, hnorm_x0, hnorm_x1, hnorm_x2, hnorm_y0, hnorm_y1, hnorm_y2]
  norm_num

private theorem triple0_comb (f : Fin 3 × Fin 3 → ℝ)
    (hf0 : ∀ a : Fin 3, f (a, 0) = if a = 0 then 12 else 3)
    (hf1 : f (0, 1) + f (1, 1) + f (2, 1) = 1134 / 25)
    (hf2 : f (0, 2) + f (1, 2) + f (2, 2) = 18 / 5) :
    (25 / 9 : ℝ) •
      ((∑ a : Fin 3, ∑ b : Fin 3, (f (a, b) : ℂ) • weylBellProj3 a b) +
       (∑ a : Fin 3, ∑ b : Fin 3, (f (shearEquiv.symm (a, b)) : ℂ) • weylBellProj3 a b) +
       (∑ a : Fin 3, ∑ b : Fin 3, (f (shearEquiv.symm (shearEquiv.symm (a, b))) : ℂ) •
          weylBellProj3 a b)) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        ((if b = 0 then (if a = 0 then (100 : ℝ) else 25)
          else if b = 1 then 126 else 10 : ℝ) : ℂ) • weylBellProj3 a b := by
  simp only [← Finset.sum_add_distrib, ← add_smul]
  ext p q
  simp only [Matrix.smul_apply, Matrix.sum_apply, Complex.real_smul, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_mul]
  congr 2
  match b, a with
  | 0, 0 => simp [shearEquiv, hf0]; norm_num
  | 0, 1 => simp [shearEquiv, hf0]; norm_num
  | 0, 2 => simp [shearEquiv, hf0]; norm_num
  | 1, 0 => change (25 / 9 : ℝ) * (f (0, 1) + f (1, 1) + f (2, 1)) = 126; linarith [hf1]
  | 1, 1 => change (25 / 9 : ℝ) * (f (1, 1) + f (2, 1) + f (0, 1)) = 126; linarith [hf1]
  | 1, 2 => change (25 / 9 : ℝ) * (f (2, 1) + f (0, 1) + f (1, 1)) = 126; linarith [hf1]
  | 2, 0 => change (25 / 9 : ℝ) * (f (0, 2) + f (2, 2) + f (1, 2)) = 10; linarith [hf2]
  | 2, 1 => change (25 / 9 : ℝ) * (f (1, 2) + f (0, 2) + f (2, 2)) = 10; linarith [hf2]
  | 2, 2 => change (25 / 9 : ℝ) * (f (2, 2) + f (1, 2) + f (0, 2)) = 10; linarith [hf2]

/-- Canonical shear-averaged triple+singleton template:
weight `100` on `(0,0)`, `25` on `(1,0),(2,0)`, `126` on `b = 1`, `10` on `b = 2`. -/
theorem bellDiag_triple0_sep :
    GurvitsBarnum.IsSeparable
      (∑ a : Fin 3, ∑ b : Fin 3,
        ((if b = 0 then (if a = 0 then (100 : ℝ) else 25)
          else if b = 1 then 126 else 10 : ℝ) : ℂ) • weylBellProj3 a b) := by
  have h0 : GurvitsBarnum.IsSeparable
      (∑ a : Fin 3, ∑ b : Fin 3, (triple0D (a, b) : ℂ) • weylBellProj3 a b) :=
    bellDiag_separable_of_product triple0X triple0Y
  have h1 : GurvitsBarnum.IsSeparable
      (∑ a : Fin 3, ∑ b : Fin 3, (triple0D (shearEquiv.symm (a, b)) : ℂ) • weylBellProj3 a b) :=
    bellDiag_separable_shear (c := triple0D) h0
  have h2 : GurvitsBarnum.IsSeparable
      (∑ a : Fin 3, ∑ b : Fin 3,
        (triple0D (shearEquiv.symm (shearEquiv.symm (a, b))) : ℂ) • weylBellProj3 a b) :=
    bellDiag_separable_shear (c := fun q => triple0D (shearEquiv.symm q)) h1
  have hsum := (h0.add h1).add h2
  rw [← triple0_comb triple0D triple0D_b0 triple0D_sum_b1 triple0D_sum_b2]
  exact hsum.smul_nonneg (by norm_num : (0 : ℝ) ≤ 25 / 9)

/-- First-order wrapper for Bell-diagonal separability to prevent higher-order `isDefEq`
unfolding of `weylBellProj3` during iterated `ASL(2, 3)` compositions. -/
def bellDiagSep (c : Fin 3 × Fin 3 → ℝ) : Prop :=
  GurvitsBarnum.IsSeparable
    (∑ a : Fin 3, ∑ b : Fin 3, (c (a, b) : ℂ) • weylBellProj3 a b)

theorem bellDiagSep_nonneg {W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ}
    (hW : IsProductPositive W) {c : Fin 3 × Fin 3 → ℝ} (h : bellDiagSep c) :
    0 ≤ ∑ q : Fin 3 × Fin 3, c q * bellWeights W q :=
  bellWeights_nonneg_of_separable hW h

theorem bellDiagSep_trans (da db : Fin 3) {c : Fin 3 × Fin 3 → ℝ} (h : bellDiagSep c) :
    bellDiagSep (fun q => c ((transEquiv da db).symm q)) :=
  bellDiag_separable_trans da db h

theorem bellDiagSep_fourier {c : Fin 3 × Fin 3 → ℝ} (h : bellDiagSep c) :
    bellDiagSep (fun q => c (fourierEquiv.symm q)) :=
  bellDiag_separable_fourier h

theorem bellDiagSep_shear {c : Fin 3 × Fin 3 → ℝ} (h : bellDiagSep c) :
    bellDiagSep (fun q => c (shearEquiv.symm q)) :=
  bellDiag_separable_shear h

theorem bellDiagSep_line0 :
    bellDiagSep (fun q => if q.2 = 0 then (3 : ℝ) else 0) :=
  bellDiag_line0_sep

theorem bellDiagSep_pair0 :
    bellDiagSep (fun q => if q.2 = 0 then (if q.1 = 0 then (0 : ℝ) else 3) else 1) :=
  bellDiag_pair0_sep

theorem bellDiagSep_cap0 :
    bellDiagSep (fun q => if (q.1 = 0 ∧ q.2 ≠ 0) ∨ (q.2 = 0 ∧ q.1 ≠ 0) then (5 : ℝ) else 1) :=
  bellDiag_cap0_sep

theorem bellDiagSep_triple0 :
    bellDiagSep (fun q =>
      if q.2 = 0 then (if q.1 = 0 then (100 : ℝ) else 25) else if q.2 = 1 then 126 else 10) :=
  bellDiag_triple0_sep

end OpenQuantumProblem15.Bell3
end
