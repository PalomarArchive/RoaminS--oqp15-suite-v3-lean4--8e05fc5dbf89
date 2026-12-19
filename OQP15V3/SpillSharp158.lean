module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.SpillBound
public import OQP15V3.PeakLower
public import OQP15V3.Align
public import OQP15V3.Blocks
public import OQP15V3.RankTwoBase
public import OQP15V3.GB.Contraction

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix

namespace OpenQuantumProblem15.Spill158

open PurityContact Blocks MinorCost Radial Design Spill
open Compress (total paired total_nonneg)
open _root_.OpenQuantumProblem15.Maximal
open _root_.GurvitsBarnum.Contr

/-! ## Section 1: Sharp Peak Lower Bound `1 - E ≤ n * c` (`PROOF_v158.md §1`) -/

private theorem block_psd_of_bp {n m : ℕ} {W : State n m}
    (hw : IsProductPositive W) (y : Fin m → ℂ) : (block W y y).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · ext p q
    simp only [conjTranspose_apply, block, br, Compress.piece, dotProduct, mulVec, Pi.star_apply,
      star_sum, star_mul, star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [← hw.1.apply (p, r) (q, s)]; ring
  · have he : star x ⬝ᵥ block W y y *ᵥ x = L W x y x y := by
      simp only [block, br, Compress.piece, L, GurvitsBarnum.kroneckerVec, dotProduct, mulVec,
        Pi.star_apply, Fintype.sum_prod_type, star_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => by ring
    rw [he]
    have hre : 0 ≤ (L W x y x y).re := hw.2 x y
    have him : (L W x y x y).im = 0 := by
      have hsym : star (L W x y x y) = L W x y x y := by
        simp only [L, dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [← hw.1.apply p q]; ring
      have h := congrArg Complex.im hsym
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

/-- For a `2 × 2` Hermitian minor `0 ≤ [[α, z], [z^*, β]] ≤ c I`, we have `‖z‖ ≤ c / 2`. -/
private theorem offdiag_le_half_peak {n m : ℕ} {W : State n m} {o : Fin n} {b : Fin m}
    (hw : IsProductPositive W) (hp : Peaked W o b)
    (i j : Fin n) (hij : i ≠ j) (y : Fin m → ℂ) :
    ‖star y ⬝ᵥ (Blocks.piece W i j) *ᵥ y‖ ≤ ((W (o, b) (o, b)).re / 2) * vn y ^ 2 := by
  let c : ℝ := (W (o, b) (o, b)).re
  let M : Sq n := block W y y
  have hM_psd : M.PosSemidef := block_psd_of_bp hw y
  let D : State n m := (c : ℂ) • (1 : State n m) - W
  have hD_bp : IsProductPositive D := upper_bp hw.1 hp
  let N : Sq n := block D y y
  have hN_psd : N.PosSemidef := block_psd_of_bp hD_bp y
  have hN_eq (p q : Fin n) : N p q = (if p = q then (c : ℂ) * ((vn y ^ 2 : ℝ) : ℂ) else 0) - M p q := by
    have hpc (X : State n m) (a b' : Fin n) (r s : Fin m) : Compress.piece X a b' r s = X (a, r) (b', s) := rfl
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, N, M, block, br]
      have h1 : star y ⬝ᵥ Compress.piece D p p *ᵥ y =
          (c : ℂ) * (star y ⬝ᵥ y) - star y ⬝ᵥ Compress.piece W p p *ᵥ y := by
        simp only [dotProduct, mulVec, Pi.star_apply, hpc, D, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, Prod.mk.injEq, true_and, sub_mul, Finset.sum_sub_distrib,
          mul_sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single r]
        · simp; ring
        · intro s _ hs; simp [Ne.symm hs]
        · intro hc; exact absurd (Finset.mem_univ r) hc
      rw [h1, star_dot_self_eq y]
    · simp only [hpq, ↓reduceIte, zero_sub, N, M, block, br]
      simp only [dotProduct, mulVec, Pi.star_apply, hpc, D, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Prod.mk.injEq, hpq, false_and, ↓reduceIte, mul_zero,
        zero_sub, neg_mul, mul_neg, Finset.sum_neg_distrib]
  -- Extract 2×2 PSD bounds `2 ‖M i j‖ ≤ (M i i).re + (M j j).re` and `2 ‖N i j‖ ≤ (N i i).re + (N j j).re`.
  have hpsd2 (A : Sq n) (hA : A.PosSemidef) :
      2 * ‖A i j‖ ≤ (A i i).re + (A j j).re := by
    by_cases hz : A i j = 0
    · rw [hz, norm_zero, mul_zero]
      exact add_nonneg (Complex.nonneg_iff.mp (hA.diag_nonneg (i := i))).1
        (Complex.nonneg_iff.mp (hA.diag_nonneg (i := j))).1
    let w : ℂ := -A i j / ((‖A i j‖ : ℝ) : ℂ)
    have hw_u : star w * w = 1 := by
      have hn : ‖A i j‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have hwn : ‖w‖ = 1 := by
        dsimp only [w]
        rw [norm_div, norm_neg, Complex.norm_of_nonneg (norm_nonneg _), div_self hn]
      rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, hwn]
      simp
    have hw_mul : star w * A i j = ((-‖A i j‖ : ℝ) : ℂ) := by
      have hn : ‖A i j‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      dsimp only [w]
      rw [star_div₀, star_neg, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, neg_mul,
        mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, sq, Complex.ofReal_mul, Complex.ofReal_neg]
      field_simp [Complex.ofReal_ne_zero.mpr hn]
    let x : Fin n → ℂ := fun k => if k = i then w else if k = j then 1 else 0
    have hq := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)).1
    have hquad : (star x ⬝ᵥ A *ᵥ x).re = (A i i).re + (A j j).re - 2 * ‖A i j‖ := by
      have hS : ∀ f : Fin n → ℂ, (∀ k, k ≠ i → k ≠ j → f k = 0) →
          ∑ k : Fin n, f k = f i + f j := fun f hf => by
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin n)))
          (fun k _ hk => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            exact hf k hk.1 hk.2), Finset.sum_pair hij]
      have htot : star x ⬝ᵥ A *ᵥ x =
          (star w * w) * A i i + A j j + (star w * A i j + star (star w * A i j)) := by
        simp only [dotProduct, mulVec, Pi.star_apply]
        rw [hS _ (fun k h1 h2 => by simp [x, h1, h2])]
        have h1 (k : Fin n) : ∑ l : Fin n, A k l * x l = A k i * w + A k j := by
          rw [hS _ (fun l h1 h2 => by simp [x, h1, h2])]
          simp [x, hij.symm]
        rw [h1 i, h1 j]
        simp only [x, ↓reduceIte, hij.symm, star_one, one_mul, star_mul, star_star]
        have hh := hA.isHermitian.apply j i
        rw [← hh]
        ring
      rw [htot, hw_u, one_mul, hw_mul, Complex.add_re, Complex.add_re, Complex.add_re,
        Complex.star_def, Complex.conj_re, Complex.ofReal_re]
      ring
    linarith only [hq, hquad]
  have h1 := hpsd2 M hM_psd
  have h2 := hpsd2 N hN_psd
  have hNij : ‖N i j‖ = ‖M i j‖ := by rw [hN_eq i j]; simp [hij]
  have hNii : (N i i).re = c * vn y ^ 2 - (M i i).re := by
    rw [hN_eq i i]; simp only [↓reduceIte, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hNjj : (N j j).re = c * vn y ^ 2 - (M j j).re := by
    rw [hN_eq j j]; simp only [↓reduceIte, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hNij, hNii, hNjj] at h2
  change ‖M i j‖ ≤ (c / 2) * vn y ^ 2
  linarith only [h1, h2]

/-- Operator-norm bound `Bdd c (piece W i j)` for every block `i, j` of a peaked BP witness `W`. -/
private theorem bdd_piece_of_peaked {n m : ℕ} {W : State n m} {o : Fin n} {b : Fin m}
    (hw : IsProductPositive W) (hp : Peaked W o b) (i j : Fin n) :
    Bdd (W (o, b) (o, b)).re (Blocks.piece W i j) := by
  let c : ℝ := (W (o, b) (o, b)).re
  have hc_nn : 0 ≤ c := (Complex.nonneg_iff.mp ((piece_pos hw o).diag_nonneg (i := b))).1
  intro u v
  by_cases hu : vn u = 0
  · have hu0 : u = 0 := by
      have h : (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin m)) = 0 := norm_eq_zero.mp hu
      funext k; exact congrFun (congrArg WithLp.ofLp h) k
    rw [hu0]; simp only [star_zero, zero_dotProduct, norm_zero]
    exact mul_nonneg (mul_nonneg hc_nn (vn_nonneg _)) (vn_nonneg _)
  by_cases hv : vn v = 0
  · have hv0 : v = 0 := by
      have h : (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin m)) = 0 := norm_eq_zero.mp hv
      funext k; exact congrFun (congrArg WithLp.ofLp h) k
    rw [hv0]; simp only [Matrix.mulVec_zero, dotProduct_zero, norm_zero]
    exact mul_nonneg (mul_nonneg hc_nn (vn_nonneg _)) (vn_nonneg _)
  have hup : 0 < vn u := lt_of_le_of_ne (vn_nonneg u) (Ne.symm hu)
  have hvp : 0 < vn v := lt_of_le_of_ne (vn_nonneg v) (Ne.symm hv)
  let u' : Fin m → ℂ := (((vn u)⁻¹ : ℝ) : ℂ) • u
  let v' : Fin m → ℂ := (((vn v)⁻¹ : ℝ) : ℂ) • v
  have hun : vn u' ^ 2 = 1 := by
    have h1 : vn u' = 1 := by
      rw [vn_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hup.le),
        inv_mul_cancel₀ hup.ne']
    rw [h1, one_pow]
  have hvn : vn v' ^ 2 = 1 := by
    have h1 : vn v' = 1 := by
      rw [vn_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hvp.le),
        inv_mul_cancel₀ hvp.ne']
    rw [h1, one_pow]
  have hunit : ‖star u' ⬝ᵥ Blocks.piece W i j *ᵥ v'‖ ≤ c := by
    by_cases hij : i = j
    · subst hij
      have hP := piece_pos hw i
      have hdiag (z : Fin m → ℂ) : (star z ⬝ᵥ Blocks.piece W i i *ᵥ z).re ≤ c * vn z ^ 2 := by
        have hD := piece_pos (upper_bp hw.1 hp) i
        have hq := (Complex.nonneg_iff.mp (hD.dotProduct_mulVec_nonneg z)).1
        have he : Blocks.piece ((c : ℂ) • (1 : State n m) - W) i i =
            (c : ℂ) • (1 : Sq m) - Blocks.piece W i i := by
          ext r s : 2; simp [Blocks.piece, Matrix.one_apply]
        rw [he, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, star_dot_self_eq z, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re] at hq
        linarith only [hq]
      by_cases hz : star u' ⬝ᵥ Blocks.piece W i i *ᵥ v' = 0
      · rw [hz, norm_zero]; exact hc_nn
      let w : ℂ := -(star u' ⬝ᵥ Blocks.piece W i i *ᵥ v') / ((‖star u' ⬝ᵥ Blocks.piece W i i *ᵥ v'‖ : ℝ) : ℂ)
      have hwn : ‖w‖ = 1 := by
        have hn : ‖star u' ⬝ᵥ Blocks.piece W i i *ᵥ v'‖ ≠ 0 := norm_ne_zero_iff.mpr hz
        dsimp only [w]
        rw [norm_div, norm_neg, Complex.norm_of_nonneg (norm_nonneg _), div_self hn]
      have hwu : star w * w = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, hwn]; simp
      have hwmul : star w * (star u' ⬝ᵥ Blocks.piece W i i *ᵥ v') =
          ((-‖star u' ⬝ᵥ Blocks.piece W i i *ᵥ v'‖ : ℝ) : ℂ) := by
        have hn : ‖star u' ⬝ᵥ Blocks.piece W i i *ᵥ v'‖ ≠ 0 := norm_ne_zero_iff.mpr hz
        dsimp only [w]
        rw [star_div₀, star_neg, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
          neg_mul, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, sq, Complex.ofReal_mul,
          Complex.ofReal_neg]
        field_simp [Complex.ofReal_ne_zero.mpr hn]
      have hq := (Complex.nonneg_iff.mp (hP.dotProduct_mulVec_nonneg (w • u' + v'))).1
      have hsym : star v' ⬝ᵥ Blocks.piece W i i *ᵥ u' = star (star u' ⬝ᵥ Blocks.piece W i i *ᵥ v') := by
        simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, star_star, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [← hP.isHermitian.apply r s, star_star]; ring
      have hexp : (star (w • u' + v') ⬝ᵥ Blocks.piece W i i *ᵥ (w • u' + v')).re =
          (star u' ⬝ᵥ Blocks.piece W i i *ᵥ u').re + (star v' ⬝ᵥ Blocks.piece W i i *ᵥ v').re -
            2 * ‖star u' ⬝ᵥ Blocks.piece W i i *ᵥ v'‖ := by
        rw [mulVec_add, mulVec_smul, star_add, star_smul, add_dotProduct, dotProduct_add,
          dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc (star w), hwu, one_mul,
          hsym, show w * star (star u' ⬝ᵥ Blocks.piece W i i *ᵥ v') =
            star (star w * (star u' ⬝ᵥ Blocks.piece W i i *ᵥ v')) by rw [star_mul, star_star, mul_comm],
          hwmul]
        simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.ofReal_re]
        ring
      have hdu := hdiag u'; rw [hun, mul_one] at hdu
      have hdv := hdiag v'; rw [hvn, mul_one] at hdv
      linarith only [hq, hexp, hdu, hdv]
    · let A := Blocks.piece W i j
      have hpol : (4 : ℂ) * (star u' ⬝ᵥ A *ᵥ v') =
          (star (u' + v') ⬝ᵥ A *ᵥ (u' + v')) -
          (star (u' - v') ⬝ᵥ A *ᵥ (u' - v')) -
          Complex.I * (star (u' + Complex.I • v') ⬝ᵥ A *ᵥ (u' + Complex.I • v')) +
          Complex.I * (star (u' - Complex.I • v') ⬝ᵥ A *ᵥ (u' - Complex.I • v')) := by
        simp only [mulVec_add, mulVec_sub, mulVec_smul, star_add, star_sub, star_smul,
          add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.star_def, Complex.conj_I]
        ring_nf
        rw [Complex.I_sq]
        ring
      have hnorm4 : 4 * ‖star u' ⬝ᵥ A *ᵥ v'‖ ≤
          ‖star (u' + v') ⬝ᵥ A *ᵥ (u' + v')‖ +
          ‖star (u' - v') ⬝ᵥ A *ᵥ (u' - v')‖ +
          ‖star (u' + Complex.I • v') ⬝ᵥ A *ᵥ (u' + Complex.I • v')‖ +
          ‖star (u' - Complex.I • v') ⬝ᵥ A *ᵥ (u' - Complex.I • v')‖ := by
        have h1 : 4 * ‖star u' ⬝ᵥ A *ᵥ v'‖ = ‖(4 : ℂ) * (star u' ⬝ᵥ A *ᵥ v')‖ := by
          rw [norm_mul]; norm_num
        have ht1 := norm_add_le
          (star (u' + v') ⬝ᵥ A *ᵥ (u' + v') - star (u' - v') ⬝ᵥ A *ᵥ (u' - v') -
            Complex.I * (star (u' + Complex.I • v') ⬝ᵥ A *ᵥ (u' + Complex.I • v')))
          (Complex.I * (star (u' - Complex.I • v') ⬝ᵥ A *ᵥ (u' - Complex.I • v')))
        have ht2 := norm_sub_le
          (star (u' + v') ⬝ᵥ A *ᵥ (u' + v') - star (u' - v') ⬝ᵥ A *ᵥ (u' - v'))
          (Complex.I * (star (u' + Complex.I • v') ⬝ᵥ A *ᵥ (u' + Complex.I • v')))
        have ht3 := norm_sub_le
          (star (u' + v') ⬝ᵥ A *ᵥ (u' + v'))
          (star (u' - v') ⬝ᵥ A *ᵥ (u' - v'))
        have hi1 : ‖Complex.I * (star (u' + Complex.I • v') ⬝ᵥ A *ᵥ (u' + Complex.I • v'))‖ =
            ‖star (u' + Complex.I • v') ⬝ᵥ A *ᵥ (u' + Complex.I • v')‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
        have hi2 : ‖Complex.I * (star (u' - Complex.I • v') ⬝ᵥ A *ᵥ (u' - Complex.I • v'))‖ =
            ‖star (u' - Complex.I • v') ⬝ᵥ A *ᵥ (u' - Complex.I • v')‖ := by
          rw [norm_mul, Complex.norm_I, one_mul]
        rw [h1, hpol]
        linarith only [ht1, ht2, ht3, hi1, hi2]
      have hb1 := offdiag_le_half_peak hw hp i j hij (u' + v')
      have hb2 := offdiag_le_half_peak hw hp i j hij (u' - v')
      have hb3 := offdiag_le_half_peak hw hp i j hij (u' + Complex.I • v')
      have hb4 := offdiag_le_half_peak hw hp i j hij (u' - Complex.I • v')
      have hpar1 : vn (u' + v') ^ 2 + vn (u' - v') ^ 2 = 2 * (vn u' ^ 2 + vn v' ^ 2) := by
        simp only [vn_sq, star_add, star_sub, add_dotProduct, sub_dotProduct,
          dotProduct_add, dotProduct_sub, Complex.add_re, Complex.sub_re]
        ring
      have hpar2 : vn (u' + Complex.I • v') ^ 2 + vn (u' - Complex.I • v') ^ 2 =
          2 * (vn u' ^ 2 + vn v' ^ 2) := by
        have h : star (u' + Complex.I • v') ⬝ᵥ (u' + Complex.I • v') +
            star (u' - Complex.I • v') ⬝ᵥ (u' - Complex.I • v') =
            2 * (star u' ⬝ᵥ u' + star v' ⬝ᵥ v') := by
          simp only [star_add, star_sub, star_smul, add_dotProduct, sub_dotProduct,
            dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
            Complex.star_def, Complex.conj_I]
          ring_nf; rw [Complex.I_sq]; ring
        have hre := congrArg Complex.re h
        simp only [Complex.add_re, show (2 : ℂ) = ((2 : ℝ) : ℂ) from by norm_num,
          Complex.re_ofReal_mul] at hre
        rw [vn_sq, vn_sq, vn_sq, vn_sq]
        exact hre
      dsimp only [A] at hnorm4
      have htot : (W (o, b) (o, b)).re / 2 * vn (u' + v') ^ 2 +
          (W (o, b) (o, b)).re / 2 * vn (u' - v') ^ 2 +
          (W (o, b) (o, b)).re / 2 * vn (u' + Complex.I • v') ^ 2 +
          (W (o, b) (o, b)).re / 2 * vn (u' - Complex.I • v') ^ 2 = 4 * c := by
        have h1 : (W (o, b) (o, b)).re / 2 * vn (u' + v') ^ 2 +
            (W (o, b) (o, b)).re / 2 * vn (u' - v') ^ 2 =
            c / 2 * (vn (u' + v') ^ 2 + vn (u' - v') ^ 2) := by dsimp only [c]; ring
        have h2 : (W (o, b) (o, b)).re / 2 * vn (u' + Complex.I • v') ^ 2 +
            (W (o, b) (o, b)).re / 2 * vn (u' - Complex.I • v') ^ 2 =
            c / 2 * (vn (u' + Complex.I • v') ^ 2 + vn (u' - Complex.I • v') ^ 2) := by dsimp only [c]; ring
        rw [add_assoc, h1, h2, hpar1, hpar2, hun, hvn]
        ring
      linarith only [hnorm4, hb1, hb2, hb3, hb4, htot]
  have hscale : star u ⬝ᵥ Blocks.piece W i j *ᵥ v =
      ((vn u * vn v : ℝ) : ℂ) * (star u' ⬝ᵥ Blocks.piece W i j *ᵥ v') := by
    simp only [u', v', star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hup.ne', Complex.ofReal_ne_zero.mpr hvp.ne']
  rw [hscale, norm_mul, Complex.norm_of_nonneg (mul_nonneg hup.le hvp.le)]
  calc vn u * vn v * ‖star u' ⬝ᵥ Blocks.piece W i j *ᵥ v'‖
      ≤ vn u * vn v * c := mul_le_mul_of_nonneg_left hunit (mul_nonneg hup.le hvp.le)
    _ = c * vn u * vn v := by ring

/-- Sharp peak lower bound `1 - E ≤ n * c` (`PROOF_v158.md §1`). -/
theorem peak_lower_158 {n m : ℕ} (hm : 0 < m)
    {W : State n m} {o : Fin n} {b : Fin m}
    (hw : IsProductPositive W) (ht : W.trace = 1) (hp : Peaked W o b) :
    (W * W).trace.re ≤ (n : ℝ) * (W (o, b) (o, b)).re := by
  let c : ℝ := (W (o, b) (o, b)).re
  have hc_nn : 0 ≤ c := (Complex.nonneg_iff.mp ((piece_pos hw o).diag_nonneg (i := b))).1
  have hblock (i j : Fin n) : F2 (Blocks.piece W i j) ≤
      c * (Real.sqrt (blockTr W i) * Real.sqrt (blockTr W j)) := by
    have hai := blockTr_pos hw i
    have haj := blockTr_pos hw j
    by_cases hc0 : c = 0
    · have hbdd := bdd_piece_of_peaked hw hp i j
      have h0 : Blocks.piece W i j = 0 := by
        ext r s
        have h := hbdd (Pi.single r 1) (Pi.single s 1)
        have hv1 : vn (Pi.single r (1 : ℂ) : Fin m → ℂ) = 1 := by
          apply (sq_eq_sq₀ (vn_nonneg _) zero_le_one).mp
          rw [vn_sq, one_pow]
          simp [dotProduct, Pi.single_apply]
        have hv2 : vn (Pi.single s (1 : ℂ) : Fin m → ℂ) = 1 := by
          apply (sq_eq_sq₀ (vn_nonneg _) zero_le_one).mp
          rw [vn_sq, one_pow]
          simp [dotProduct, Pi.single_apply]
        have hent : star (Pi.single r (1 : ℂ)) ⬝ᵥ Blocks.piece W i j *ᵥ Pi.single s (1 : ℂ) =
            Blocks.piece W i j r s := by
          simp [dotProduct, mulVec, Pi.single_apply, apply_ite (star : ℂ → ℂ)]
        rw [hent, hv1, hv2, mul_one, mul_one, show (W (o, b) (o, b)).re = c from rfl, hc0] at h
        exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
      rw [h0, show F2 (0 : Sq m) = 0 by simp [F2], hc0, zero_mul]
    · have hc_pos : 0 < c := lt_of_le_of_ne hc_nn (Ne.symm hc0)
      by_cases hij : i = j
      · subst hij
        rw [Real.mul_self_sqrt hai]
        have hpr := Band.peak_row hw hp i
        unfold debt at hpr
        linarith only [hpr]
      · have hbdd := bdd_piece_of_peaked hw hp i j
        have hbddH : Bdd c (Blocks.piece W i j)ᴴ := by
          intro u v
          have h := hbdd v u
          have he : star u ⬝ᵥ (Blocks.piece W i j)ᴴ *ᵥ v = star (star v ⬝ᵥ Blocks.piece W i j *ᵥ u) := by
            simp only [dotProduct, mulVec, Pi.star_apply, conjTranspose_apply, star_sum,
              star_mul, star_star, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          rw [he, norm_star]
          linarith only [h, show c * vn v * vn u = c * vn u * vn v by ring]
        have hbdd1 : Bdd 1 (((c⁻¹ : ℝ) : ℂ) • (Blocks.piece W i j)ᴴ) := by
          have h := bdd_smul c⁻¹ (inv_nonneg.mpr hc_pos.le) hbddH
          rwa [inv_mul_cancel₀ hc_pos.ne'] at h
        have hcp := choi_pair hm hw hbdd1 hij
        have htr : (Blocks.piece W i j * (((c⁻¹ : ℝ) : ℂ) • (Blocks.piece W i j)ᴴ)).trace.re =
            c⁻¹ * F2 (Blocks.piece W i j) := by
          rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, F2_trace]
        rw [htr] at hcp
        have hsq_le : (F2 (Blocks.piece W i j)) ^ 2 ≤
            (c * (Real.sqrt (blockTr W i) * Real.sqrt (blockTr W j))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hai, Real.sq_sqrt haj]
          have h1 := mul_le_mul_of_nonneg_left hcp (sq_nonneg c)
          have h2 : c ^ 2 * (c⁻¹ * F2 (Blocks.piece W i j)) ^ 2 = (F2 (Blocks.piece W i j)) ^ 2 := by
            rw [mul_pow, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hc_pos.ne'), one_mul]
          linarith only [h1, h2]
        exact le_of_sq_le_sq hsq_le (by positivity)
  have hsum_sq : (W * W).trace.re = ∑ i : Fin n, ∑ j : Fin n, F2 (Blocks.piece W i j) := by
    have h1 : (W * W).trace.re = F2 W := by
      rw [← F2_trace, hw.1.eq]
    rw [h1]
    unfold F2 Blocks.piece
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hcs : (∑ i : Fin n, Real.sqrt (blockTr W i)) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, blockTr W i := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun i => Real.sqrt (blockTr W i))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    have hsq : ∑ i : Fin n, (Real.sqrt (blockTr W i)) ^ 2 = ∑ i : Fin n, blockTr W i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (blockTr_pos hw i)
    rwa [hsq] at h
  have htr_sum : ∑ i : Fin n, blockTr W i = 1 := by
    rw [blockTr_sum, ht, Complex.one_re]
  rw [hsum_sq]
  calc ∑ i : Fin n, ∑ j : Fin n, F2 (Blocks.piece W i j)
      ≤ ∑ i : Fin n, ∑ j : Fin n, c * (Real.sqrt (blockTr W i) * Real.sqrt (blockTr W j)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hblock i j
    _ = c * (∑ i : Fin n, Real.sqrt (blockTr W i)) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ c * ((n : ℝ) * 1) := mul_le_mul_of_nonneg_left (by rwa [htr_sum] at hcs) hc_nn
    _ = (n : ℝ) * c := by ring

/-! ## Section 2: Sharp `±3π/4` + Golden-Ratio Frequency Bound (`PROOF_v158.md §1`) -/

/-- Exact `±3π/4` angular average for a nonnegative bidegree-(2,2) polynomial `F`:
`√2 ‖L r^3 + K r‖ ≤ (α r^4 + β r^2 + γ).re` for every `r : ℝ`. -/
private theorem mode_bound_sharp (a b c d e f g k p q r s : ℂ)
    (F : ℂ → ℂ) (hpos : ∀ t, 0 ≤ F t)
    (hF : ∀ t, F t = poly a 0 0 b t * poly c d e f t - poly 0 g k p t * poly 0 q r s t)
    (ρ : ℝ) :
    let α : ℂ := a * c
    let β : ℂ := a * f + b * c - g * r - k * q
    let γ : ℂ := b * f - p * s
    let L : ℂ := a * e
    let K : ℂ := b * e - k * s - p * r
    Real.sqrt 2 * ‖L * (ρ : ℂ) ^ 3 + K * (ρ : ℂ)‖ ≤
      (α * (ρ : ℂ) ^ 4 + β * (ρ : ℂ) ^ 2 + γ).re := by
  intro α β γ L K
  let M : ℂ := α * (ρ : ℂ) ^ 4 + β * (ρ : ℂ) ^ 2 + γ
  let c1' : ℂ := L * (ρ : ℂ) ^ 3 + K * (ρ : ℂ)
  let c1 : ℂ := (a * d) * (ρ : ℂ) ^ 3 + (b * d - g * s - p * q) * (ρ : ℂ)
  let c2 : ℂ := -(g * q) * (ρ : ℂ) ^ 2
  let c2' : ℂ := -(k * r) * (ρ : ℂ) ^ 2
  -- Laurent expansion of `F (ρ * u)` for any unit complex number `u` (`u * star u = 1`).
  have hlaurent (u : ℂ) (hu : u * star u = 1) :
      F ((ρ : ℂ) * u) = M + c1 * u + c1' * star u + c2 * u ^ 2 + c2' * (star u) ^ 2 := by
    rw [hF]
    simp only [poly, zero_mul, zero_add, add_zero, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hu' : (starRingEnd ℂ) u * u = 1 := by rw [mul_comm]; exact hu
    dsimp only [M, c1, c1', c2, c2', α, β, γ, L, K]
    linear_combination
      (a * c * (ρ : ℂ) ^ 4 * (u * (starRingEnd ℂ) u + 1) +
        (a * f + b * c - g * r - k * q) * (ρ : ℂ) ^ 2 +
        a * d * (ρ : ℂ) ^ 3 * u + a * e * (ρ : ℂ) ^ 3 * (starRingEnd ℂ) u) * hu'
  -- Reality of `F` forces `c1 = star c1'`.
  have hc1_conj : c1 = star c1' := by
    have hmode_eq : mode F ρ = 4 * c1' := by
      have hm1 : mode F ρ = mode (fun t => poly a 0 0 b t * poly c d e f t) ρ -
          mode (fun t => poly 0 g k p t * poly 0 q r s t) ρ := by
        simp only [mode, hF, mul_sub, Finset.sum_sub_distrib]
      rw [hm1, mode_product, mode_product]
      dsimp only [c1', L, K]; ring
    have hstar_mode : star (mode F ρ) = ∑ j : Fin 4, star (phase j) * F ((ρ : ℂ) * phase j) := by
      simp only [mode, star_sum, star_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hreal : star (F ((ρ : ℂ) * phase j)) = F ((ρ : ℂ) * phase j) := by
        have h := Complex.nonneg_iff.mp (hpos ((ρ : ℂ) * phase j))
        exact Complex.ext rfl (by simp [← h.2])
      rw [hreal, mul_comm]
    have hunit_ph (j : Fin 4) : phase j * star (phase j) = 1 := Design.unit j
    have hsum_c1 : ∑ j : Fin 4, star (phase j) * F ((ρ : ℂ) * phase j) = 4 * c1 := by
      have hsub (j : Fin 4) := hlaurent (phase j) (hunit_ph j)
      simp_rw [hsub]
      norm_num [Fin.sum_univ_succ, phase, Complex.star_def]
      ring_nf
      norm_num [Complex.I_sq, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq, neg_one_mul],
        show Complex.I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num]
      ring
    have h4 : (4 : ℂ) * c1 = (4 : ℂ) * star c1' := by
      rw [← hsum_c1, ← hstar_mode, hmode_eq, star_mul]
      simp [mul_comm]
    exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h4
  have hM_re_nn : 0 ≤ M.re := by
    have hmean : mean F ρ = 4 * M := by
      have hm1 : mean F ρ = mean (fun t => poly a 0 0 b t * poly c d e f t) ρ -
          mean (fun t => poly 0 g k p t * poly 0 q r s t) ρ := by
        simp only [mean, hF, Finset.sum_sub_distrib]
      rw [hm1, mean_product, mean_product]
      dsimp only [M, α, β, γ]; ring
    have hnn : 0 ≤ (mean F ρ).re := by
      rw [mean, Complex.re_sum]
      exact Finset.sum_nonneg fun j _ => (Complex.nonneg_iff.mp (hpos _)).1
    rw [hmean, show (4 : ℂ) * M = ((4 : ℝ) : ℂ) * M by norm_num, Complex.re_ofReal_mul] at hnn
    linarith only [hnn]
  by_cases hz : c1' = 0
  · change Real.sqrt 2 * ‖c1'‖ ≤ M.re
    rw [hz, norm_zero, mul_zero]; exact hM_re_nn
  let w : ℂ := c1' / ((‖c1'‖ : ℝ) : ℂ)
  have hwn : ‖w‖ = 1 := by
    have hn : ‖c1'‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    dsimp only [w]
    rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self hn]
  have hwu : w * star w = 1 := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, hwn]; simp
  have hw_mul : c1' * star w = ((‖c1'‖ : ℝ) : ℂ) := by
    have hn : ‖c1'‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    dsimp only [w]
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, mul_div_assoc', Complex.mul_conj',
      ← Complex.ofReal_pow, sq, Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hn]
  -- Exact algebraic `e^{±3iπ/4}` roots: `ζ₁ = (-1 + i)/√2`, `ζ₂ = (-1 - i)/√2`.
  let s2 : ℝ := Real.sqrt 2
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let ζ₁ : ℂ := ⟨-(1 / s2), 1 / s2⟩
  let ζ₂ : ℂ := ⟨-(1 / s2), -(1 / s2)⟩
  have hζ1_u : ζ₁ * star ζ₁ = 1 := by
    apply Complex.ext <;> simp [ζ₁, Complex.mul_re, Complex.mul_im]
    field_simp [hs2_pos.ne']; linarith only [hs2_sq]
  have hζ2_u : ζ₂ * star ζ₂ = 1 := by
    apply Complex.ext <;> simp [ζ₂, Complex.mul_re, Complex.mul_im]
    field_simp [hs2_pos.ne']; linarith only [hs2_sq]
  have hζ_sum : ζ₁ + ζ₂ = ((-s2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [ζ₁, ζ₂]
    field_simp [hs2_pos.ne']; linarith only [hs2_sq]
  have hζ_star_sum : star ζ₁ + star ζ₂ = ((-s2 : ℝ) : ℂ) := by
    rw [← star_add, hζ_sum, Complex.star_def, Complex.conj_ofReal]
  have hζ_sq_sum : ζ₁ ^ 2 + ζ₂ ^ 2 = 0 := by
    apply Complex.ext <;> simp [ζ₁, ζ₂, sq, Complex.mul_re, Complex.mul_im]
  have hζ_star_sq_sum : (star ζ₁) ^ 2 + (star ζ₂) ^ 2 = 0 := by
    rw [← star_pow, ← star_pow, ← star_add, hζ_sq_sum, star_zero]
  have h1 := hlaurent (w * ζ₁) (by rw [star_mul]; linear_combination hwu * (ζ₁ * star ζ₁) + hζ1_u)
  have h2 := hlaurent (w * ζ₂) (by rw [star_mul]; linear_combination hwu * (ζ₂ * star ζ₂) + hζ2_u)
  have hsum : F ((ρ : ℂ) * (w * ζ₁)) + F ((ρ : ℂ) * (w * ζ₂)) =
      2 * M - ((2 * s2 * ‖c1'‖ : ℝ) : ℂ) := by
    rw [h1, h2, hc1_conj]
    have hterm1 : star c1' * (w * ζ₁) + star c1' * (w * ζ₂) =
        ((-s2 * ‖c1'‖ : ℝ) : ℂ) := by
      have hw1 : star c1' * w = ((‖c1'‖ : ℝ) : ℂ) := by
        have := congrArg star hw_mul
        simpa [star_mul, star_star, Complex.star_def, Complex.conj_ofReal, mul_comm] using this
      calc star c1' * (w * ζ₁) + star c1' * (w * ζ₂)
          = (star c1' * w) * (ζ₁ + ζ₂) := by ring
        _ = ((‖c1'‖ : ℝ) : ℂ) * ((-s2 : ℝ) : ℂ) := by rw [hw1, hζ_sum]
        _ = ((-s2 * ‖c1'‖ : ℝ) : ℂ) := by push_cast; ring
    have hterm2 : c1' * star (w * ζ₁) + c1' * star (w * ζ₂) =
        ((-s2 * ‖c1'‖ : ℝ) : ℂ) := by
      calc c1' * star (w * ζ₁) + c1' * star (w * ζ₂)
          = (c1' * star w) * (star ζ₁ + star ζ₂) := by rw [star_mul, star_mul]; ring
        _ = ((‖c1'‖ : ℝ) : ℂ) * ((-s2 : ℝ) : ℂ) := by rw [hw_mul, hζ_star_sum]
        _ = ((-s2 * ‖c1'‖ : ℝ) : ℂ) := by push_cast; ring
    have hterm3 : c2 * (w * ζ₁) ^ 2 + c2 * (w * ζ₂) ^ 2 = 0 := by
      rw [show c2 * (w * ζ₁) ^ 2 + c2 * (w * ζ₂) ^ 2 = c2 * w ^ 2 * (ζ₁ ^ 2 + ζ₂ ^ 2) by ring,
        hζ_sq_sum, mul_zero]
    have hterm4 : c2' * (star (w * ζ₁)) ^ 2 + c2' * (star (w * ζ₂)) ^ 2 = 0 := by
      rw [star_mul, star_mul,
        show c2' * (star ζ₁ * star w) ^ 2 + c2' * (star ζ₂ * star w) ^ 2 =
          c2' * (star w) ^ 2 * ((star ζ₁) ^ 2 + (star ζ₂) ^ 2) by ring,
        hζ_star_sq_sum, mul_zero]
    calc (M + star c1' * (w * ζ₁) + c1' * star (w * ζ₁) + c2 * (w * ζ₁) ^ 2 +
            c2' * star (w * ζ₁) ^ 2) +
          (M + star c1' * (w * ζ₂) + c1' * star (w * ζ₂) + c2 * (w * ζ₂) ^ 2 +
            c2' * star (w * ζ₂) ^ 2)
        = 2 * M + (star c1' * (w * ζ₁) + star c1' * (w * ζ₂)) +
          (c1' * star (w * ζ₁) + c1' * star (w * ζ₂)) +
          (c2 * (w * ζ₁) ^ 2 + c2 * (w * ζ₂) ^ 2) +
          (c2' * star (w * ζ₁) ^ 2 + c2' * star (w * ζ₂) ^ 2) := by ring
      _ = 2 * M + ((-s2 * ‖c1'‖ : ℝ) : ℂ) + ((-s2 * ‖c1'‖ : ℝ) : ℂ) + 0 + 0 := by
          rw [hterm1, hterm2, hterm3, hterm4]
      _ = 2 * M - ((2 * s2 * ‖c1'‖ : ℝ) : ℂ) := by push_cast; ring
  have hnn : 0 ≤ (F ((ρ : ℂ) * (w * ζ₁)) + F ((ρ : ℂ) * (w * ζ₂))).re := by
    rw [Complex.add_re]
    exact add_nonneg (Complex.nonneg_iff.mp (hpos _)).1 (Complex.nonneg_iff.mp (hpos _)).1
  rw [hsum, Complex.sub_re, show (2 : ℂ) * M = ((2 : ℝ) : ℂ) * M by norm_num,
    Complex.re_ofReal_mul, Complex.ofReal_re] at hnn
  linarith only [hnn]

/-- Golden-ratio extraction: `√2 ‖a * e‖ ≤ (2 * α + β + γ).re` (`PROOF_v158.md §1`). -/
theorem extract_sharp (a b c d e f g k p q r s : ℂ)
    (F : ℂ → ℂ) (hpos : ∀ t, 0 ≤ F t)
    (hF : ∀ t, F t = poly a 0 0 b t * poly c d e f t - poly 0 g k p t * poly 0 q r s t) :
    let α : ℂ := a * c
    let β : ℂ := a * f + b * c - g * r - k * q
    let γ : ℂ := b * f - p * s
    Real.sqrt 2 * ‖a * e‖ ≤ (2 * α + β + γ).re := by
  intro α β γ
  let L : ℂ := a * e
  let K : ℂ := b * e - k * s - p * r
  let s5 : ℝ := Real.sqrt 5
  have hs5_pos : 0 < s5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt1 : 1 < s5 := by nlinarith only [hs5_pos, hs5_sq]
  let ρ₁ : ℝ := (1 + s5) / 2
  let ρ₂ : ℝ := (s5 - 1) / 2
  have hρ1_pos : 0 < ρ₁ := by dsimp only [ρ₁]; linarith only [hs5_pos]
  have hρ2_pos : 0 < ρ₂ := by dsimp only [ρ₂]; linarith only [hs5_gt1]
  have hdiff : ρ₁ ^ 2 - ρ₂ ^ 2 = s5 := by dsimp only [ρ₁, ρ₂]; ring
  have hprod : ρ₁ * ρ₂ = 1 := by dsimp only [ρ₁, ρ₂]; nlinarith only [hs5_sq]
  have hsum1 : ρ₁ + ρ₂ = s5 := by dsimp only [ρ₁, ρ₂]; ring
  have hsum3 : ρ₁ ^ 3 + ρ₂ ^ 3 = 2 * s5 := by
    have : ρ₁ ^ 3 + ρ₂ ^ 3 = (ρ₁ + ρ₂) * ((ρ₁ + ρ₂) ^ 2 - 3 * (ρ₁ * ρ₂)) := by ring
    rw [this, hsum1, hprod, hs5_sq]; ring
  have hinv_sum : ρ₁⁻¹ + ρ₂⁻¹ = s5 := by
    field_simp [hρ1_pos.ne', hρ2_pos.ne']
    rw [add_comm, hsum1, hprod, one_mul]
  have hm1 := mode_bound_sharp a b c d e f g k p q r s F hpos hF ρ₁
  have hm2 := mode_bound_sharp a b c d e f g k p q r s F hpos hF ρ₂
  have hdiv (ρ : ℝ) (hρ : 0 < ρ)
      (h : Real.sqrt 2 * ‖L * (ρ : ℂ) ^ 3 + K * (ρ : ℂ)‖ ≤
        (α * (ρ : ℂ) ^ 4 + β * (ρ : ℂ) ^ 2 + γ).re) :
      Real.sqrt 2 * ‖L * (ρ : ℂ) ^ 2 + K‖ ≤
        α.re * ρ ^ 3 + β.re * ρ + γ.re * ρ⁻¹ := by
    have hfac : L * (ρ : ℂ) ^ 3 + K * (ρ : ℂ) = (ρ : ℂ) * (L * (ρ : ℂ) ^ 2 + K) := by ring
    rw [hfac, norm_mul, Complex.norm_of_nonneg hρ.le] at h
    have hrhs : (α * (ρ : ℂ) ^ 4 + β * (ρ : ℂ) ^ 2 + γ).re =
        ρ * (α.re * ρ ^ 3 + β.re * ρ + γ.re * ρ⁻¹) := by
      simp only [Complex.add_re, ← Complex.ofReal_pow, mul_comm α, mul_comm β,
        Complex.re_ofReal_mul]
      field_simp [hρ.ne']
    rw [hrhs] at h
    have : ρ * (Real.sqrt 2 * ‖L * (ρ : ℂ) ^ 2 + K‖) ≤
        ρ * (α.re * ρ ^ 3 + β.re * ρ + γ.re * ρ⁻¹) := by linarith only [h]
    exact le_of_mul_le_mul_left this hρ
  have hd1 := hdiv ρ₁ hρ1_pos hm1
  have hd2 := hdiv ρ₂ hρ2_pos hm2
  have htri : s5 * ‖L‖ ≤ ‖L * (ρ₁ : ℂ) ^ 2 + K‖ + ‖L * (ρ₂ : ℂ) ^ 2 + K‖ := by
    have heq : ((s5 : ℝ) : ℂ) * L = (L * (ρ₁ : ℂ) ^ 2 + K) - (L * (ρ₂ : ℂ) ^ 2 + K) := by
      rw [← hdiff]; push_cast; ring
    calc s5 * ‖L‖ = ‖((s5 : ℝ) : ℂ) * L‖ := by
            rw [norm_mul ((s5 : ℝ) : ℂ) L, Complex.norm_of_nonneg hs5_pos.le]
      _ = ‖(L * (ρ₁ : ℂ) ^ 2 + K) - (L * (ρ₂ : ℂ) ^ 2 + K)‖ := by rw [heq]
      _ ≤ _ := norm_sub_le _ _
  have hcomb : s5 * (Real.sqrt 2 * ‖L‖) ≤ s5 * (2 * α + β + γ).re := by
    have hr2 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hmul := mul_le_mul_of_nonneg_left htri hr2
    have hrhs : (α.re * ρ₁ ^ 3 + β.re * ρ₁ + γ.re * ρ₁⁻¹) +
        (α.re * ρ₂ ^ 3 + β.re * ρ₂ + γ.re * ρ₂⁻¹) = s5 * (2 * α + β + γ).re := by
      have hre : (2 * α + β + γ).re = 2 * α.re + β.re + γ.re := by
        simp only [Complex.add_re, show (2 : ℂ) * α = ((2 : ℝ) : ℂ) * α by norm_num,
          Complex.re_ofReal_mul]
      rw [hre]
      calc (α.re * ρ₁ ^ 3 + β.re * ρ₁ + γ.re * ρ₁⁻¹) +
            (α.re * ρ₂ ^ 3 + β.re * ρ₂ + γ.re * ρ₂⁻¹)
          = α.re * (ρ₁ ^ 3 + ρ₂ ^ 3) + β.re * (ρ₁ + ρ₂) + γ.re * (ρ₁⁻¹ + ρ₂⁻¹) := by ring
        _ = α.re * (2 * s5) + β.re * s5 + γ.re * s5 := by rw [hsum3, hsum1, hinv_sum]
        _ = s5 * (2 * α.re + β.re + γ.re) := by ring
    linarith only [hmul, hd1, hd2, hrhs]
  exact le_of_mul_le_mul_left hcomb hs5_pos

/-! ## Section 3: Exact Finite `Fin 5 × Fin 4` Positive Radial Design & Unitary Alignment -/

abbrev Bits5 (ι : Type) := ι → Fin 5
abbrev Sample5 (ι : Type) := Bits5 ι × Labels ι
abbrev Digit5 := Fin 5 × Fin 4

/-- Positive 2-point radial weight on `Fin 5`: four copies of `1/√2` and one copy of `√3`.
Exact moments: `E[w²] = 1`, `E[w⁴] = 2`, `E[w] = (2√2 + √3) / 5 > √3 / 2`. -/
noncomputable def rad5 (k : Fin 5) : ℂ :=
  if k.val < 4 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else ((Real.sqrt 3 : ℝ) : ℂ)

private theorem real_rad5 (k : Fin 5) : star (rad5 k) = rad5 k := by
  dsimp only [rad5]
  split_ifs <;> simp

private theorem norm_rad5 (k : Fin 5) : ‖rad5 k‖ = (rad5 k).re := by
  dsimp only [rad5]
  split_ifs
  · rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
      Complex.ofReal_re]
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3), Complex.ofReal_re]

private theorem sum_rad5_sq : ∑ k : Fin 5, rad5 k ^ 2 = 5 := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]; push_cast; norm_num
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [Fin.sum_univ_five]
  have h04 : (0 : Fin 5).val < 4 := by decide
  have h14 : (1 : Fin 5).val < 4 := by decide
  have h24 : (2 : Fin 5).val < 4 := by decide
  have h34 : (3 : Fin 5).val < 4 := by decide
  have h44 : ¬((4 : Fin 5).val < 4) := by decide
  simp only [rad5, h04, h14, h24, h34, h44, ↓reduceIte, h2, h3]
  norm_num

private theorem sum_rad5_fourth : ∑ k : Fin 5, rad5 k ^ 4 = 10 := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4 = (1 / 4 : ℂ) := by
    rw [← Complex.ofReal_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, inv_pow,
      Real.sq_sqrt (by norm_num)]
    push_cast; norm_num
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 4 = 9 := by
    rw [← Complex.ofReal_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
      Real.sq_sqrt (by norm_num)]
    push_cast; norm_num
  rw [Fin.sum_univ_five]
  have h04 : (0 : Fin 5).val < 4 := by decide
  have h14 : (1 : Fin 5).val < 4 := by decide
  have h24 : (2 : Fin 5).val < 4 := by decide
  have h34 : (3 : Fin 5).val < 4 := by decide
  have h44 : ¬((4 : Fin 5).val < 4) := by decide
  simp only [rad5, h04, h14, h24, h34, h44, ↓reduceIte, h2, h3]
  norm_num

private theorem sum_rad5_re : ∑ k : Fin 5, (rad5 k).re = 2 * Real.sqrt 2 + Real.sqrt 3 := by
  have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [Real.sq_sqrt (by norm_num)]
  rw [Fin.sum_univ_five]
  have h04 : (0 : Fin 5).val < 4 := by decide
  have h14 : (1 : Fin 5).val < 4 := by decide
  have h24 : (2 : Fin 5).val < 4 := by decide
  have h34 : (3 : Fin 5).val < 4 := by decide
  have h44 : ¬((4 : Fin 5).val < 4) := by decide
  simp only [rad5, h04, h14, h24, h34, h44, ↓reduceIte, Complex.ofReal_re, hinv]
  ring

/-- Key numerical margin: `((2√2 + √3) / 5)² > 3 / 4`. -/
private theorem rad5_first_moment_sq_gt :
    (3 / 4 : ℝ) * 25 < (2 * Real.sqrt 2 + Real.sqrt 3) ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : 0 ≤ Real.sqrt 2 * Real.sqrt 3 := mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg 3)
  have hsq : (31 : ℝ) ^ 2 < (16 * (Real.sqrt 2 * Real.sqrt 3)) ^ 2 := by
    have hmul : (16 * (Real.sqrt 2 * Real.sqrt 3)) ^ 2 = 256 * (Real.sqrt 2 ^ 2 * Real.sqrt 3 ^ 2) := by ring
    rw [hmul, h2, h3]; norm_num
  have hgt : (31 : ℝ) < 16 * (Real.sqrt 2 * Real.sqrt 3) := by nlinarith only [hsq, h6]
  have hexp : (2 * Real.sqrt 2 + Real.sqrt 3) ^ 2 =
      4 * Real.sqrt 2 ^ 2 + Real.sqrt 3 ^ 2 + 4 * (Real.sqrt 2 * Real.sqrt 3) := by ring
  rw [hexp, h2, h3]
  linarith only [hgt]

noncomputable def x5 {ι : Type} (a : Sample5 ι) (i : ι) : ℂ :=
  rad5 (a.1 i) * z a.2 i

private theorem sum_bits5_eval {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (g : Fin 5 → ℂ) (f : Bits5 ι → ℂ)
    (hf : ∀ (a : Bits5 ι) (k : Fin 5), f (Function.update a i k) = f a) :
    5 * ∑ a : Bits5 ι, g (a i) * f a = (∑ k : Fin 5, g k) * ∑ a : Bits5 ι, f a := by
  let e : Equiv.Perm (Bits5 ι × Fin 5) :=
    { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
      invFun := fun p => (Function.update p.1 i p.2, p.1 i)
      left_inv := by rintro ⟨a, k⟩; simp
      right_inv := by rintro ⟨a, k⟩; simp }
  have hcomp := Equiv.sum_comp e (fun p : Bits5 ι × Fin 5 => g (p.1 i) * f p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hcomp
  have hlhs : ∑ a : Bits5 ι, ∑ k : Fin 5, g (a i) * f a =
      5 * ∑ a : Bits5 ι, g (a i) * f a := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    norm_num
  have hrhs : ∑ a : Bits5 ι, ∑ k : Fin 5, g ((e (a, k)).1 i) * f (e (a, k)).1 =
      (∑ k : Fin 5, g k) * ∑ a : Bits5 ι, f a := by
    have hterm (a : Bits5 ι) (k : Fin 5) :
        g ((e (a, k)).1 i) * f (e (a, k)).1 = g k * f a := by
      simp only [e, Equiv.coe_fn_mk, Function.update_self, hf a k]
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [← hlhs, ← hcomp, hrhs]

private theorem sum_bits5_eval_real {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : ι) (g : Fin 5 → ℝ) :
    5 * ∑ a : Bits5 ι, g (a i) = (∑ k : Fin 5, g k) * (Fintype.card (Bits5 ι) : ℝ) := by
  let e : Equiv.Perm (Bits5 ι × Fin 5) :=
    { toFun := fun p => (Function.update p.1 i p.2, p.1 i)
      invFun := fun p => (Function.update p.1 i p.2, p.1 i)
      left_inv := by rintro ⟨a, k⟩; simp
      right_inv := by rintro ⟨a, k⟩; simp }
  have hcomp := Equiv.sum_comp e (fun p : Bits5 ι × Fin 5 => g (p.1 i))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hcomp
  have hlhs : ∑ a : Bits5 ι, ∑ _k : Fin 5, g (a i) = 5 * ∑ a : Bits5 ι, g (a i) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    norm_num
  have hrhs : ∑ a : Bits5 ι, ∑ k : Fin 5, g ((e (a, k)).1 i) =
      (∑ k : Fin 5, g k) * (Fintype.card (Bits5 ι) : ℝ) := by
    have hterm (a : Bits5 ι) (k : Fin 5) : g ((e (a, k)).1 i) = g k := by
      simp only [e, Equiv.coe_fn_mk, Function.update_self]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [← hlhs, ← hcomp, hrhs]

private theorem second_rad5 {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    ∑ a : Bits5 ι, rad5 (a i) ^ 2 = (Fintype.card (Bits5 ι) : ℂ) := by
  have h := sum_bits5_eval i (fun k => rad5 k ^ 2) (fun _ => (1 : ℂ)) (fun _ _ => rfl)
  rw [sum_rad5_sq] at h
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (by norm_num : (5 : ℂ) ≠ 0) h

private theorem fourth_rad5 {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    ∑ a : Bits5 ι, rad5 (a i) ^ 2 * rad5 (a j) ^ 2 =
      (Fintype.card (Bits5 ι) : ℂ) * (if i = j then 2 else 1) := by
  by_cases h : i = j
  · subst h
    have h1 := sum_bits5_eval i (fun k => rad5 k ^ 4) (fun _ => (1 : ℂ)) (fun _ _ => rfl)
    rw [sum_rad5_fourth] at h1
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have heq : ∑ a : Bits5 ι, rad5 (a i) ^ 2 * rad5 (a i) ^ 2 = ∑ a : Bits5 ι, rad5 (a i) ^ 4 :=
      Finset.sum_congr rfl fun a _ => by ring
    rw [heq]
    simp only [↓reduceIte]
    apply mul_left_cancel₀ (by norm_num : (5 : ℂ) ≠ 0)
    rw [h1]; ring
  · have h1 := sum_bits5_eval i (fun k => rad5 k ^ 2) (fun a => rad5 (a j) ^ 2)
      (fun a k => by simp [Function.update_of_ne (Ne.symm h)])
    rw [sum_rad5_sq, second_rad5 j] at h1
    rw [ite_eq_right h, mul_one]
    exact mul_left_cancel₀ (by norm_num : (5 : ℂ) ≠ 0) h1

private theorem fourth_moment5 {ι : Type} [Fintype ι] [DecidableEq ι] (i j k l : ι) :
    ∑ a : Sample5 ι, x5 a i * star (x5 a j) * (x5 a k * star (x5 a l)) =
      (if i = j ∧ k = l then (Fintype.card (Sample5 ι) : ℂ) else 0) +
      (if i = l ∧ k = j then (Fintype.card (Sample5 ι) : ℂ) else 0) := by
  rw [Fintype.sum_prod_type]
  have e (a : Bits5 ι) (b : Labels ι) :
      x5 (a, b) i * star (x5 (a, b) j) * (x5 (a, b) k * star (x5 (a, b) l)) =
      (rad5 (a i) * rad5 (a j) * (rad5 (a k) * rad5 (a l))) * mon i j l k b := by
    simp only [x5, star_mul, real_rad5, mon]; ring
  simp only [e, ← Finset.mul_sum, Design.flip]
  by_cases h : i = j ∧ k = l
  · obtain ⟨rfl, rfl⟩ := h
    simp only [← sq, ← Finset.sum_mul, fourth_rad5, Sample5, Fintype.card_prod, Nat.cast_mul]
    by_cases h' : i = k
    · subst h'; simp; ring
    · simp [h', Ne.symm h']
  by_cases t : i = l ∧ k = j
  · obtain ⟨rfl, rfl⟩ := t
    have hne : i ≠ k := fun he => h ⟨he, he.symm⟩
    have eq (a : Bits5 ι) :
        rad5 (a i) * rad5 (a k) * (rad5 (a k) * rad5 (a i)) = rad5 (a i) ^ 2 * rad5 (a k) ^ 2 := by
      ring
    simp only [eq, ← Finset.sum_mul, fourth_rad5, Sample5, Fintype.card_prod, Nat.cast_mul]
    simp [hne, hne.symm]
  have h' : ¬(i = j ∧ l = k) := fun he => h ⟨he.1, he.2.symm⟩
  have t' : ¬(i = l ∧ j = k) := fun he => t ⟨he.1, he.2.symm⟩
  have u : ¬(i = j ∧ i = l ∧ i = k) := fun he => h ⟨he.1, he.2.2.symm.trans he.2.1⟩
  simp only [ite_eq_right h, ite_eq_right t, ite_eq_right h', ite_eq_right t', ite_eq_right u,
    add_zero, sub_zero, mul_zero, Finset.sum_const_zero]

private theorem wick5 {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → ι → ι → ι → ℂ) :
    (∑ a : Sample5 ι, ∑ i, ∑ j, ∑ k, ∑ l, f i j k l *
      (x5 a i * star (x5 a j) * (x5 a k * star (x5 a l)))) =
    (Fintype.card (Sample5 ι) : ℂ) * ((∑ i, ∑ k, f i i k k) + (∑ i, ∑ k, f i k k i)) := by
  let g (i j k l : ι) (a : Sample5 ι) := f i j k l *
    (x5 a i * star (x5 a j) * (x5 a k * star (x5 a l)))
  have e (i j k l : ι) : ∑ a, g i j k l a =
      (Fintype.card (Sample5 ι) : ℂ) *
      ((if i = j then if k = l then f i j k l else 0 else 0) +
       (if i = l then if k = j then f i j k l else 0 else 0)) := by
    unfold g
    rw [← Finset.mul_sum, fourth_moment5]
    simp only [ite_and]
    split_ifs <;> ring
  change (∑ a, ∑ i, ∑ j, ∑ k, ∑ l, g i j k l a) = _
  rw [Finset.sum_comm]
  have c (i j k : ι) : ∑ a, ∑ l, g i j k l a = ∑ l, ∑ a, g i j k l a := Finset.sum_comm
  have b (i j : ι) : ∑ a, ∑ k, ∑ l, g i j k l a = ∑ k, ∑ a, ∑ l, g i j k l a := Finset.sum_comm
  have d (i : ι) : ∑ a, ∑ j, ∑ k, ∑ l, g i j k l a =
      ∑ j, ∑ a, ∑ k, ∑ l, g i j k l a := Finset.sum_comm
  simp_rw [d, b, c, e, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp [Finset.sum_ite_irrel]

/-- Exact Wick trace identity for `br A y y * br B y y` under both `Sample` and `Sample5`. -/
private theorem br_mul_expand {n : ℕ} (A B : Sq n) (y : Fin n → ℂ) :
    br A y y * br B y y =
      ∑ i, ∑ j, ∑ k, ∑ l, (A j i * B l k) * (y i * star (y j) * (y k * star (y l))) := by
  have h1 : br A y y = ∑ i, ∑ j, (A j i) * (y i * star (y j)) := by
    simp only [br, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : br B y y = ∑ k, ∑ l, (B l k) * (y k * star (y l)) := by
    simp only [br, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [h1, h2]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private theorem wick_br_prod_sample {n : ℕ} (A B : Sq n) :
    ∑ a : Sample (Fin n), br A (x a) (x a) * br B (x a) (x a) =
      (Fintype.card (Sample (Fin n)) : ℂ) * (A.trace * B.trace + (A * B).trace) := by
  simp_rw [br_mul_expand]
  rw [Radial.wick]
  refine congrArg ((Fintype.card (Sample (Fin n)) : ℂ) * ·) ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm

private theorem wick_br_prod_sample5 {n : ℕ} (A B : Sq n) :
    ∑ a : Sample5 (Fin n), br A (x5 a) (x5 a) * br B (x5 a) (x5 a) =
      (Fintype.card (Sample5 (Fin n)) : ℂ) * (A.trace * B.trace + (A * B).trace) := by
  simp_rw [br_mul_expand]
  rw [wick5]
  refine congrArg ((Fintype.card (Sample5 (Fin n)) : ℂ) * ·) ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm

/-- Resampling identity on `Sample5 (Fin n)` replacing coordinate `i` by `Digit5 = Fin 5 × Fin 4`. -/
private theorem resample5 {n : ℕ} (i : Fin n) (F : (Fin n → ℂ) → ℂ) :
    ∑ a : Sample5 (Fin n), ∑ d : Digit5,
      (F (dropAt i (x5 a) + (rad5 d.1 * phase d.2) • Pi.single i 1)).re =
    20 * ∑ a : Sample5 (Fin n), (F (x5 a)).re := by
  let ex : Equiv.Perm (Sample5 (Fin n) × Digit5) :=
    let f : Sample5 (Fin n) × Digit5 → Sample5 (Fin n) × Digit5 :=
      fun p => ((Function.update p.1.1 i p.2.1, Function.update p.1.2 i p.2.2), (p.1.1 i, p.1.2 i))
    { toFun := f, invFun := f
      left_inv := by rintro ⟨⟨a, b⟩, c, d⟩; simp [f]
      right_inv := by rintro ⟨⟨a, b⟩, c, d⟩; simp [f] }
  have hrep (a : Sample5 (Fin n)) (d : Digit5) :
      x5 (ex (a, d)).1 = dropAt i (x5 a) + (rad5 d.1 * phase d.2) • Pi.single i 1 := by
    funext j
    by_cases h : j = i
    · subst h; simp [ex, x5, z, dropAt]
    · simp [ex, x5, z, dropAt, h]
  have h := Equiv.sum_comp ex (fun p : Sample5 (Fin n) × Digit5 => (F (x5 p.1)).re)
  conv_lhs at h => rw [Fintype.sum_prod_type]
  conv_rhs at h => rw [Fintype.sum_prod_type]
  simp only [hrep] at h
  simpa only [Digit5, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, show (5 : ℝ) * 4 = 20 by norm_num,
    ← Finset.mul_sum] using h

/-- Pointwise sharp slope inequality at each `y : Fin n → ℂ`:
`20 √2 ‖W (o, b) (o, b) * (star (slope W o u) ⬝ᵥ y)‖ ≤ ∑ d : Digit5, (delta ...).re`. -/
private theorem slope_cost_sharp {n m : ℕ} {W : State n m} {o : Fin n} {b : Fin m}
    (hw : IsProductPositive W)
    (hz : ∀ i, i ≠ o → W (o, b) (i, b) = 0)
    (hy : ∀ j, j ≠ b → W (o, b) (o, j) = 0)
    (u : Fin m → ℂ) (hu : u b = 0) (y : Fin n → ℂ) :
    let F (t : ℂ) := delta (Compress.eval W (dropAt o y + t • Spill.axis o)) b u
    20 * Real.sqrt 2 * ‖W (o, b) (o, b) * (star (slope W o u) ⬝ᵥ y)‖ ≤
      ∑ d : Digit5, (F (rad5 d.1 * phase d.2)).re := by
  intro F
  let A := block W (Spill.axis b) (Spill.axis b)
  let B := block W u u
  let C := block W (Spill.axis b) u
  let D := block W u (Spill.axis b)
  let q := dropAt o y
  have he (i j) : A i j = W (i, b) (j, b) := axis_br (piece W i j) b b
  have ha : A.IsHermitian := by
    ext i j : 2; rw [conjTranspose_apply, he, he, hw.1.apply]
  have hq : q o = 0 := by simp [q, dropAt]
  have hh (i) (hi : i ≠ o) : A o i = 0 := (he o i).trans (hz i hi)
  have hc : C o o = 0 := station (X := piece W o o) hu hy
  have hd : D o o = 0 := station' (X := piece W o o) hu hy (piece_pos hw o).isHermitian
  have hF (t : ℂ) : F t =
      poly (A o o) 0 0 (br A q q) t * poly (B o o) (br B q (Spill.axis o)) (br B (Spill.axis o) q) (br B q q) t -
      poly 0 (br C q (Spill.axis o)) (br C (Spill.axis o) q) (br C q q) t *
      poly 0 (br D q (Spill.axis o)) (br D (Spill.axis o) q) (br D q q) t := by
    unfold F delta
    simp only [block_eval, br_add]
    unfold C at hc
    unfold D at hd
    rw [station hq hh, station' hq hh ha, hc, hd]
  have hex := extract_sharp (A o o) (br A q q) (B o o) (br B q (Spill.axis o)) (br B (Spill.axis o) q)
    (br B q q) (br C q (Spill.axis o)) (br C (Spill.axis o) q) (br C q q)
    (br D q (Spill.axis o)) (br D (Spill.axis o) q) (br D q q) F
    (fun _ => positive (psd hw _) _ _) hF
  rw [he o o, slope_eq] at hex
  -- Evaluate `∑ d : Digit5, F (rad5 d.1 * phase d.2) = 20 * (2 * α + β + γ)`.
  have hsum20 : ∑ d : Digit5, F (rad5 d.1 * phase d.2) =
      20 * (2 * (A o o * B o o) +
        (A o o * br B q q + br A q q * B o o - br C q (Spill.axis o) * br D (Spill.axis o) q -
          br C (Spill.axis o) q * br D q (Spill.axis o)) +
        (br A q q * br B q q - br C q q * br D q q)) := by
    rw [Fintype.sum_prod_type]
    have hmean_r (ρ : ℝ) : ∑ j : Fin 4, F ((ρ : ℂ) * phase j) =
        4 * ((A o o * B o o) * (ρ : ℂ) ^ 4 +
          (A o o * br B q q + br A q q * B o o - br C q (Spill.axis o) * br D (Spill.axis o) q -
            br C (Spill.axis o) q * br D q (Spill.axis o)) * (ρ : ℂ) ^ 2 +
          (br A q q * br B q q - br C q q * br D q q)) := by
      have hm : mean F ρ =
          mean (fun t => poly (A o o) 0 0 (br A q q) t *
            poly (B o o) (br B q (Spill.axis o)) (br B (Spill.axis o) q) (br B q q) t) ρ -
          mean (fun t => poly 0 (br C q (Spill.axis o)) (br C (Spill.axis o) q) (br C q q) t *
            poly 0 (br D q (Spill.axis o)) (br D (Spill.axis o) q) (br D q q) t) ρ := by
        simp only [mean, hF, Finset.sum_sub_distrib]
      rw [show ∑ j : Fin 4, F ((ρ : ℂ) * phase j) = mean F ρ from rfl, hm, mean_product, mean_product]
      ring
    have hterm (k : Fin 5) : ∑ j : Fin 4, F (rad5 k * phase j) =
        4 * ((A o o * B o o) * rad5 k ^ 4 +
          (A o o * br B q q + br A q q * B o o - br C q (Spill.axis o) * br D (Spill.axis o) q -
            br C (Spill.axis o) q * br D q (Spill.axis o)) * rad5 k ^ 2 +
          (br A q q * br B q q - br C q q * br D q q)) := by
      have hreal : rad5 k = ((rad5 k).re : ℂ) := by
        dsimp only [rad5]; split_ifs <;> simp only [Complex.ofReal_re]
      conv_lhs => rw [hreal]
      rw [hmean_r (rad5 k).re]
      simp only [← hreal]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_rad5_fourth, sum_rad5_sq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num; ring
  have hre20 : ∑ d : Digit5, (F (rad5 d.1 * phase d.2)).re =
      20 * (2 * (A o o * B o o) +
        (A o o * br B q q + br A q q * B o o - br C q (Spill.axis o) * br D (Spill.axis o) q -
          br C (Spill.axis o) q * br D q (Spill.axis o)) +
        (br A q q * br B q q - br C q q * br D q q)).re := by
    rw [← Complex.re_sum, hsum20, show (20 : ℂ) = ((20 : ℝ) : ℂ) from by norm_num,
      Complex.re_ofReal_mul]
  rw [hre20, he o o]
  dsimp only at hex
  linarith only [hex]

/-- Sharp `slope_sum_158`: replaces the factor `8` of `SpillSlope.slope_sum` with `2 / 3` (12× sharper!). -/
private theorem slope_sum_158 {n m : ℕ} (hn : 2 ≤ n)
    {W : State n m} {o : Fin n} {b : Fin m}
    (hw : IsProductPositive W)
    (hz : ∀ i, i ≠ o → W (o, b) (i, b) = 0)
    (hy : ∀ j, j ≠ b → W (o, b) (o, j) = 0)
    (u : Fin m → ℂ) (hu : u b = 0) :
    (3 / 2 : ℝ) * (Fintype.card (Sample (Fin n)) : ℝ) ^ 2 * ‖W (o, b) (o, b)‖ ^ 2 *
      (∑ i, ‖Spill.slope W o u i‖ ^ 2) ≤
      (∑ a : Sample (Fin n), (delta (Compress.eval W (x a)) b u).re) ^ 2 := by
  let v : Fin n → ℂ := Spill.slope W o u
  have hv_o : v o = 0 := by simp [v, Spill.slope]
  by_cases hv0 : ∑ i : Fin n, ‖v i‖ ^ 2 = 0
  · rw [hv0, mul_zero]; exact sq_nonneg _
  have hv_pos : 0 < ∑ i : Fin n, ‖v i‖ ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hv0)
  let nv : ℝ := Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2)
  have hnv_pos : 0 < nv := Real.sqrt_pos.mpr hv_pos
  have hnv_sq : nv ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 := Real.sq_sqrt hv_pos.le
  -- Pick `p ≠ o` and unitary `U` sending `v ↦ nv • axis p` while fixing `axis o`.
  obtain ⟨p, hpo⟩ : ∃ p : Fin n, p ≠ o := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    exact exists_ne o
  let target : Fin n → ℂ := (nv : ℂ) • Spill.axis p
  have hnorm_eq : star v ⬝ᵥ v = star target ⬝ᵥ target := by
    have h1 : star v ⬝ᵥ v = ((∑ i : Fin n, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, ← Complex.ofReal_sum]
    have h2 : star target ⬝ᵥ target = ((nv ^ 2 : ℝ) : ℂ) := by
      simp only [target, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← sq, Complex.ofReal_pow]
      have ha : star (Spill.axis p) ⬝ᵥ Spill.axis p = 1 := axis_unit p
      rw [ha, mul_one]
    rw [h1, h2, hnv_sq]
  obtain ⟨U, hU, hUv, hUfix⟩ := Schmidt.align hnorm_eq
  have hUo : U *ᵥ Spill.axis o = Spill.axis o := by
    refine hUfix (Spill.axis o) ?_ ?_
    · simp [Spill.axis, dotProduct, Pi.single_apply, hv_o]
    · simp [target, Spill.axis, dotProduct, Pi.single_apply, hpo.symm]
  have hU_col_o (i : Fin n) : U i o = if i = o then 1 else 0 := by
    have h := congrFun hUo i
    simpa [mulVec, dotProduct, Spill.axis, Pi.single_apply] using h
  have hU_row_o (k : Fin n) : U o k = if k = o then 1 else 0 := by
    have hU' : Uᴴ *ᵥ Spill.axis o = Spill.axis o := by
      have := congrArg (fun w => Uᴴ *ᵥ w) hUo
      rw [mulVec_mulVec, show Uᴴ * U = 1 from mem_unitaryGroup_iff'.mp hU, one_mulVec] at this
      exact this.symm
    have h := congrFun hU' k
    simp only [mulVec, dotProduct, conjTranspose_apply, Spill.axis, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    have hstar := congrArg star h
    simpa only [star_star, apply_ite (star : ℂ → ℂ), star_one, star_zero] using hstar
  -- Rotate `W` by `U ⊗ₖ 1`: `W' = (U ⊗ₖ 1) * W * star (U ⊗ₖ 1)`.
  let W' : State n m := (U ⊗ₖ (1 : Sq m)) * W * star (U ⊗ₖ (1 : Sq m))
  have hw' : IsProductPositive W' := Schmidt.rotated_bp U 1 hw
  have hW'_entry (i j : Fin n) (r s : Fin m) :
      W' (i, r) (j, s) = ∑ k : Fin n, ∑ l : Fin n, U i k * W (k, r) (l, s) * star (U j l) := by
    simp only [W', Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_kronecker,
      conjTranspose_one, conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    have h1 (k : Fin n) (a : Fin m) :
        (∑ l : Fin n, ∑ c : Fin m, (U i l * if r = c then 1 else 0) * W (l, c) (k, a)) =
        ∑ l : Fin n, U i l * W (l, r) (k, a) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_eq_single r]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro hmem; exact absurd (Finset.mem_univ r) hmem
    simp_rw [h1]
    have h2 (k : Fin n) :
        ∑ a : Fin m, (∑ l : Fin n, U i l * W (l, r) (k, a)) *
          (star (U j k) * if a = s then 1 else 0) =
        (∑ l : Fin n, U i l * W (l, r) (k, s)) * star (U j k) := by
      rw [Finset.sum_eq_single s]
      · simp
      · intro a _ ha; simp [ha]
      · intro hmem; exact absurd (Finset.mem_univ s) hmem
    simp_rw [h2]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hW'_oo (r s : Fin m) : W' (o, r) (o, s) = W (o, r) (o, s) := by
    rw [hW'_entry]
    rw [Finset.sum_eq_single o]
    · rw [Finset.sum_eq_single o]
      · simp [hU_row_o]
      · intro l _ hl; simp [hU_row_o l, hl]
      · intro hmem; exact absurd (Finset.mem_univ o) hmem
    · intro k _ hk; exact Finset.sum_eq_zero fun l _ => by simp [hU_row_o k, hk]
    · intro hmem; exact absurd (Finset.mem_univ o) hmem
  have hz' (i : Fin n) (hi : i ≠ o) : W' (o, b) (i, b) = 0 := by
    rw [hW'_entry]
    rw [Finset.sum_eq_single o]
    · refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l = o
      · subst hl; simp [hU_col_o i, hi]
      · simp [hz l hl]
    · intro k _ hk; exact Finset.sum_eq_zero fun l _ => by simp [hU_row_o k, hk]
    · intro hmem; exact absurd (Finset.mem_univ o) hmem
  have hy' (j : Fin m) (hj : j ≠ b) : W' (o, b) (o, j) = 0 := by
    rw [hW'_oo]; exact hy j hj
  have hblock' (a1 a2 : Fin m → ℂ) : block W' a1 a2 = U * block W a1 a2 * Uᴴ := by
    ext i j
    simp only [block, br, Compress.piece, hW'_entry, Matrix.mul_apply, conjTranspose_apply,
      dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    calc ∑ r : Fin m, ∑ s : Fin m, ∑ k : Fin n, ∑ l : Fin n,
            star (a1 r) * (U i k * W (k, r) (l, s) * star (U j l) * a2 s)
        = ∑ r : Fin m, ∑ k : Fin n, ∑ l : Fin n, ∑ s : Fin m,
            star (a1 r) * (U i k * W (k, r) (l, s) * star (U j l) * a2 s) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ k : Fin n, ∑ l : Fin n, ∑ r : Fin m, ∑ s : Fin m,
            star (a1 r) * (U i k * W (k, r) (l, s) * star (U j l) * a2 s) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ l : Fin n, ∑ k : Fin n, ∑ r : Fin m, ∑ s : Fin m,
            U i k * (star (a1 r) * (W (k, r) (l, s) * a2 s)) * star (U j l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have hslope' : Spill.slope W' o u = target := by
    funext i
    by_cases hi : i = o
    · subst hi
      simp [Spill.slope, target, Spill.axis, hpo.symm]
    · simp only [Spill.slope, hi, ↓reduceIte]
      change star (block W' u u o i) = target i
      rw [hblock' u u, Matrix.mul_apply]
      have hinner (l : Fin n) : (U * block W u u) o l = block W u u o l := by
        rw [Matrix.mul_apply, Finset.sum_eq_single o]
        · simp [hU_row_o]
        · intro k _ hk; simp [hU_row_o k, hk]
        · intro hmem; exact absurd (Finset.mem_univ o) hmem
      simp_rw [hinner, conjTranspose_apply, star_sum, star_mul, star_star]
      have hterm (l : Fin n) : U i l * star (block W u u o l) = U i l * v l := by
        by_cases hl : l = o
        · subst hl; simp [hU_col_o i, hi, hv_o]
        · simp [v, Spill.slope, hl, block]
      simp_rw [hterm]
      exact congrFun hUv i
  -- Sum `slope_cost_sharp` on `W'` over `a : Sample5 (Fin n)`.
  have hsum_ineq := Finset.sum_le_sum (s := Finset.univ) fun (a : Sample5 (Fin n)) _ =>
    slope_cost_sharp hw' hz' hy' u hu (x5 a)
  dsimp only at hsum_ineq
  have hres := resample5 o (fun y => delta (Compress.eval W' y) b u)
  simp only [Spill.axis] at hsum_ineq
  rw [hres] at hsum_ineq
  -- Evaluate LHS sum using `Spill.slope W' o u = target = nv • axis p`.
  have hlhs_term (a : Sample5 (Fin n)) :
      ‖W' (o, b) (o, b) * (star (Spill.slope W' o u) ⬝ᵥ x5 a)‖ =
        ‖W (o, b) (o, b)‖ * nv * (rad5 (a.1 p)).re := by
    rw [hW'_oo, hslope']
    have hdot : star target ⬝ᵥ x5 a = ((nv : ℝ) : ℂ) * x5 a p := by
      simp only [target, Spill.axis, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply]
      rw [Finset.sum_eq_single p]
      · simp
      · intro k _ hk; simp [hk]
      · intro hmem; exact absurd (Finset.mem_univ p) hmem
    rw [hdot, norm_mul, norm_mul, Complex.norm_of_nonneg hnv_pos.le, ← mul_assoc]
    congr 1
    rw [x5, norm_mul, norm_rad5]
    have hz1 : ‖Design.z a.2 p‖ = 1 := by
      have hu1 : Design.z a.2 p * star (Design.z a.2 p) = 1 := Design.unit (a.2 p)
      have hsq : ‖Design.z a.2 p‖ ^ 2 = 1 := by
        have hre := congrArg Complex.re hu1
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
          Complex.one_re] at hre
        exact hre
      nlinarith only [hsq, norm_nonneg (Design.z a.2 p)]
    rw [hz1, mul_one]
  simp_rw [hlhs_term, ← Finset.mul_sum] at hsum_ineq
  have hrad_sum : 5 * ∑ a : Sample5 (Fin n), (rad5 (a.1 p)).re =
      (2 * Real.sqrt 2 + Real.sqrt 3) * (Fintype.card (Sample5 (Fin n)) : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hconst (a : Bits5 (Fin n)) :
        ∑ _l : Labels (Fin n), (rad5 (a p)).re =
          (Fintype.card (Labels (Fin n)) : ℝ) * (rad5 (a p)).re := by
      simp [Finset.sum_const, nsmul_eq_mul]
    simp_rw [hconst, ← Finset.mul_sum]
    have h5 := sum_bits5_eval_real p (fun k => (rad5 k).re)
    rw [sum_rad5_re] at h5
    simp only [Sample5, Fintype.card_prod, Nat.cast_mul]
    linear_combination (Fintype.card (Labels (Fin n)) : ℝ) * h5
  -- Relate `∑ a : Sample5, delta (eval W' (x5 a)) b u` to `∑ a : Sample, delta (eval W (x a)) b u`.
  have hdelta_ratio :
      (Fintype.card (Sample (Fin n)) : ℝ) *
        ∑ a : Sample5 (Fin n), (delta (Compress.eval W' (x5 a)) b u).re =
      (Fintype.card (Sample5 (Fin n)) : ℝ) *
        ∑ a : Sample (Fin n), (delta (Compress.eval W (x a)) b u).re := by
    have hdelta_c (A B C D : Matrix (Fin n) (Fin n) ℂ) :
        (U * A * Uᴴ).trace * (U * B * Uᴴ).trace + ((U * A * Uᴴ) * (U * B * Uᴴ)).trace -
        ((U * C * Uᴴ).trace * (U * D * Uᴴ).trace + ((U * C * Uᴴ) * (U * D * Uᴴ)).trace) =
        A.trace * B.trace + (A * B).trace - (C.trace * D.trace + (C * D).trace) := by
      have hU_mul : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
      have htr (X : Matrix (Fin n) (Fin n) ℂ) : (U * X * Uᴴ).trace = X.trace := by
        rw [Matrix.trace_mul_cycle, hU_mul, one_mul]
      have htr2 (X Y : Matrix (Fin n) (Fin n) ℂ) :
          ((U * X * Uᴴ) * (U * Y * Uᴴ)).trace = (X * Y).trace := by
        have hmul : (U * X * Uᴴ) * (U * Y * Uᴴ) = U * (X * Y) * Uᴴ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hU_mul, one_mul]
        rw [hmul, htr]
      rw [htr, htr, htr, htr, htr2, htr2]
    have hsum5 : ∑ a : Sample5 (Fin n), delta (Compress.eval W' (x5 a)) b u =
        (Fintype.card (Sample5 (Fin n)) : ℂ) *
          ((block W (Spill.axis b) (Spill.axis b)).trace * (block W u u).trace +
            (block W (Spill.axis b) (Spill.axis b) * block W u u).trace -
           ((block W (Spill.axis b) u).trace * (block W u (Spill.axis b)).trace +
            (block W (Spill.axis b) u * block W u (Spill.axis b)).trace)) := by
      simp only [delta, block_eval, Finset.sum_sub_distrib, wick_br_prod_sample5]
      rw [← mul_sub, hblock', hblock', hblock', hblock', hdelta_c]
    have hsum1 : ∑ a : Sample (Fin n), delta (Compress.eval W (x a)) b u =
        (Fintype.card (Sample (Fin n)) : ℂ) *
          ((block W (Spill.axis b) (Spill.axis b)).trace * (block W u u).trace +
            (block W (Spill.axis b) (Spill.axis b) * block W u u).trace -
           ((block W (Spill.axis b) u).trace * (block W u (Spill.axis b)).trace +
            (block W (Spill.axis b) u * block W u (Spill.axis b)).trace)) := by
      simp only [delta, block_eval, Finset.sum_sub_distrib, wick_br_prod_sample]
      rw [← mul_sub]
    have hmul_c : (Fintype.card (Sample (Fin n)) : ℂ) *
          ∑ a : Sample5 (Fin n), delta (Compress.eval W' (x5 a)) b u =
        (Fintype.card (Sample5 (Fin n)) : ℂ) *
          ∑ a : Sample (Fin n), delta (Compress.eval W (x a)) b u := by
      rw [hsum5, hsum1]; ring
    have hre := congrArg Complex.re hmul_c
    simp only [← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.re_sum] at hre
    exact hre
  -- Cancel `20 * card (Sample5 (Fin n)) > 0`, square, and apply `rad5_first_moment_sq_gt`.
  have hcard5_pos : (0 : ℝ) < (Fintype.card (Sample5 (Fin n)) : ℝ) := by positivity
  have hcard_pos : (0 : ℝ) < (Fintype.card (Sample (Fin n)) : ℝ) := by positivity
  have hlin : Real.sqrt 2 * (2 * Real.sqrt 2 + Real.sqrt 3) *
      (Fintype.card (Sample (Fin n)) : ℝ) * ‖W (o, b) (o, b)‖ * nv ≤
      5 * ∑ a : Sample (Fin n), (delta (Compress.eval W (x a)) b u).re := by
    have h1 : 20 * (Fintype.card (Sample5 (Fin n)) : ℝ) *
        (Real.sqrt 2 * (2 * Real.sqrt 2 + Real.sqrt 3) *
          (Fintype.card (Sample (Fin n)) : ℝ) * ‖W (o, b) (o, b)‖ * nv) ≤
        20 * (Fintype.card (Sample5 (Fin n)) : ℝ) *
          (5 * ∑ a : Sample (Fin n), (delta (Compress.eval W (x a)) b u).re) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_ineq (show (0 : ℝ) ≤ 5 * (Fintype.card (Sample (Fin n)) : ℝ) by positivity)
      linear_combination hmul -
        (20 * Real.sqrt 2 * ‖W (o, b) (o, b)‖ * nv * (Fintype.card (Sample (Fin n)) : ℝ)) * hrad_sum +
        100 * hdelta_ratio
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hsq := pow_le_pow_left₀ (by positivity) hlin 2
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hmargin : (3 / 2 : ℝ) * 25 ≤ 2 * (2 * Real.sqrt 2 + Real.sqrt 3) ^ 2 := by
    linarith only [rad5_first_moment_sq_gt]
  have hnonneg : 0 ≤ (Fintype.card (Sample (Fin n)) : ℝ) ^ 2 * ‖W (o, b) (o, b)‖ ^ 2 * nv ^ 2 := by
    positivity
  have hstep := mul_le_mul_of_nonneg_right hmargin hnonneg
  change (3 / 2 : ℝ) * (Fintype.card (Sample (Fin n)) : ℝ) ^ 2 * ‖W (o, b) (o, b)‖ ^ 2 *
      (∑ i, ‖v i‖ ^ 2) ≤ _
  rw [← hnv_sq]
  have hlhs_sq :
      (Real.sqrt 2 * (2 * Real.sqrt 2 + Real.sqrt 3) *
        (Fintype.card (Sample (Fin n)) : ℝ) * ‖W (o, b) (o, b)‖ * nv) ^ 2 =
      (2 * (2 * Real.sqrt 2 + Real.sqrt 3) ^ 2) *
        ((Fintype.card (Sample (Fin n)) : ℝ) ^ 2 * ‖W (o, b) (o, b)‖ ^ 2 * nv ^ 2) := by
    calc _ = Real.sqrt 2 ^ 2 * (2 * Real.sqrt 2 + Real.sqrt 3) ^ 2 *
              ((Fintype.card (Sample (Fin n)) : ℝ) ^ 2 * ‖W (o, b) (o, b)‖ ^ 2 * nv ^ 2) := by ring
      _ = _ := by rw [h2]
  rw [hlhs_sq] at hsq
  linarith only [hstep, hsq]

/-- Sharp `energy_bound_158`: improves the factor `4` of `SpillControl.energy_bound` to `1 / 3` (12× sharper!). -/
theorem energy_bound_158 {n m : ℕ} (hn : 2 ≤ n)
    {W : State n m} {o : Fin n} {b : Fin m}
    (hw : IsProductPositive W)
    (hz : ∀ i, i ≠ o → W (o, b) (i, b) = 0)
    (hy : ∀ j, j ≠ b → W (o, b) (o, j) = 0) :
    ‖W (o, b) (o, b)‖ ^ 2 * spill W o b ≤ (1 / 3 : ℝ) * (total W).re ^ 2 := by
  let R := (Fintype.card (Sample (Fin n)) : ℝ)
  let S := (Fintype.card (Sample (Fin m)) : ℝ)
  have he (a : Sample (Fin m)) :
      (3 / 2 : ℝ) * R ^ 2 * ‖W (o, b) (o, b)‖ ^ 2 * (∑ i, ‖Spill.slope W o (dropAt b (x a)) i‖ ^ 2) ≤
        ‖br (N W b) (x a) (x a)‖ ^ 2 := by
    apply (slope_sum_158 hn hw hz hy _ (by simp [dropAt])).trans
    rw [← Complex.re_sum, ← N_eval, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ => he a
  simp only [← Finset.mul_sum, br, quad] at h
  have hN := N_sq hw b
  unfold Blocks.F2 at hN
  apply le_of_mul_le_mul_left _ (show 0 < R ^ 2 * S by unfold R S; positivity)
  unfold R S at *
  linarith only [h,
    mul_le_mul_of_nonneg_left hN (show 0 ≤ (Fintype.card (Sample (Fin m)) : ℝ) by positivity),
    mul_le_mul_of_nonneg_left (slope_avg W o b)
      (show 0 ≤ (3 / 2 : ℝ) * (Fintype.card (Sample (Fin n)) : ℝ) ^ 2 * ‖W (o, b) (o, b)‖ ^ 2 by positivity)]

/-- Sharp `g_bound_158` (`PROOF_v158.md §1`):
`(W (o, b) (o, b)).re ^ 2 * G2 W o b ≤ (4 / 3) * (1 - (W * W).trace.re) ^ 2`.
Improves `SpillBound.g_bound` (`16 * E^2`) by a factor of `12`. -/
theorem g_bound_158 {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {W : State n m} {o : Fin n} {b : Fin m}
    (hw : IsProductPositive W) (ht : W.trace = 1)
    (hz : ∀ i, i ≠ o → W (o, b) (i, b) = 0)
    (hy : ∀ j, j ≠ b → W (o, b) (o, j) = 0) :
    (W (o, b) (o, b)).re ^ 2 * G2 W o b ≤ (4 / 3 : ℝ) * (1 - (W * W).trace.re) ^ 2 := by
  have he := congrArg Complex.re (paired W)
  rw [ht, one_pow] at he
  norm_num [Complex.mul_re] at he
  have h := energy_bound_158 hn hw hz hy
  have h' := energy_bound_158 hm (rev_bp hw) hy hz
  have ha : ‖W (o, b) (o, b)‖ ^ 2 = (W (o, b) (o, b)).re ^ 2 := by
    have e := congrArg Complex.im (hw.1.apply (o, b) (o, b))
    simp only [Complex.star_def, Complex.conj_im] at e
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hi : (W (o, b) (o, b)).im = 0 := by linarith
    rw [hi]
    ring
  rw [ha] at h
  rw [show rev W (b, o) (b, o) = W (o, b) (o, b) from rfl, ha] at h'
  unfold G2
  rw [show Compress.rev W = Blocks.rev W from rfl] at he ⊢
  have hh : ((total W).re + (total (rev W)).re) ^ 2 = (2 * (1 - (W * W).trace.re)) ^ 2 := by
    congr 1
  linarith only [h, h', hh, mul_nonneg (total_nonneg hw) (total_nonneg (rev_bp hw))]

end OpenQuantumProblem15.Spill158
end
