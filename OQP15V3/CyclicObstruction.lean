module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.CyclicWitness

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix

namespace OpenQuantumProblem15.Cyclic143

/-! # Phase 3B: Forced Quadratic Inertia, Invertibility & Local Compression Separability (`d ≥ 3`)

Implements `PROOF_v143.md §§3–4` to certify Theorem 10
(`OpenQuantumProblem15.cyclic_strict_ppt_obstruction_all_dims`). -/

/-! ## Section 1: Elementary Hermitian / PSD Helpers & Fifth-Root Twirling -/

/-- Exact 2×2 PSD Cauchy–Schwarz: if `M.PosSemidef`, then `‖star x ⬝ᵥ M *ᵥ y‖^2 ≤ ⟨x, Mx⟩ ⟨y, My⟩`. -/
private theorem psd_cauchy_schwarz {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (x y : ι → ℂ) :
    Complex.normSq (star x ⬝ᵥ M.mulVec y) ≤
      (star x ⬝ᵥ M.mulVec x).re * (star y ⬝ᵥ M.mulVec y).re := by
  let z : ℂ := star x ⬝ᵥ M.mulVec y
  let a : ℝ := (star x ⬝ᵥ M.mulVec x).re
  let b : ℝ := (star y ⬝ᵥ M.mulVec y).re
  have ha : 0 ≤ a := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg x)).1
  have hb : 0 ≤ b := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg y)).1
  have hsym : star y ⬝ᵥ M.mulVec x = star z := by
    dsimp only [z]
    simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hh := congrFun (congrFun hM.isHermitian.eq i) j
    simp only [conjTranspose_apply] at hh
    rw [← hh, star_star]; ring
  have hquad (t : ℝ) (w : ℂ) :
      0 ≤ a + 2 * t * (w * z).re + t ^ 2 * Complex.normSq w * b := by
    let v : ι → ℂ := x + ((t : ℂ) * w) • y
    have hv := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)).1
    have hexp : star v ⬝ᵥ M.mulVec v =
        (star x ⬝ᵥ M.mulVec x) + ((t : ℂ) * w) * z +
        star ((t : ℂ) * w) * star z +
        (star ((t : ℂ) * w) * ((t : ℂ) * w)) * (star y ⬝ᵥ M.mulVec y) := by
      dsimp only [v, z]
      rw [← hsym, Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul,
        add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    have hre : (star v ⬝ᵥ M.mulVec v).re =
        a + 2 * t * (w * z).re + t ^ 2 * Complex.normSq w * b := by
      rw [hexp]
      have h1 : (((t : ℂ) * w) * z + star ((t : ℂ) * w) * star z).re = 2 * t * (w * z).re := by
        have : star ((t : ℂ) * w) * star z = star (((t : ℂ) * w) * z) := by
          simp only [star_mul]; ring
        rw [this, Complex.add_re, Complex.star_def, Complex.conj_re, mul_assoc,
          Complex.re_ofReal_mul]
        ring
      have h2 : (star ((t : ℂ) * w) * ((t : ℂ) * w) * (star y ⬝ᵥ M.mulVec y)).re =
          t ^ 2 * Complex.normSq w * b := by
        have hc : star ((t : ℂ) * w) * ((t : ℂ) * w) =
            ((t ^ 2 * Complex.normSq w : ℝ) : ℂ) := by
          rw [star_mul, Complex.star_def, Complex.conj_ofReal]
          have : (starRingEnd ℂ) w * w = ((Complex.normSq w : ℝ) : ℂ) := conj_mul_eq_normSq w
          calc (starRingEnd ℂ) w * (t : ℂ) * ((t : ℂ) * w)
              = (t : ℂ) * (t : ℂ) * ((starRingEnd ℂ) w * w) := by ring
            _ = ((t ^ 2 * Complex.normSq w : ℝ) : ℂ) := by rw [this]; push_cast; ring
        rw [hc, Complex.re_ofReal_mul]
      have hre_add : ((star x ⬝ᵥ M.mulVec x) + ((t : ℂ) * w) * z +
          star ((t : ℂ) * w) * star z +
          (star ((t : ℂ) * w) * ((t : ℂ) * w)) * (star y ⬝ᵥ M.mulVec y)).re =
          (star x ⬝ᵥ M.mulVec x).re +
          (((t : ℂ) * w) * z + star ((t : ℂ) * w) * star z).re +
          (star ((t : ℂ) * w) * ((t : ℂ) * w) * (star y ⬝ᵥ M.mulVec y)).re := by
        simp only [Complex.add_re]; ring
      rw [hre_add, h1, h2]
    linarith
  by_cases hz : z = 0
  · change Complex.normSq z ≤ a * b
    rw [hz, Complex.normSq_zero]; exact mul_nonneg ha hb
  have hz_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have h1 := hquad (-1) (star z)
  have h2 := hquad (-b) (star z)
  by_cases hb0 : b = 0
  · -- If `b = 0`, `a - 2 t |z|^2 ≥ 0` for all `t`, forcing `z = 0`, contradiction.
    have hcontra := hquad (-(a + 1) / (2 * Complex.normSq z)) (star z)
    have hmul : (star z * z).re = Complex.normSq z := by
      rw [Complex.star_def, conj_mul_eq_normSq, Complex.ofReal_re]
    rw [hmul, hb0, mul_zero, add_zero] at hcontra
    have hcalc : 2 * (-(a + 1) / (2 * Complex.normSq z)) * Complex.normSq z = -(a + 1) := by
      field_simp [hz_pos.ne']
    linarith
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hopt := hquad (-(1 : ℝ) / b) (star z)
    have hmul : (star z * z).re = Complex.normSq z := by
      rw [Complex.star_def, conj_mul_eq_normSq, Complex.ofReal_re]
    have hns : Complex.normSq (star z) = Complex.normSq z := by
      rw [Complex.star_def, Complex.normSq_conj]
    rw [hmul, hns] at hopt
    have hsimp : a + 2 * (-(1 : ℝ) / b) * Complex.normSq z +
        (-(1 : ℝ) / b) ^ 2 * Complex.normSq z * b =
        a - Complex.normSq z / b := by
      field_simp [hb_pos.ne']; ring
    rw [hsimp] at hopt
    have hle : Complex.normSq z / b ≤ a := by linarith
    exact (div_le_iff₀ hb_pos).mp hle

/-- Diagonal entry of a PSD matrix is bounded by its trace. -/
private theorem psd_diag_le_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (i : ι) :
    (M i i).re ≤ M.trace.re := by
  have hnn (j : ι) : 0 ≤ (M j j).re := by
    let e : ι → ℂ := fun k => if k = j then 1 else 0
    have hq := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg e)).1
    have heq : star e ⬝ᵥ M.mulVec e = M j j := by
      simp only [dotProduct, mulVec, Pi.star_apply, e]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, star_one, one_mul]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ j) h
    rwa [heq] at hq
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)

/-- Every diagonal entry of a trace-1 product-positive matrix satisfies `0 ≤ (V p p).re ≤ 1`. -/
private theorem bp_diag_bounds {d : ℕ} {V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hV : IsProductPositive V) (hVtr : V.trace.re = 1) (p : Fin d × Fin d) :
    0 ≤ (V p p).re ∧ (V p p).re ≤ 1 := by
  have hnn (q : Fin d × Fin d) : 0 ≤ (V q q).re := by
    let ea : Fin d → ℂ := fun i => if i = q.1 then 1 else 0
    let eb : Fin d → ℂ := fun j => if j = q.2 then 1 else 0
    have hq := hV.2 ea eb
    have heq : star (fun r : Fin d × Fin d => ea r.1 * eb r.2) ⬝ᵥ
        V.mulVec (fun r => ea r.1 * eb r.2) = V q q := by
      simp only [dotProduct, mulVec, Pi.star_apply, ea, eb]
      rw [Finset.sum_eq_single q]
      · simp only [↓reduceIte, mul_one, star_one, one_mul]
        rw [Finset.sum_eq_single q]
        · simp
        · intro r _ hr
          by_cases h1 : r.1 = q.1
          · have h2 : r.2 ≠ q.2 := fun h2 => hr (Prod.ext h1 h2)
            simp [h1, h2]
          · simp [h1]
        · intro h; exact absurd (Finset.mem_univ q) h
      · intro r _ hr
        by_cases h1 : r.1 = q.1
        · have h2 : r.2 ≠ q.2 := fun h2 => hr (Prod.ext h1 h2)
          simp [h1, h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ q) h
    rwa [heq] at hq
  refine ⟨hnn p, ?_⟩
  rw [← hVtr, Matrix.trace, Complex.re_sum]
  exact Finset.single_le_sum (fun q _ => hnn q) (Finset.mem_univ p)

/-- Trace of the local compression `M_a (j, l) = ∑ i k, star (a i) V (i, j) (k, l) a k` is bounded
by `‖a‖^2 * Tr V` for any product-positive `V`. -/
private theorem bp_compress_trace_le {d : ℕ}
    {V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hV : IsProductPositive V)
    (a : Fin d → ℂ) :
    (∑ j : Fin d, star (fun p : Fin d × Fin d => a p.1 * (if p.2 = j then (1 : ℂ) else 0)) ⬝ᵥ
      V.mulVec (fun p => a p.1 * (if p.2 = j then (1 : ℂ) else 0))).re ≤
    (∑ i : Fin d, Complex.normSq (a i)) * V.trace.re := by
  let N : ℝ := ∑ i : Fin d, Complex.normSq (a i)
  have hA_psd : ((N : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - vecMulVec a (star a)).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        conjTranspose_one, (posSemidef_vecMulVec_self_star a).isHermitian.eq]
      simp
    · have hexp : star x ⬝ᵥ ((N : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - vecMulVec a (star a)).mulVec x =
          ((N * (∑ i : Fin d, Complex.normSq (x i)) - Complex.normSq (star a ⬝ᵥ x) : ℝ) : ℂ) := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul]
        have h1 : star x ⬝ᵥ x = ((∑ i : Fin d, Complex.normSq (x i) : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          simp only [dotProduct, Pi.star_apply, Complex.star_def, conj_mul_eq_normSq]
        have h2 : star x ⬝ᵥ (vecMulVec a (star a)).mulVec x =
            ((Complex.normSq (star a ⬝ᵥ x) : ℝ) : ℂ) := by
          have hmul : star x ⬝ᵥ (vecMulVec a (star a)).mulVec x =
              star (star a ⬝ᵥ x) * (star a ⬝ᵥ x) := by
            simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply, star_sum, star_mul,
              star_star]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hmul, Complex.star_def, conj_mul_eq_normSq]
        rw [h1, h2]; push_cast; ring
      rw [hexp, Complex.nonneg_iff]
      refine ⟨?_, by simp⟩
      simp only [Complex.ofReal_re, sub_nonneg]
      -- Cauchy–Schwarz `|⟨a, x⟩|^2 ≤ (∑ |a_i|^2) (∑ |x_i|^2)`.
      have hnorm : ‖star a ⬝ᵥ x‖ ≤ ∑ i : Fin d, ‖star (a i) * x i‖ := norm_sum_le _ _
      have hsq1 : Complex.normSq (star a ⬝ᵥ x) ≤ (∑ i : Fin d, ‖a i‖ * ‖x i‖) ^ 2 := by
        have h1 : ‖star a ⬝ᵥ x‖ ^ 2 ≤ (∑ i : Fin d, ‖a i‖ * ‖x i‖) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          calc ‖star a ⬝ᵥ x‖ ≤ ∑ i : Fin d, ‖star (a i) * x i‖ := hnorm
            _ = ∑ i : Fin d, ‖a i‖ * ‖x i‖ := Finset.sum_congr rfl fun i _ => by
                  rw [norm_mul, norm_star]
        rwa [Complex.sq_norm] at h1
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        (fun i => ‖a i‖) (fun i => ‖x i‖)
      have ha_sq : ∑ i : Fin d, ‖a i‖ ^ 2 = N :=
        Finset.sum_congr rfl fun i _ => Complex.sq_norm (a i)
      have hx_sq : ∑ i : Fin d, ‖x i‖ ^ 2 = ∑ i : Fin d, Complex.normSq (x i) :=
        Finset.sum_congr rfl fun i _ => Complex.sq_norm (x i)
      rw [ha_sq, hx_sq] at hcs
      linarith
  obtain ⟨r, w, hw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA_psd
  have htr_id :
      (N : ℂ) * V.trace =
      (∑ j : Fin d, star (fun p : Fin d × Fin d => a p.1 * (if p.2 = j then (1 : ℂ) else 0)) ⬝ᵥ
        V.mulVec (fun p => a p.1 * (if p.2 = j then (1 : ℂ) else 0))) +
      ∑ t : Fin r, ∑ j : Fin d,
        star (fun p : Fin d × Fin d => w t p.1 * (if p.2 = j then (1 : ℂ) else 0)) ⬝ᵥ
          V.mulVec (fun p => w t p.1 * (if p.2 = j then (1 : ℂ) else 0)) := by
    have hsum_j (u : Fin d → ℂ) :
        ∑ j : Fin d, star (fun p : Fin d × Fin d => u p.1 * (if p.2 = j then (1 : ℂ) else 0)) ⬝ᵥ
          V.mulVec (fun p => u p.1 * (if p.2 = j then (1 : ℂ) else 0)) =
        ∑ i : Fin d, ∑ k : Fin d, (vecMulVec u (star u)) k i * ∑ j : Fin d, V (i, j) (k, j) := by
      have h1 (j : Fin d) :
          star (fun p : Fin d × Fin d => u p.1 * (if p.2 = j then (1 : ℂ) else 0)) ⬝ᵥ
            V.mulVec (fun p => u p.1 * (if p.2 = j then (1 : ℂ) else 0)) =
          ∑ i : Fin d, ∑ k : Fin d, (vecMulVec u (star u)) k i * V (i, j) (k, j) := by
        simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type, vecMulVec_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, mul_one, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single j]
          · simp; ring
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro l _ hl; simp [hl]
        · intro h; exact absurd (Finset.mem_univ j) h
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hsum_j]
    have hcomb :
        (∑ i : Fin d, ∑ k : Fin d, (vecMulVec a (star a)) k i * ∑ j : Fin d, V (i, j) (k, j)) +
        ∑ t : Fin r, ∑ i : Fin d, ∑ k : Fin d,
          (vecMulVec (w t) (star (w t))) k i * ∑ j : Fin d, V (i, j) (k, j) =
        ∑ i : Fin d, ∑ k : Fin d,
          ((N : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) k i * ∑ j : Fin d, V (i, j) (k, j) := by
      have hswap :
          (∑ t : Fin r, ∑ i : Fin d, ∑ k : Fin d,
            (vecMulVec (w t) (star (w t))) k i * ∑ j : Fin d, V (i, j) (k, j)) =
          ∑ i : Fin d, ∑ k : Fin d,
            (∑ t : Fin r, vecMulVec (w t) (star (w t))) k i * ∑ j : Fin d, V (i, j) (k, j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_mul, Matrix.sum_apply]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← add_mul, ← hw]
      simp only [Matrix.sub_apply]; ring
    rw [hcomb]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
      Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    symm
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one, Finset.mul_sum]
    · intro k _ hk; simp [hk]
    · intro hc; exact absurd (Finset.mem_univ i) hc
  have hre := congrArg Complex.re htr_id
  rw [Complex.re_ofReal_mul, Complex.add_re, Complex.re_sum, Complex.re_sum] at hre
  have hrem_nn : 0 ≤ ∑ t : Fin r, (∑ j : Fin d,
      star (fun p : Fin d × Fin d => w t p.1 * (if p.2 = j then (1 : ℂ) else 0)) ⬝ᵥ
        V.mulVec (fun p => w t p.1 * (if p.2 = j then (1 : ℂ) else 0))).re :=
    Finset.sum_nonneg fun t _ => by
      rw [Complex.re_sum]
      exact Finset.sum_nonneg fun j _ => hV.2 (w t) (fun l => if l = j then 1 else 0)
  rw [Complex.re_sum]
  change _ ≤ N * V.trace.re
  linarith

/-- Symmetric version of `bp_compress_trace_le` compressing the second factor instead of the first. -/
private theorem bp_compress_trace_le_snd {d : ℕ}
    {V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hV : IsProductPositive V)
    (b : Fin d → ℂ) :
    (∑ i : Fin d, star (fun p : Fin d × Fin d => (if p.1 = i then (1 : ℂ) else 0) * b p.2) ⬝ᵥ
      V.mulVec (fun p => (if p.1 = i then (1 : ℂ) else 0) * b p.2)).re ≤
    (∑ j : Fin d, Complex.normSq (b j)) * V.trace.re := by
  let V' : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := fun p q => V (p.2, p.1) (q.2, q.1)
  have hV' : IsProductPositive V' := by
    refine ⟨?_, fun x y => ?_⟩
    · ext p q
      rw [conjTranspose_apply]
      have h := congrFun (congrFun hV.1.eq (p.2, p.1)) (q.2, q.1)
      simpa [V', conjTranspose_apply] using h
    · have heq : star (fun p : Fin d × Fin d => x p.1 * y p.2) ⬝ᵥ
          V'.mulVec (fun p => x p.1 * y p.2) =
          star (fun p : Fin d × Fin d => y p.1 * x p.2) ⬝ᵥ
            V.mulVec (fun p => y p.1 * x p.2) := by
        simp only [V', dotProduct, mulVec, Pi.star_apply, star_mul, Fintype.sum_prod_type,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [heq]; exact hV.2 y x
  have htr : V'.trace.re = V.trace.re := by
    simp only [V', Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Complex.re_sum]
    exact Finset.sum_comm
  have hsum_eq :
      (∑ i : Fin d, star (fun p : Fin d × Fin d => (if p.1 = i then (1 : ℂ) else 0) * b p.2) ⬝ᵥ
        V.mulVec (fun p => (if p.1 = i then (1 : ℂ) else 0) * b p.2)) =
      ∑ i : Fin d, star (fun p : Fin d × Fin d => b p.1 * (if p.2 = i then (1 : ℂ) else 0)) ⬝ᵥ
        V'.mulVec (fun p => b p.1 * (if p.2 = i then (1 : ℂ) else 0)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [V', dotProduct, mulVec, Pi.star_apply, star_mul, Fintype.sum_prod_type,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  rw [hsum_eq, ← htr]
  exact bp_compress_trace_le hV' b

/-- Tangential Cauchy–Schwarz bounds (`PROOF_v143.md §3`) on phase-vector compressions of `V`. -/
theorem bp_phase_tangential_bounds {d : ℕ} (hd : 3 ≤ d)
    {V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hV : IsProductPositive V) (hVtr : V.trace.re = 1)
    (h : Fin d → Fin 5) :
    let u := (V * cyclicR d).trace.re
    let eps := Real.sqrt ((d : ℝ) * u)
    (∀ i : Fin d,
      ‖∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        V (i, j) (k, l) * star (phaseVec h j) * phaseVec h k * phaseVec h l‖ ≤ eps) ∧
    (∀ j : Fin d,
      ‖∑ i : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        V (i, j) (k, l) * star (phaseVec h i) * phaseVec h k * phaseVec h l‖ ≤ eps) := by
  intro u eps
  obtain ⟨hu0, hph, _⟩ := bp_trace_cyclicR_ge hd hV
  have hd_nn : (0 : ℝ) ≤ d := by positivity
  have heps_nn : 0 ≤ eps := Real.sqrt_nonneg _
  have hnorm_a : ∑ i : Fin d, Complex.normSq (phaseVec h i) = (d : ℝ) := by
    simp [phaseVec_normSq]
  -- Bound 1: compress factor 2 with `phaseVec h`.
  have h1 (i : Fin d) :
      ‖∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        V (i, j) (k, l) * star (phaseVec h j) * phaseVec h k * phaseVec h l‖ ≤ eps := by
    let M : Matrix (Fin d) (Fin d) ℂ := fun p r =>
      ∑ j : Fin d, ∑ l : Fin d, star (phaseVec h j) * V (p, j) (r, l) * phaseVec h l
    have hM_psd : M.PosSemidef := by
      rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · ext p r
        rw [conjTranspose_apply]
        dsimp only [M]
        simp only [star_sum, star_mul, star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        have hh := congrFun (congrFun hV.1.eq (p, j)) (r, l)
        simp only [conjTranspose_apply] at hh
        rw [← hh]; ring
      · have hquad : star x ⬝ᵥ M.mulVec x =
            star (fun p : Fin d × Fin d => x p.1 * phaseVec h p.2) ⬝ᵥ
              V.mulVec (fun p => x p.1 * phaseVec h p.2) := by
          simp only [M, dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type, star_mul,
            Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun l _ => by ring
        rw [hquad, Complex.nonneg_iff]
        refine ⟨hV.2 x (phaseVec h), ?_⟩
        have hself : star (star (fun p : Fin d × Fin d => x p.1 * phaseVec h p.2) ⬝ᵥ
              V.mulVec (fun p => x p.1 * phaseVec h p.2)) =
            star (fun p : Fin d × Fin d => x p.1 * phaseVec h p.2) ⬝ᵥ
              V.mulVec (fun p => x p.1 * phaseVec h p.2) := by
          simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, star_star, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          have hh := congrFun (congrFun hV.1.eq p) q
          simp only [conjTranspose_apply] at hh
          rw [← hh]; ring
        have him := congrArg Complex.im hself
        simp only [Complex.star_def, Complex.conj_im] at him
        linarith
    have hMtr : M.trace.re ≤ (d : ℝ) := by
      have htr_eq : M.trace =
          ∑ p : Fin d, star (fun q : Fin d × Fin d => (if q.1 = p then (1 : ℂ) else 0) * phaseVec h q.2) ⬝ᵥ
            V.mulVec (fun q => (if q.1 = p then (1 : ℂ) else 0) * phaseVec h q.2) := by
        simp only [Matrix.trace, M, dotProduct, mulVec, Pi.star_apply,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => ?_
        symm
        rw [Finset.sum_eq_single p]
        · simp only [↓reduceIte, one_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single p]
          · simp only [↓reduceIte, one_mul]
            refine Finset.sum_congr rfl fun l _ => by ring
          · intro r _ hr; refine Finset.sum_eq_zero fun l _ => by simp [hr]
          · intro hc; exact absurd (Finset.mem_univ p) hc
        · intro r _ hr; refine Finset.sum_eq_zero fun j _ => by simp [hr]
        · intro hc; exact absurd (Finset.mem_univ p) hc
      rw [htr_eq]
      have hle := bp_compress_trace_le_snd hV (phaseVec h)
      rw [hnorm_a, hVtr, mul_one] at hle
      exact hle
    let ei : Fin d → ℂ := fun p => if p = i then 1 else 0
    have hcs := psd_cauchy_schwarz hM_psd ei (phaseVec h)
    have hL : star ei ⬝ᵥ M.mulVec (phaseVec h) =
        ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          V (i, j) (k, l) * star (phaseVec h j) * phaseVec h k * phaseVec h l := by
      simp only [dotProduct, mulVec, Pi.star_apply, ei, M]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, star_one, one_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      · intro p _ hp; simp [hp]
      · intro hc; exact absurd (Finset.mem_univ i) hc
    have hdiag : (star ei ⬝ᵥ M.mulVec ei).re ≤ (d : ℝ) := by
      have heq : star ei ⬝ᵥ M.mulVec ei = M i i := by
        simp only [dotProduct, mulVec, Pi.star_apply, ei]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, star_one, one_mul]
          rw [Finset.sum_eq_single i]
          · simp
          · intro p _ hp; simp [hp]
          · intro hc; exact absurd (Finset.mem_univ i) hc
        · intro p _ hp; simp [hp]
        · intro hc; exact absurd (Finset.mem_univ i) hc
      rw [heq]
      exact (psd_diag_le_trace hM_psd i).trans hMtr
    have hR : (star (phaseVec h) ⬝ᵥ M.mulVec (phaseVec h)).re ≤ u := by
      have heq : star (phaseVec h) ⬝ᵥ M.mulVec (phaseVec h) =
          star (phaseProd h) ⬝ᵥ V.mulVec (phaseProd h) := by
        simp only [dotProduct, mulVec, Pi.star_apply, M, phaseProd, star_mul, Fintype.sum_prod_type,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [heq]; exact hph h
    have hdiag_nn : 0 ≤ (star ei ⬝ᵥ M.mulVec ei).re :=
      (Complex.nonneg_iff.mp (hM_psd.dotProduct_mulVec_nonneg ei)).1
    have hR_nn : 0 ≤ (star (phaseVec h) ⬝ᵥ M.mulVec (phaseVec h)).re :=
      (Complex.nonneg_iff.mp (hM_psd.dotProduct_mulVec_nonneg (phaseVec h))).1
    rw [hL] at hcs
    have hsq : ‖∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        V (i, j) (k, l) * star (phaseVec h j) * phaseVec h k * phaseVec h l‖ ^ 2 ≤ (d : ℝ) * u := by
      rw [Complex.sq_norm]
      calc Complex.normSq _
          ≤ (star ei ⬝ᵥ M.mulVec ei).re * (star (phaseVec h) ⬝ᵥ M.mulVec (phaseVec h)).re := hcs
        _ ≤ (d : ℝ) * u := mul_le_mul hdiag hR hR_nn hd_nn
    exact Real.le_sqrt_of_sq_le hsq
  -- Bound 2: compress factor 1 with `phaseVec h`.
  have h2 (j : Fin d) :
      ‖∑ i : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        V (i, j) (k, l) * star (phaseVec h i) * phaseVec h k * phaseVec h l‖ ≤ eps := by
    let M : Matrix (Fin d) (Fin d) ℂ := fun p r =>
      ∑ i : Fin d, ∑ k : Fin d, star (phaseVec h i) * V (i, p) (k, r) * phaseVec h k
    have hM_psd : M.PosSemidef := by
      rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun y => ?_⟩
      · ext p r
        rw [conjTranspose_apply]
        dsimp only [M]
        simp only [star_sum, star_mul, star_star]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        have hh := congrFun (congrFun hV.1.eq (i, p)) (k, r)
        simp only [conjTranspose_apply] at hh
        rw [← hh]; ring
      · have hquad : star y ⬝ᵥ M.mulVec y =
            star (fun p : Fin d × Fin d => phaseVec h p.1 * y p.2) ⬝ᵥ
              V.mulVec (fun p => phaseVec h p.1 * y p.2) := by
          simp only [M, dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type, star_mul,
            Finset.mul_sum, Finset.sum_mul]
          have hsw1 : ∀ p : Fin d,
              (∑ r : Fin d, ∑ i : Fin d, ∑ k : Fin d,
                star (y p) * (star (phaseVec h i) * V (i, p) (k, r) * phaseVec h k * y r)) =
              ∑ i : Fin d, ∑ k : Fin d, ∑ r : Fin d,
                star (y p) * (star (phaseVec h i) * V (i, p) (k, r) * phaseVec h k * y r) := fun p => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          simp_rw [hsw1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ =>
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring
        rw [hquad, Complex.nonneg_iff]
        refine ⟨hV.2 (phaseVec h) y, ?_⟩
        have hself : star (star (fun p : Fin d × Fin d => phaseVec h p.1 * y p.2) ⬝ᵥ
              V.mulVec (fun p => phaseVec h p.1 * y p.2)) =
            star (fun p : Fin d × Fin d => phaseVec h p.1 * y p.2) ⬝ᵥ
              V.mulVec (fun p => phaseVec h p.1 * y p.2) := by
          simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, star_star, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          have hh := congrFun (congrFun hV.1.eq p) q
          simp only [conjTranspose_apply] at hh
          rw [← hh]; ring
        have him := congrArg Complex.im hself
        simp only [Complex.star_def, Complex.conj_im] at him
        linarith
    have hMtr : M.trace.re ≤ (d : ℝ) := by
      have htr_eq : M.trace =
          ∑ p : Fin d, star (fun q : Fin d × Fin d => phaseVec h q.1 * (if q.2 = p then (1 : ℂ) else 0)) ⬝ᵥ
            V.mulVec (fun q => phaseVec h q.1 * (if q.2 = p then (1 : ℂ) else 0)) := by
        simp only [Matrix.trace, M, dotProduct, mulVec, Pi.star_apply,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        symm
        rw [Finset.sum_eq_single p]
        · simp only [↓reduceIte, mul_one, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single p]
          · simp only [↓reduceIte, mul_one]; ring
          · intro l _ hl; simp [hl]
          · intro hc; exact absurd (Finset.mem_univ p) hc
        · intro l _ hl; simp [hl]
        · intro hc; exact absurd (Finset.mem_univ p) hc
      rw [htr_eq]
      have hle := bp_compress_trace_le hV (phaseVec h)
      rw [hnorm_a, hVtr, mul_one] at hle
      exact hle
    let ej : Fin d → ℂ := fun p => if p = j then 1 else 0
    have hcs := psd_cauchy_schwarz hM_psd ej (phaseVec h)
    have hL : star ej ⬝ᵥ M.mulVec (phaseVec h) =
        ∑ i : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          V (i, j) (k, l) * star (phaseVec h i) * phaseVec h k * phaseVec h l := by
      simp only [dotProduct, mulVec, Pi.star_apply, ej, M]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, star_one, one_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      · intro p _ hp; simp [hp]
      · intro hc; exact absurd (Finset.mem_univ j) hc
    have hdiag : (star ej ⬝ᵥ M.mulVec ej).re ≤ (d : ℝ) := by
      have heq : star ej ⬝ᵥ M.mulVec ej = M j j := by
        simp only [dotProduct, mulVec, Pi.star_apply, ej]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, star_one, one_mul]
          rw [Finset.sum_eq_single j]
          · simp
          · intro p _ hp; simp [hp]
          · intro hc; exact absurd (Finset.mem_univ j) hc
        · intro p _ hp; simp [hp]
        · intro hc; exact absurd (Finset.mem_univ j) hc
      rw [heq]
      exact (psd_diag_le_trace hM_psd j).trans hMtr
    have hR : (star (phaseVec h) ⬝ᵥ M.mulVec (phaseVec h)).re ≤ u := by
      have heq : star (phaseVec h) ⬝ᵥ M.mulVec (phaseVec h) =
          star (phaseProd h) ⬝ᵥ V.mulVec (phaseProd h) := by
        simp only [dotProduct, mulVec, Pi.star_apply, M, phaseProd, star_mul, Fintype.sum_prod_type,
          Finset.mul_sum, Finset.sum_mul]
        have hsw1 : ∀ p : Fin d,
            (∑ l : Fin d, ∑ i : Fin d, ∑ k : Fin d,
              star (phaseVec h p) * (star (phaseVec h i) * V (i, p) (k, l) * phaseVec h k * phaseVec h l)) =
            ∑ i : Fin d, ∑ k : Fin d, ∑ l : Fin d,
              star (phaseVec h p) * (star (phaseVec h i) * V (i, p) (k, l) * phaseVec h k * phaseVec h l) := fun p => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        simp_rw [hsw1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [heq]; exact hph h
    have hdiag_nn : 0 ≤ (star ej ⬝ᵥ M.mulVec ej).re :=
      (Complex.nonneg_iff.mp (hM_psd.dotProduct_mulVec_nonneg ej)).1
    have hR_nn : 0 ≤ (star (phaseVec h) ⬝ᵥ M.mulVec (phaseVec h)).re :=
      (Complex.nonneg_iff.mp (hM_psd.dotProduct_mulVec_nonneg (phaseVec h))).1
    rw [hL] at hcs
    have hsq : ‖∑ i : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        V (i, j) (k, l) * star (phaseVec h i) * phaseVec h k * phaseVec h l‖ ^ 2 ≤ (d : ℝ) * u := by
      rw [Complex.sq_norm]
      calc Complex.normSq _
          ≤ (star ej ⬝ᵥ M.mulVec ej).re * (star (phaseVec h) ⬝ᵥ M.mulVec (phaseVec h)).re := hcs
        _ ≤ (d : ℝ) * u := mul_le_mul hdiag hR hR_nn hd_nn
    exact Real.le_sqrt_of_sq_le hsq
  exact ⟨h1, h2⟩

/-- Fifth-root Fourier extraction on a 3-index sum `∑ j' k' l', F j' k' l' h_{j'}⁻¹ h_{k'} h_{l'}`:
whenever `j ∉ {k, l}`, the Fourier coefficient isolates `F j k k` (if `k = l`) or
`F j k l + F j l k` (if `k ≠ l`). -/
private theorem fourier_extract_three {d : ℕ}
    (F : Fin d → Fin d → Fin d → ℂ) (eps : ℝ) (_heps : 0 ≤ eps)
    (hbnd : ∀ h : Fin d → Fin 5,
      ‖∑ j' : Fin d, ∑ k' : Fin d, ∑ l' : Fin d,
        F j' k' l' * star (phaseVec h j') * phaseVec h k' * phaseVec h l'‖ ≤ eps)
    (j k l : Fin d) (hjk : j ≠ k) (hjl : j ≠ l) :
    ‖if k = l then F j k k else F j k l + F j l k‖ ≤ eps := by
  let avg : ℂ := (((5 : ℝ) ^ d : ℂ)⁻¹) * ∑ h : Fin d → Fin 5,
    (phaseVec h j * star (phaseVec h k) * star (phaseVec h l)) *
    (∑ j' : Fin d, ∑ k' : Fin d, ∑ l' : Fin d,
      F j' k' l' * star (phaseVec h j') * phaseVec h k' * phaseVec h l')
  have hnorm_avg : ‖avg‖ ≤ eps := by
    have h5pos : (0 : ℝ) < (5 : ℝ) ^ d := by positivity
    dsimp only [avg]
    rw [norm_mul, norm_inv, show ‖((5 : ℝ) ^ d : ℂ)‖ = (5 : ℝ) ^ d by
      rw [← Complex.ofReal_pow, Complex.norm_of_nonneg h5pos.le]]
    have hsum_le : ‖∑ h : Fin d → Fin 5,
        (phaseVec h j * star (phaseVec h k) * star (phaseVec h l)) *
        (∑ j' : Fin d, ∑ k' : Fin d, ∑ l' : Fin d,
          F j' k' l' * star (phaseVec h j') * phaseVec h k' * phaseVec h l')‖ ≤
        ((5 : ℝ) ^ d) * eps := by
      calc ‖∑ h : Fin d → Fin 5, _‖
          ≤ ∑ h : Fin d → Fin 5,
              ‖(phaseVec h j * star (phaseVec h k) * star (phaseVec h l)) *
               (∑ j' : Fin d, ∑ k' : Fin d, ∑ l' : Fin d,
                 F j' k' l' * star (phaseVec h j') * phaseVec h k' * phaseVec h l')‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _h : Fin d → Fin 5, eps := by
            refine Finset.sum_le_sum fun h _ => ?_
            have hn (r : Fin d) : ‖phaseVec h r‖ = 1 := by
              rw [Complex.norm_def, phaseVec_normSq, Real.sqrt_one]
            rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star, hn, hn, hn, one_mul, one_mul,
              one_mul]
            exact hbnd h
        _ = ((5 : ℝ) ^ d) * eps := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
              Finset.prod_const, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc ((5 : ℝ) ^ d)⁻¹ * ‖∑ h : Fin d → Fin 5, _‖
        ≤ ((5 : ℝ) ^ d)⁻¹ * (((5 : ℝ) ^ d) * eps) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h5pos.le)
      _ = eps := by rw [← mul_assoc, inv_mul_cancel₀ h5pos.ne', one_mul]
  have havg_eq : avg = if k = l then F j k k else F j k l + F j l k := by
    have hexp_h (h : Fin d → Fin 5) (j' k' l' : Fin d) :
        (phaseVec h j * star (phaseVec h k) * star (phaseVec h l)) *
        (star (phaseVec h j') * phaseVec h k' * phaseVec h l') =
        ∏ r : Fin d, zeta5 ^ ((((if r = k' then (1 : ℤ) else 0) + (if r = l' then 1 else 0) +
          (if r = j then 1 else 0)) - ((if r = j' then 1 else 0) + (if r = k then 1 else 0) +
          (if r = l then 1 else 0))) * ((h r).val : ℤ)) := by
      have hsplit (r : Fin d) :
          zeta5 ^ ((((if r = k' then (1 : ℤ) else 0) + (if r = l' then 1 else 0) +
            (if r = j then 1 else 0)) - ((if r = j' then 1 else 0) + (if r = k then 1 else 0) +
            (if r = l then 1 else 0))) * ((h r).val : ℤ)) =
          (if r = k' then phaseVec h r else 1) * (if r = l' then phaseVec h r else 1) *
          (if r = j then phaseVec h r else 1) * (if r = j' then star (phaseVec h r) else 1) *
          (if r = k then star (phaseVec h r) else 1) * (if r = l then star (phaseVec h r) else 1) := by
        have hpos (a : Fin d) : zeta5 ^ ((if r = a then (1 : ℤ) else 0) * ((h r).val : ℤ)) =
            if r = a then phaseVec h r else 1 := by split_ifs <;> simp [phaseVec]
        have hneg (a : Fin d) : zeta5 ^ ((-(if r = a then (1 : ℤ) else 0)) * ((h r).val : ℤ)) =
            if r = a then star (phaseVec h r) else 1 := by split_ifs <;> simp [star_phaseVec]
        have heq :
            (((if r = k' then (1 : ℤ) else 0) + (if r = l' then 1 else 0) +
              (if r = j then 1 else 0)) - ((if r = j' then 1 else 0) + (if r = k then 1 else 0) +
              (if r = l then 1 else 0))) * ((h r).val : ℤ) =
            (if r = k' then (1 : ℤ) else 0) * ((h r).val : ℤ) +
            (if r = l' then (1 : ℤ) else 0) * ((h r).val : ℤ) +
            (if r = j then (1 : ℤ) else 0) * ((h r).val : ℤ) +
            (-(if r = j' then (1 : ℤ) else 0)) * ((h r).val : ℤ) +
            (-(if r = k then (1 : ℤ) else 0)) * ((h r).val : ℤ) +
            (-(if r = l then (1 : ℤ) else 0)) * ((h r).val : ℤ) := by ring
        rw [heq, zpow_add₀ zeta5_ne_zero, zpow_add₀ zeta5_ne_zero, zpow_add₀ zeta5_ne_zero,
          zpow_add₀ zeta5_ne_zero, zpow_add₀ zeta5_ne_zero,
          hpos, hpos, hpos, hneg, hneg, hneg]
      simp only [hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    have hcond_iff (j' k' l' : Fin d) :
        (∀ r : Fin d, (5 : ℤ) ∣ (((if r = k' then (1 : ℤ) else 0) + (if r = l' then 1 else 0) +
          (if r = j then 1 else 0)) - ((if r = j' then 1 else 0) + (if r = k then 1 else 0) +
          (if r = l then 1 else 0)))) ↔
        (j' = j ∧ ((k' = k ∧ l' = l) ∨ (k' = l ∧ l' = k))) := by
      have hsmall (r : Fin d) :
          ((5 : ℤ) ∣ (((if r = k' then (1 : ℤ) else 0) + (if r = l' then 1 else 0) +
            (if r = j then 1 else 0)) - ((if r = j' then 1 else 0) + (if r = k then 1 else 0) +
            (if r = l then 1 else 0)))) ↔
          ((if r = k' then (1 : ℤ) else 0) + (if r = l' then 1 else 0) + (if r = j then 1 else 0) =
           (if r = j' then 1 else 0) + (if r = k then 1 else 0) + (if r = l then 1 else 0)) := by
        split_ifs <;> omega
      simp_rw [hsmall]
      constructor
      · intro hall
        have hj0 := hall j
        simp only [↓reduceIte, hjk, hjl] at hj0
        have hj' : j' = j := by
          by_contra hne
          have : ¬(j = j') := Ne.symm hne
          simp only [this, ↓reduceIte] at hj0
          split_ifs at hj0 <;> omega
        subst hj'
        refine ⟨rfl, ?_⟩
        have hpair : ∀ r : Fin d,
            (5 : ℤ) ∣ ((if r = k' then (1 : ℤ) else 0) + (if r = l' then 1 else 0) -
              (if r = k then 1 else 0) - (if r = l then 1 else 0)) := fun r => by
          have hr := hall r
          have : (if r = k' then (1 : ℤ) else 0) + (if r = l' then 1 else 0) -
              (if r = k then 1 else 0) - (if r = l then 1 else 0) = 0 := by linarith
          rw [this]; exact dvd_zero _
        rcases (pair_exp_zero_iff (k', l') (k, l)).mp hpair with h1 | h2
        · left; exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
        · right; exact h2
      · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ r <;> ring
    dsimp only [avg]
    have hreord :
        ∑ h : Fin d → Fin 5,
          (phaseVec h j * star (phaseVec h k) * star (phaseVec h l)) *
          (∑ j' : Fin d, ∑ k' : Fin d, ∑ l' : Fin d,
            F j' k' l' * star (phaseVec h j') * phaseVec h k' * phaseVec h l') =
        ∑ j' : Fin d, ∑ k' : Fin d, ∑ l' : Fin d,
          F j' k' l' * (if j' = j ∧ ((k' = k ∧ l' = l) ∨ (k' = l ∧ l' = k)) then ((5 : ℝ) ^ d : ℂ) else 0) := by
      have h1 (h : Fin d → Fin 5) :
          (phaseVec h j * star (phaseVec h k) * star (phaseVec h l)) *
          (∑ j' : Fin d, ∑ k' : Fin d, ∑ l' : Fin d,
            F j' k' l' * star (phaseVec h j') * phaseVec h k' * phaseVec h l') =
          ∑ j' : Fin d, ∑ k' : Fin d, ∑ l' : Fin d,
            F j' k' l' * ((phaseVec h j * star (phaseVec h k) * star (phaseVec h l)) *
              (star (phaseVec h j') * phaseVec h k' * phaseVec h l')) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l' _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l' _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [hexp_h, sum_phase_exp, hcond_iff]
    rw [hreord, Finset.sum_eq_single j]
    · have h5ne : ((5 : ℝ) ^ d : ℂ) ≠ 0 := by positivity
      by_cases hkl : k = l
      · subst hkl
        rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single k]
          · simp only [true_and, or_self, ↓reduceIte]
            rw [← mul_assoc, mul_comm (((5 : ℝ) ^ d : ℂ)⁻¹), mul_assoc,
              inv_mul_cancel₀ h5ne, mul_one]
          · intro l' _ hl'; simp [hl']
          · intro hc; exact absurd (Finset.mem_univ k) hc
        · intro k' _ hk'; refine Finset.sum_eq_zero fun l' _ => by simp [hk']
        · intro hc; exact absurd (Finset.mem_univ k) hc
      · simp only [hkl, ↓reduceIte]
        have hsum2 :
            ∑ k' : Fin d, ∑ l' : Fin d,
              F j k' l' * (if True ∧ ((k' = k ∧ l' = l) ∨ (k' = l ∧ l' = k)) then ((5 : ℝ) ^ d : ℂ) else 0) =
            (F j k l + F j l k) * ((5 : ℝ) ^ d : ℂ) := by
          have hk_split :
              ∑ k' : Fin d, ∑ l' : Fin d,
                F j k' l' * (if True ∧ ((k' = k ∧ l' = l) ∨ (k' = l ∧ l' = k)) then ((5 : ℝ) ^ d : ℂ) else 0) =
              ∑ k' ∈ ({k, l} : Finset (Fin d)), ∑ l' : Fin d,
                F j k' l' * (if True ∧ ((k' = k ∧ l' = l) ∨ (k' = l ∧ l' = k)) then ((5 : ℝ) ^ d : ℂ) else 0) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun k' _ hk' => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
            refine Finset.sum_eq_zero fun l' _ => by simp [hk'.1, hk'.2]
          rw [hk_split, Finset.sum_pair hkl]
          have hA : ∑ l' : Fin d,
              F j k l' * (if True ∧ ((k = k ∧ l' = l) ∨ (k = l ∧ l' = k)) then ((5 : ℝ) ^ d : ℂ) else 0) =
              F j k l * ((5 : ℝ) ^ d : ℂ) := by
            rw [Finset.sum_eq_single l]
            · simp
            · intro l' _ hl'; simp [hl', hkl]
            · intro hc; exact absurd (Finset.mem_univ l) hc
          have hB : ∑ l' : Fin d,
              F j l l' * (if True ∧ ((l = k ∧ l' = l) ∨ (l = l ∧ l' = k)) then ((5 : ℝ) ^ d : ℂ) else 0) =
              F j l k * ((5 : ℝ) ^ d : ℂ) := by
            rw [Finset.sum_eq_single k]
            · simp
            · intro l' _ hl'; simp [hl', Ne.symm hkl]
            · intro hc; exact absurd (Finset.mem_univ k) hc
          rw [hA, hB]; ring
        simp only [true_and]
        rw [show ∑ k' : Fin d, ∑ l' : Fin d,
            F j k' l' * (if (k' = k ∧ l' = l) ∨ (k' = l ∧ l' = k) then ((5 : ℝ) ^ d : ℂ) else 0) =
            (F j k l + F j l k) * ((5 : ℝ) ^ d : ℂ) by simpa only [true_and] using hsum2]
        rw [← mul_assoc, mul_comm (((5 : ℝ) ^ d : ℂ)⁻¹), mul_assoc,
          inv_mul_cancel₀ h5ne, mul_one]
    · intro j' _ hj'; refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun l' _ => by
        simp [hj']
    · intro hc; exact absurd (Finset.mem_univ j) hc
  rwa [havg_eq] at hnorm_avg

/-- Local PSD shared-coordinate bound (`PROOF_v143.md §3`): if `(i, j) ∈ B`, every entry sharing
a coordinate with `(i, j)` in the same tensor factor has modulus `≤ √u`. -/
private theorem bp_shared_coord_B_bound {d : ℕ} (hd : 3 ≤ d)
    {V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hV : IsProductPositive V) (hVtr : V.trace.re = 1) :
    let u := (V * cyclicR d).trace.re
    (∀ i j l : Fin d, i ≠ j → j.val ≠ (i.val + 1) % d → ‖V (i, j) (i, l)‖ ≤ Real.sqrt u) ∧
    (∀ i j k : Fin d, i ≠ j → j.val ≠ (i.val + 1) % d → ‖V (i, j) (k, j)‖ ≤ Real.sqrt u) := by
  intro u
  obtain ⟨hu0, _, hB_bd⟩ := bp_trace_cyclicR_ge hd hV
  constructor
  · intro i j l hij hB
    let M : Matrix (Fin d) (Fin d) ℂ := fun p q => V (i, p) (i, q)
    have hM_psd : M.PosSemidef := by
      rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun y => ?_⟩
      · ext p q
        rw [conjTranspose_apply]
        have h := congrFun (congrFun hV.1.eq (i, p)) (i, q)
        simpa [M, conjTranspose_apply] using h
      · let ei : Fin d → ℂ := fun r => if r = i then 1 else 0
        have heq : star y ⬝ᵥ M.mulVec y =
            star (fun r : Fin d × Fin d => ei r.1 * y r.2) ⬝ᵥ
              V.mulVec (fun r => ei r.1 * y r.2) := by
          simp only [dotProduct, mulVec, Pi.star_apply, M, ei, Fintype.sum_prod_type]
          symm
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, one_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            congr 1
            rw [Finset.sum_eq_single i]
            · simp only [↓reduceIte, one_mul]
            · intro r _ hr; refine Finset.sum_eq_zero fun q _ => by simp [hr]
            · intro hc; exact absurd (Finset.mem_univ i) hc
          · intro r _ hr; refine Finset.sum_eq_zero fun p _ => by simp [hr]
          · intro hc; exact absurd (Finset.mem_univ i) hc
        rw [heq, Complex.nonneg_iff]
        refine ⟨hV.2 ei y, ?_⟩
        have hself : star (star (fun r : Fin d × Fin d => ei r.1 * y r.2) ⬝ᵥ
              V.mulVec (fun r => ei r.1 * y r.2)) =
            star (fun r : Fin d × Fin d => ei r.1 * y r.2) ⬝ᵥ
              V.mulVec (fun r => ei r.1 * y r.2) := by
          simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, star_star, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          have hh := congrFun (congrFun hV.1.eq p) q
          simp only [conjTranspose_apply] at hh
          rw [← hh]; ring
        have him := congrArg Complex.im hself
        simp only [Complex.star_def, Complex.conj_im] at him
        linarith
    let ej : Fin d → ℂ := fun r => if r = j then 1 else 0
    let el : Fin d → ℂ := fun r => if r = l then 1 else 0
    have hcs := psd_cauchy_schwarz hM_psd ej el
    have heval (a b : Fin d) :
        star (fun r : Fin d => if r = a then (1 : ℂ) else 0) ⬝ᵥ
          M.mulVec (fun r => if r = b then (1 : ℂ) else 0) = V (i, a) (i, b) := by
      simp only [dotProduct, mulVec, Pi.star_apply, M]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, star_one, one_mul]
        rw [Finset.sum_eq_single b]
        · simp
        · intro r _ hr; simp [hr]
        · intro hc; exact absurd (Finset.mem_univ b) hc
      · intro r _ hr; simp [hr]
      · intro hc; exact absurd (Finset.mem_univ a) hc
    rw [heval j l, heval j j, heval l l] at hcs
    have hjj := hB_bd (i, j) hij hB
    have hll := bp_diag_bounds hV hVtr (i, l)
    have hsq : ‖V (i, j) (i, l)‖ ^ 2 ≤ u := by
      rw [Complex.sq_norm]
      nlinarith
    exact Real.le_sqrt_of_sq_le hsq
  · intro i j k hij hB
    let M : Matrix (Fin d) (Fin d) ℂ := fun p q => V (p, j) (q, j)
    have hM_psd : M.PosSemidef := by
      rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · ext p q
        rw [conjTranspose_apply]
        have h := congrFun (congrFun hV.1.eq (p, j)) (q, j)
        simpa [M, conjTranspose_apply] using h
      · let ej : Fin d → ℂ := fun r => if r = j then 1 else 0
        have heq : star x ⬝ᵥ M.mulVec x =
            star (fun r : Fin d × Fin d => x r.1 * ej r.2) ⬝ᵥ
              V.mulVec (fun r => x r.1 * ej r.2) := by
          simp only [dotProduct, mulVec, Pi.star_apply, M, ej, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p _ => ?_
          symm
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte, mul_one]
            congr 1
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_eq_single j]
            · simp only [↓reduceIte, mul_one]
            · intro r _ hr; simp [hr]
            · intro hc; exact absurd (Finset.mem_univ j) hc
          · intro r _ hr; simp [hr]
          · intro hc; exact absurd (Finset.mem_univ j) hc
        rw [heq, Complex.nonneg_iff]
        refine ⟨hV.2 x ej, ?_⟩
        have hself : star (star (fun r : Fin d × Fin d => x r.1 * ej r.2) ⬝ᵥ
              V.mulVec (fun r => x r.1 * ej r.2)) =
            star (fun r : Fin d × Fin d => x r.1 * ej r.2) ⬝ᵥ
              V.mulVec (fun r => x r.1 * ej r.2) := by
          simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, star_star, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          have hh := congrFun (congrFun hV.1.eq p) q
          simp only [conjTranspose_apply] at hh
          rw [← hh]; ring
        have him := congrArg Complex.im hself
        simp only [Complex.star_def, Complex.conj_im] at him
        linarith
    let ei : Fin d → ℂ := fun r => if r = i then 1 else 0
    let ek : Fin d → ℂ := fun r => if r = k then 1 else 0
    have hcs := psd_cauchy_schwarz hM_psd ei ek
    have heval (a b : Fin d) :
        star (fun r : Fin d => if r = a then (1 : ℂ) else 0) ⬝ᵥ
          M.mulVec (fun r => if r = b then (1 : ℂ) else 0) = V (a, j) (b, j) := by
      simp only [dotProduct, mulVec, Pi.star_apply, M]
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, star_one, one_mul]
        rw [Finset.sum_eq_single b]
        · simp
        · intro r _ hr; simp [hr]
        · intro hc; exact absurd (Finset.mem_univ b) hc
      · intro r _ hr; simp [hr]
      · intro hc; exact absurd (Finset.mem_univ a) hc
    rw [heval i k, heval i i, heval k k] at hcs
    have hii := hB_bd (i, j) hij hB
    have hkk := bp_diag_bounds hV hVtr (k, j)
    have hsq : ‖V (i, j) (k, j)‖ ^ 2 ≤ u := by
      rw [Complex.sq_norm]
      nlinarith
    exact Real.le_sqrt_of_sq_le hsq

/-- Four-point product test (`PROOF_v143.md §3`): if `i ≠ k`, `j ≠ l`, `(i, j) ∈ B`, and `(i, l) ∈ B`,
then `‖V (i, j) (k, l)‖ ≤ 2 √u`. -/
private theorem bp_four_point_B_bound {d : ℕ} (hd : 3 ≤ d)
    {V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hV : IsProductPositive V) (hVtr : V.trace.re = 1)
    {i j k l : Fin d} (hik : i ≠ k) (hjl : j ≠ l)
    (hij : i ≠ j) (hBij : j.val ≠ (i.val + 1) % d)
    (hil : i ≠ l) (hBil : l.val ≠ (i.val + 1) % d) :
    ‖V (i, j) (k, l)‖ ≤ 2 * Real.sqrt (V * cyclicR d).trace.re := by
  let u := (V * cyclicR d).trace.re
  obtain ⟨hu0, _, hB_bd⟩ := bp_trace_cyclicR_ge hd hV
  let z : ℂ := V (i, j) (k, l)
  by_cases hz : z = 0
  · dsimp only [z] at hz; rw [hz, norm_zero]; positivity
  let w : ℂ := -(star z) / ((‖z‖ : ℝ) : ℂ)
  have hw_norm : Complex.normSq w = 1 := by
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    dsimp only [w]
    rw [map_div₀, Complex.normSq_neg, Complex.star_def, Complex.normSq_conj,
      Complex.normSq_ofReal, ← Complex.sq_norm, sq, div_self (mul_ne_zero hn hn)]
  have hw_mul : (w * z).re = -‖z‖ := by
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hcalc : w * z = ((-‖z‖ : ℝ) : ℂ) := by
      dsimp only [w]
      rw [div_mul_eq_mul_div, neg_mul, Complex.star_def, conj_mul_eq_normSq,
        ← Complex.sq_norm, sq, Complex.ofReal_mul, Complex.ofReal_neg]
      field_simp [Complex.ofReal_ne_zero.mpr hn]
    rw [hcalc, Complex.ofReal_re]
  -- Evaluate `Q(ρ, z1, z2) = Re ⟨(e_i + ρ z1 e_k) ⊗ (e_j + z2 e_l), V (...)⟩ ≥ 0`.
  have hQ (ρ : ℝ) (z1 z2 : ℂ) (hz1 : Complex.normSq z1 = 1) (hz2 : Complex.normSq z2 = 1) :
      0 ≤ (V (i, j) (i, j)).re + (V (i, l) (i, l)).re +
          ρ ^ 2 * ((V (k, j) (k, j)).re + (V (k, l) (k, l)).re) +
          2 * (z2 * V (i, j) (i, l) + ((ρ : ℂ) * z1) * V (i, j) (k, j) +
               ((ρ : ℂ) * z1 * z2) * V (i, j) (k, l) +
               ((ρ : ℂ) * z1 * star z2) * V (i, l) (k, j) +
               ((ρ : ℂ) * z1) * V (i, l) (k, l) +
               (((ρ ^ 2 : ℝ) : ℂ) * z2) * V (k, j) (k, l)).re := by
    let a : Fin d → ℂ := fun r => (if r = i then (1 : ℂ) else 0) + (if r = k then (ρ : ℂ) * z1 else 0)
    let b : Fin d → ℂ := fun s => (if s = j then (1 : ℂ) else 0) + (if s = l then z2 else 0)
    have hnn := hV.2 a b
    let x : Fin d × Fin d → ℂ := fun p => a p.1 * b p.2
    have hx_supp : ∀ p : Fin d × Fin d,
        p ∉ ({(i, j), (i, l), (k, j), (k, l)} : Finset (Fin d × Fin d)) → x p = 0 := by
      intro ⟨r, s⟩ hp
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and] at hp
      dsimp only [x, a, b]
      by_cases hri : r = i
      · subst hri
        have hs1 : s ≠ j := hp.1 rfl
        have hs2 : s ≠ l := hp.2.1 rfl
        simp [hs1, hs2]
      · by_cases hrk : r = k
        · subst hrk
          have hs1 : s ≠ j := hp.2.2.1 rfl
          have hs2 : s ≠ l := hp.2.2.2 rfl
          simp [hri, hs1, hs2]
        · simp [hri, hrk]
    have hxij : x (i, j) = 1 := by simp [x, a, b, hik, hjl]
    have hxil : x (i, l) = z2 := by simp [x, a, b, hik, Ne.symm hjl]
    have hxkj : x (k, j) = (ρ : ℂ) * z1 := by simp [x, a, b, Ne.symm hik, hjl]
    have hxkl : x (k, l) = (ρ : ℂ) * z1 * z2 := by simp [x, a, b, Ne.symm hik, Ne.symm hjl]
    have hS_sum (f : Fin d × Fin d → ℂ)
        (hf : ∀ p ∉ ({(i, j), (i, l), (k, j), (k, l)} : Finset (Fin d × Fin d)), f p = 0) :
        ∑ p : Fin d × Fin d, f p = f (i, j) + f (i, l) + f (k, j) + f (k, l) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({(i, j), (i, l), (k, j), (k, l)} : Finset _))
        (fun p _ hp => hf p hp)]
      have h1 : (i, j) ∉ ({(i, l), (k, j), (k, l)} : Finset (Fin d × Fin d)) := by
        simp [hik, hjl]
      have h2 : (i, l) ∉ ({(k, j), (k, l)} : Finset (Fin d × Fin d)) := by
        simp [hik]
      have h3 : (k, j) ∉ ({(k, l)} : Finset (Fin d × Fin d)) := by
        simp [hjl]
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
      ring
    have heval : star x ⬝ᵥ V.mulVec x =
        ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, star (x p) * V p q * x q := by
      simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [show star (fun p : Fin d × Fin d => a p.1 * b p.2) ⬝ᵥ
        V.mulVec (fun p => a p.1 * b p.2) = star x ⬝ᵥ V.mulVec x from rfl, heval] at hnn
    rw [hS_sum _ (fun p hp => by simp [hx_supp p hp])] at hnn
    have hinner (p : Fin d × Fin d) :
        ∑ q : Fin d × Fin d, star (x p) * V p q * x q =
        star (x p) * V p (i, j) * x (i, j) + star (x p) * V p (i, l) * x (i, l) +
        star (x p) * V p (k, j) * x (k, j) + star (x p) * V p (k, l) * x (k, l) :=
      hS_sum _ (fun q hq => by simp [hx_supp q hq])
    simp_rw [hinner, hxij, hxil, hxkj, hxkl] at hnn
    have hsym (p q : Fin d × Fin d) (c : ℂ) :
        (c * V p q + star c * V q p).re = 2 * (c * V p q).re := by
      have hh := congrFun (congrFun hV.1.eq p) q
      simp only [conjTranspose_apply] at hh
      have hconj : star c * V q p = star (c * V p q) := by
        rw [star_mul, ← hh, star_star, mul_comm]
      rw [hconj, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
    have hz1_u : star z1 * z1 = 1 := by rw [Complex.star_def, conj_mul_eq_normSq, hz1]; simp
    have hz2_u : star z2 * z2 = 1 := by rw [Complex.star_def, conj_mul_eq_normSq, hz2]; simp
    have hpair_re :
        (star (1 : ℂ) * V (i, j) (i, j) * 1 + star 1 * V (i, j) (i, l) * z2 +
          star 1 * V (i, j) (k, j) * ((ρ : ℂ) * z1) +
          star 1 * V (i, j) (k, l) * ((ρ : ℂ) * z1 * z2) +
         (star z2 * V (i, l) (i, j) * 1 + star z2 * V (i, l) (i, l) * z2 +
          star z2 * V (i, l) (k, j) * ((ρ : ℂ) * z1) +
          star z2 * V (i, l) (k, l) * ((ρ : ℂ) * z1 * z2)) +
         (star ((ρ : ℂ) * z1) * V (k, j) (i, j) * 1 + star ((ρ : ℂ) * z1) * V (k, j) (i, l) * z2 +
          star ((ρ : ℂ) * z1) * V (k, j) (k, j) * ((ρ : ℂ) * z1) +
          star ((ρ : ℂ) * z1) * V (k, j) (k, l) * ((ρ : ℂ) * z1 * z2)) +
         (star ((ρ : ℂ) * z1 * z2) * V (k, l) (i, j) * 1 +
          star ((ρ : ℂ) * z1 * z2) * V (k, l) (i, l) * z2 +
          star ((ρ : ℂ) * z1 * z2) * V (k, l) (k, j) * ((ρ : ℂ) * z1) +
          star ((ρ : ℂ) * z1 * z2) * V (k, l) (k, l) * ((ρ : ℂ) * z1 * z2))).re =
        (V (i, j) (i, j)).re + (V (i, l) (i, l)).re +
          ρ ^ 2 * ((V (k, j) (k, j)).re + (V (k, l) (k, l)).re) +
          2 * (z2 * V (i, j) (i, l) + ((ρ : ℂ) * z1) * V (i, j) (k, j) +
               ((ρ : ℂ) * z1 * z2) * V (i, j) (k, l) +
               ((ρ : ℂ) * z1 * star z2) * V (i, l) (k, j) +
               ((ρ : ℂ) * z1) * V (i, l) (k, l) +
               (((ρ ^ 2 : ℝ) : ℂ) * z2) * V (k, j) (k, l)).re := by
      have hgroup :
          star (1 : ℂ) * V (i, j) (i, j) * 1 + star 1 * V (i, j) (i, l) * z2 +
            star 1 * V (i, j) (k, j) * ((ρ : ℂ) * z1) +
            star 1 * V (i, j) (k, l) * ((ρ : ℂ) * z1 * z2) +
          (star z2 * V (i, l) (i, j) * 1 + star z2 * V (i, l) (i, l) * z2 +
            star z2 * V (i, l) (k, j) * ((ρ : ℂ) * z1) +
            star z2 * V (i, l) (k, l) * ((ρ : ℂ) * z1 * z2)) +
          (star ((ρ : ℂ) * z1) * V (k, j) (i, j) * 1 + star ((ρ : ℂ) * z1) * V (k, j) (i, l) * z2 +
            star ((ρ : ℂ) * z1) * V (k, j) (k, j) * ((ρ : ℂ) * z1) +
            star ((ρ : ℂ) * z1) * V (k, j) (k, l) * ((ρ : ℂ) * z1 * z2)) +
          (star ((ρ : ℂ) * z1 * z2) * V (k, l) (i, j) * 1 +
            star ((ρ : ℂ) * z1 * z2) * V (k, l) (i, l) * z2 +
            star ((ρ : ℂ) * z1 * z2) * V (k, l) (k, j) * ((ρ : ℂ) * z1) +
            star ((ρ : ℂ) * z1 * z2) * V (k, l) (k, l) * ((ρ : ℂ) * z1 * z2)) =
          V (i, j) (i, j) + V (i, l) (i, l) +
            ((ρ ^ 2 : ℝ) : ℂ) * (V (k, j) (k, j) + V (k, l) (k, l)) +
            (z2 * V (i, j) (i, l) + star z2 * V (i, l) (i, j)) +
            (((ρ : ℂ) * z1) * V (i, j) (k, j) + star ((ρ : ℂ) * z1) * V (k, j) (i, j)) +
            (((ρ : ℂ) * z1 * z2) * V (i, j) (k, l) + star ((ρ : ℂ) * z1 * z2) * V (k, l) (i, j)) +
            (((ρ : ℂ) * z1 * star z2) * V (i, l) (k, j) +
              star ((ρ : ℂ) * z1 * star z2) * V (k, j) (i, l)) +
            (((ρ : ℂ) * z1) * V (i, l) (k, l) + star ((ρ : ℂ) * z1) * V (k, l) (i, l)) +
            ((((ρ ^ 2 : ℝ) : ℂ) * z2) * V (k, j) (k, l) +
              star (((ρ ^ 2 : ℝ) : ℂ) * z2) * V (k, l) (k, j)) := by
        simp only [star_one, star_mul, Complex.ofReal_pow, star_pow, Complex.star_def,
          Complex.conj_ofReal]
        simp only [← Complex.star_def, star_star]
        linear_combination
          V (i, l) (i, l) * hz2_u +
          ((ρ : ℂ) ^ 2 * V (k, j) (k, j)) * hz1_u +
          ((ρ : ℂ) ^ 2 * V (k, l) (k, l)) * (hz1_u * (star z2 * z2) + hz2_u) +
          ((ρ : ℂ) * z1 * V (i, l) (k, l)) * hz2_u +
          ((ρ : ℂ) * star z1 * V (k, l) (i, l)) * hz2_u +
          ((ρ : ℂ) ^ 2 * z2 * V (k, j) (k, l)) * hz1_u +
          ((ρ : ℂ) ^ 2 * star z2 * V (k, l) (k, j)) * hz1_u
      rw [hgroup]
      simp only [Complex.add_re, Complex.re_ofReal_mul, hsym]
      ring
    linarith [hnn, hpair_re]
  -- Average the 4 phase pairs `(w, 1), (-w, -1), (I*w, -I), (-I*w, I)` to isolate `2 ρ Re(w * z)`.
  have havg4 (ρ : ℝ) : 0 ≤ 2 * u + ρ ^ 2 - 2 * ρ * ‖z‖ := by
    have q1 := hQ ρ w 1 hw_norm (by simp)
    have q2 := hQ ρ (-w) (-1) (by simpa [Complex.normSq_neg] using hw_norm) (by simp)
    have q3 := hQ ρ (Complex.I * w) (-Complex.I)
      (by rw [map_mul, Complex.normSq_I, one_mul, hw_norm])
      (by rw [Complex.normSq_neg, Complex.normSq_I])
    have q4 := hQ ρ (-(Complex.I * w)) Complex.I
      (by rw [Complex.normSq_neg, map_mul, Complex.normSq_I, one_mul, hw_norm])
      (by rw [Complex.normSq_I])
    have hsum_cross :
        ((1 : ℂ) * V (i, j) (i, l) + ((ρ : ℂ) * w) * V (i, j) (k, j) +
         ((ρ : ℂ) * w * 1) * V (i, j) (k, l) + ((ρ : ℂ) * w * star 1) * V (i, l) (k, j) +
         ((ρ : ℂ) * w) * V (i, l) (k, l) + (((ρ ^ 2 : ℝ) : ℂ) * 1) * V (k, j) (k, l)) +
        ((-1 : ℂ) * V (i, j) (i, l) + ((ρ : ℂ) * (-w)) * V (i, j) (k, j) +
         ((ρ : ℂ) * (-w) * (-1)) * V (i, j) (k, l) + ((ρ : ℂ) * (-w) * star (-1)) * V (i, l) (k, j) +
         ((ρ : ℂ) * (-w)) * V (i, l) (k, l) + (((ρ ^ 2 : ℝ) : ℂ) * (-1)) * V (k, j) (k, l)) +
        ((-Complex.I) * V (i, j) (i, l) + ((ρ : ℂ) * (Complex.I * w)) * V (i, j) (k, j) +
         ((ρ : ℂ) * (Complex.I * w) * (-Complex.I)) * V (i, j) (k, l) +
         ((ρ : ℂ) * (Complex.I * w) * star (-Complex.I)) * V (i, l) (k, j) +
         ((ρ : ℂ) * (Complex.I * w)) * V (i, l) (k, l) +
         (((ρ ^ 2 : ℝ) : ℂ) * (-Complex.I)) * V (k, j) (k, l)) +
        (Complex.I * V (i, j) (i, l) + ((ρ : ℂ) * (-(Complex.I * w))) * V (i, j) (k, j) +
         ((ρ : ℂ) * (-(Complex.I * w)) * Complex.I) * V (i, j) (k, l) +
         ((ρ : ℂ) * (-(Complex.I * w)) * star Complex.I) * V (i, l) (k, j) +
         ((ρ : ℂ) * (-(Complex.I * w))) * V (i, l) (k, l) +
         (((ρ ^ 2 : ℝ) : ℂ) * Complex.I) * V (k, j) (k, l)) =
        4 * ((ρ : ℂ) * (w * z)) := by
      simp only [star_one, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
      dsimp only [z]
      linear_combination
        (-2 * (ρ : ℂ) * w * V (i, j) (k, l) + 2 * (ρ : ℂ) * w * V (i, l) (k, j)) * Complex.I_sq
    have hre4 : (4 * ((ρ : ℂ) * (w * z))).re = -4 * ρ * ‖z‖ := by
      rw [show (4 : ℂ) * ((ρ : ℂ) * (w * z)) = ((4 * ρ : ℝ) : ℂ) * (w * z) by push_cast; ring,
        Complex.re_ofReal_mul, hw_mul]; ring
    have hadd4 :
        0 ≤ 4 * ((V (i, j) (i, j)).re + (V (i, l) (i, l)).re +
          ρ ^ 2 * ((V (k, j) (k, j)).re + (V (k, l) (k, l)).re)) - 8 * ρ * ‖z‖ := by
      have hre_sum := congrArg Complex.re hsum_cross
      simp only [Complex.add_re] at q1 q2 q3 q4 hre_sum
      linarith only [q1, q2, q3, q4, hre_sum, hre4]
    have hB1 := (hB_bd (i, j) hij hBij).2
    have hB2 := (hB_bd (i, l) hil hBil).2
    have hsum_k : (V (k, j) (k, j)).re + (V (k, l) (k, l)).re ≤ 1 := by
      have hne : (k, j) ≠ (k, l) := fun h => hjl (congrArg Prod.snd h)
      have hle : ∑ p ∈ ({(k, j), (k, l)} : Finset (Fin d × Fin d)), (V p p).re ≤
          ∑ p : Fin d × Fin d, (V p p).re :=
        Finset.sum_le_univ_sum_of_nonneg fun p => (bp_diag_bounds hV hVtr p).1
      rw [Finset.sum_pair hne] at hle
      rw [← hVtr, Matrix.trace, Complex.re_sum]
      exact hle
    nlinarith [sq_nonneg ρ]
  by_cases hu_eq : u = 0
  · have hcontra := havg4 ‖z‖
    rw [hu_eq] at hcontra
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    nlinarith
  · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_eq)
    have hopt := havg4 (Real.sqrt u)
    rw [Real.sq_sqrt hu0] at hopt
    have hrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
    have h3 : 2 * Real.sqrt u * ‖z‖ ≤ 3 * u := by linarith
    have h4 : 3 * u = 3 * (Real.sqrt u * Real.sqrt u) := by rw [Real.mul_self_sqrt hu0]
    nlinarith

/-- Fifth-root twirling `V₀` keeping only diagonal and unordered-pair blocks `{p = q ∨ p = swap q}`. -/
noncomputable def twirlV {d : ℕ}
    (V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  fun p q => if p = q ∨ (p.1 = q.2 ∧ p.2 = q.1) then V p q else 0

/-- `twirlV V` equals the uniform average of `(D_h ⊗ D_h)ᴴ V (D_h ⊗ D_h)` over `h : Fin d → Fin 5`,
hence preserves block-positivity, trace, and pairings against `R_d` and `Y_d`. -/
theorem twirlV_props {d : ℕ} (V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hV : IsProductPositive V) :
    IsProductPositive (twirlV V) ∧
    (twirlV V).trace = V.trace ∧
    (twirlV V * cyclicR d).trace = (V * cyclicR d).trace ∧
    (twirlV V * cyclicY d).trace = (V * cyclicY d).trace := by
  have h5ne : ((5 : ℝ) ^ d : ℂ) ≠ 0 := by positivity
  have havg : twirlV V =
      (((5 : ℝ) ^ d : ℂ)⁻¹) • ∑ h : Fin d → Fin 5,
        (diagonal (phaseProd h))ᴴ * V * diagonal (phaseProd h) := by
    ext p q
    have hterm (h : Fin d → Fin 5) :
        ((diagonal (phaseProd h))ᴴ * V * diagonal (phaseProd h)) p q =
        V p q * (star (phaseProd h p) * phaseProd h q) := by
      simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply]
      rw [Finset.sum_eq_single q]
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single p]
        · simp; ring
        · intro s _ hs; simp [hs]
        · intro hc; exact absurd (Finset.mem_univ p) hc
      · intro r _ hr; simp [hr]
      · intro hc; exact absurd (Finset.mem_univ q) hc
    simp only [twirlV, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hterm]
    rw [← Finset.mul_sum]
    have hexp (h : Fin d → Fin 5) :
        star (phaseProd h p) * phaseProd h q =
        ∏ r : Fin d, zeta5 ^ ((((if r = q.1 then (1 : ℤ) else 0) + (if r = q.2 then 1 else 0) -
          (if r = p.1 then 1 else 0) - (if r = p.2 then 1 else 0))) * ((h r).val : ℤ)) := by
      have hsplit (r : Fin d) :
          zeta5 ^ ((((if r = q.1 then (1 : ℤ) else 0) + (if r = q.2 then 1 else 0) -
            (if r = p.1 then 1 else 0) - (if r = p.2 then 1 else 0))) * ((h r).val : ℤ)) =
          (if r = q.1 then phaseVec h r else 1) * (if r = q.2 then phaseVec h r else 1) *
          (if r = p.1 then star (phaseVec h r) else 1) * (if r = p.2 then star (phaseVec h r) else 1) := by
        have hpos (a : Fin d) : zeta5 ^ ((if r = a then (1 : ℤ) else 0) * ((h r).val : ℤ)) =
            if r = a then phaseVec h r else 1 := by split_ifs <;> simp [phaseVec]
        have hneg (a : Fin d) : zeta5 ^ ((-(if r = a then (1 : ℤ) else 0)) * ((h r).val : ℤ)) =
            if r = a then star (phaseVec h r) else 1 := by split_ifs <;> simp [star_phaseVec]
        have heq :
            ((if r = q.1 then (1 : ℤ) else 0) + (if r = q.2 then 1 else 0) -
             (if r = p.1 then 1 else 0) - (if r = p.2 then 1 else 0)) * ((h r).val : ℤ) =
            (if r = q.1 then (1 : ℤ) else 0) * ((h r).val : ℤ) +
            (if r = q.2 then (1 : ℤ) else 0) * ((h r).val : ℤ) +
            (-(if r = p.1 then (1 : ℤ) else 0)) * ((h r).val : ℤ) +
            (-(if r = p.2 then (1 : ℤ) else 0)) * ((h r).val : ℤ) := by ring
        rw [heq, zpow_add₀ zeta5_ne_zero, zpow_add₀ zeta5_ne_zero, zpow_add₀ zeta5_ne_zero,
          hpos, hpos, hneg, hneg]
      simp only [hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [phaseProd]; rw [star_mul]; ring
    simp_rw [hexp, sum_phase_exp]
    have hiff : (∀ r : Fin d, (5 : ℤ) ∣ ((if r = q.1 then (1 : ℤ) else 0) +
        (if r = q.2 then 1 else 0) - (if r = p.1 then 1 else 0) - (if r = p.2 then 1 else 0))) ↔
        (p = q ∨ (p.1 = q.2 ∧ p.2 = q.1)) := by
      rw [pair_exp_zero_iff q p]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · left; exact h.symm
        · right; exact ⟨h2.symm, h1.symm⟩
      · rintro (h | ⟨h1, h2⟩)
        · left; exact h.symm
        · right; exact ⟨h2.symm, h1.symm⟩
    by_cases hcond : p = q ∨ (p.1 = q.2 ∧ p.2 = q.1)
    · have hall := hiff.mpr hcond
      have hite1 : (if p = q ∨ (p.1 = q.2 ∧ p.2 = q.1) then V p q else 0) = V p q :=
        ite_eq_left_iff.mpr fun hn => absurd hcond hn
      have hite2 : (if ∀ r : Fin d, (5 : ℤ) ∣ ((if r = q.1 then (1 : ℤ) else 0) +
          (if r = q.2 then 1 else 0) - (if r = p.1 then 1 else 0) - (if r = p.2 then 1 else 0))
          then ((5 : ℝ) ^ d : ℂ) else 0) = ((5 : ℝ) ^ d : ℂ) :=
        ite_eq_left_iff.mpr fun hn => absurd hall hn
      rw [hite1, hite2]
      rw [← mul_assoc, mul_comm (((5 : ℝ) ^ d : ℂ)⁻¹), mul_assoc, inv_mul_cancel₀ h5ne, mul_one]
    · have hnot : ¬ ∀ r : Fin d, _ := fun h => hcond (hiff.mp h)
      have hite1 : (if p = q ∨ (p.1 = q.2 ∧ p.2 = q.1) then V p q else 0) = 0 :=
        ite_eq_right_iff.mpr fun hp => absurd hp hcond
      have hite2 : (if ∀ r : Fin d, (5 : ℤ) ∣ ((if r = q.1 then (1 : ℤ) else 0) +
          (if r = q.2 then 1 else 0) - (if r = p.1 then 1 else 0) - (if r = p.2 then 1 else 0))
          then ((5 : ℝ) ^ d : ℂ) else 0) = 0 :=
        ite_eq_right_iff.mpr fun hp => absurd hp hnot
      rw [hite1, hite2, mul_zero, mul_zero]
  have hbp : IsProductPositive (twirlV V) := by
    refine ⟨?_, fun a b => ?_⟩
    · ext p q
      rw [conjTranspose_apply]
      dsimp only [twirlV]
      have hsym : (q = p ∨ (q.1 = p.2 ∧ q.2 = p.1)) ↔ (p = q ∨ (p.1 = q.2 ∧ p.2 = q.1)) := by
        constructor <;> rintro (h | ⟨h1, h2⟩)
        · left; exact h.symm
        · right; exact ⟨h2.symm, h1.symm⟩
        · left; exact h.symm
        · right; exact ⟨h2.symm, h1.symm⟩
      by_cases h : p = q ∨ (p.1 = q.2 ∧ p.2 = q.1)
      · have hq := hsym.mpr h
        simp only [h, hq, ↓reduceIte]
        have hh := congrFun (congrFun hV.1.eq p) q
        simpa [conjTranspose_apply] using hh
      · have hq : ¬(q = p ∨ (q.1 = p.2 ∧ q.2 = p.1)) := fun h' => h (hsym.mp h')
        simp [h, hq]
    · rw [havg, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        show (((5 : ℝ) ^ d : ℂ)⁻¹) = ((((5 : ℝ) ^ d)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
      refine mul_nonneg (by positivity) ?_
      rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_nonneg fun h _ => ?_
      have hconj : star (fun p : Fin d × Fin d => a p.1 * b p.2) ⬝ᵥ
          ((diagonal (phaseProd h))ᴴ * V * diagonal (phaseProd h)).mulVec
            (fun p => a p.1 * b p.2) =
          star (fun p : Fin d × Fin d => (phaseVec h p.1 * a p.1) * (phaseVec h p.2 * b p.2)) ⬝ᵥ
            V.mulVec (fun p => (phaseVec h p.1 * a p.1) * (phaseVec h p.2 * b p.2)) := by
        simp only [dotProduct, mulVec, Pi.star_apply, Matrix.mul_apply, conjTranspose_apply,
          diagonal_apply, phaseProd, star_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_mul]
        rw [Finset.sum_eq_single q]
        · rw [Finset.sum_mul]
          rw [Finset.sum_eq_single p]
          · simp; ring
          · intro s _ hs; simp [hs]
          · intro hc; exact absurd (Finset.mem_univ p) hc
        · intro r _ hr; simp [hr]
        · intro hc; exact absurd (Finset.mem_univ q) hc
      rw [hconj]
      exact hV.2 (fun i => phaseVec h i * a i) (fun j => phaseVec h j * b j)
  have htr : (twirlV V).trace = V.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, twirlV, true_or, ↓reduceIte]
  have htr_supp (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
      (hA : ∀ p q, ¬(p = q ∨ (p.1 = q.2 ∧ p.2 = q.1)) → A q p = 0) :
      (twirlV V * A).trace = (V * A).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, twirlV]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases h : p = q ∨ (p.1 = q.2 ∧ p.2 = q.1)
    · simp [h]
    · simp [h, hA p q h]
  refine ⟨hbp, htr, htr_supp (cyclicR d) ?_, htr_supp (cyclicY d) ?_⟩
  · intro p q h
    have hne : q ≠ p := fun h' => h (Or.inl h'.symm)
    have hfl : ¬(q.1 = p.2 ∧ q.2 = p.1) := fun ⟨h1, h2⟩ => h (Or.inr ⟨h2.symm, h1.symm⟩)
    simp [cyclicR, cyclicRPhase, cyclicOtherProj, hne, hfl]
  · intro p q h
    have hne : q ≠ p := fun h' => h (Or.inl h'.symm)
    have hfl : ¬(q.1 = p.2 ∧ q.2 = p.1) := fun ⟨h1, h2⟩ => h (Or.inr ⟨h2.symm, h1.symm⟩)
    simp [cyclicY, flipOp, cyclicShiftProj, cyclicOtherProj, hne, hfl]

/-- Off-block entrywise & Frobenius bound `‖V - V₀‖_F ≤ 10 d^2 ε` (`PROOF_v143.md §3`). -/
theorem twirl_diff_frob_le {d : ℕ} (hd : 3 ≤ d)
    {V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hV : IsProductPositive V) (hVtr : V.trace.re = 1) :
    let u := (V * cyclicR d).trace.re
    let eps := Real.sqrt ((d : ℝ) * u)
    ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, Complex.normSq ((V - twirlV V) p q) ≤
      (10 * (d : ℝ) ^ 2 * eps) ^ 2 := by
  intro u eps
  obtain ⟨hu0, _, _⟩ := bp_trace_cyclicR_ge hd hV
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have heps_nn : 0 ≤ eps := Real.sqrt_nonneg _
  have hrt_le_eps : Real.sqrt u ≤ eps :=
    Real.sqrt_le_sqrt (by nlinarith)
  -- Fourier swap bounds from `bp_phase_tangential_bounds` + `fourier_extract_three`.
  have hF_right (i j k l : Fin d) (hjk : j ≠ k) (hjl : j ≠ l) :
      ‖if k = l then V (i, j) (k, k) else V (i, j) (k, l) + V (i, j) (l, k)‖ ≤ eps :=
    fourier_extract_three (fun j' k' l' => V (i, j') (k', l')) eps heps_nn
      (fun h => (bp_phase_tangential_bounds hd hV hVtr h).1 i) j k l hjk hjl
  have hF_left (i j k l : Fin d) (hik : i ≠ k) (hil : i ≠ l) :
      ‖if k = l then V (i, j) (k, k) else V (i, j) (k, l) + V (i, j) (l, k)‖ ≤ eps :=
    fourier_extract_three (fun i' k' l' => V (i', j) (k', l')) eps heps_nn
      (fun h => (bp_phase_tangential_bounds hd hV hVtr h).2 j) i k l hik hil
  have hsym_norm (p q : Fin d × Fin d) : ‖V p q‖ = ‖V q p‖ := by
    have hh := congrFun (congrFun hV.1.eq p) q
    simp only [conjTranspose_apply] at hh
    rw [← hh, norm_star]
  have hF_herm (i j k l : Fin d) (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j) :
      ‖V (i, j) (k, l) + V (j, i) (k, l)‖ ≤ eps := by
    have h1 := hF_left k l i j hki hkj
    simp only [hij, ↓reduceIte] at h1
    have heq : V (i, j) (k, l) + V (j, i) (k, l) = star (V (k, l) (i, j) + V (k, l) (j, i)) := by
      rw [star_add]
      have hA := congrFun (congrFun hV.1.eq (i, j)) (k, l)
      have hB := congrFun (congrFun hV.1.eq (j, i)) (k, l)
      simp only [conjTranspose_apply] at hA hB
      rw [hA, hB]
    rw [heq, norm_star]; exact h1
  obtain ⟨hsh_fst, hsh_snd⟩ := bp_shared_coord_B_bound hd hV hVtr
  -- Entrywise bound: every off-block entry has modulus `≤ 4 ε ≤ 10 ε`.
  have hentry (p q : Fin d × Fin d) (hoff : ¬(p = q ∨ (p.1 = q.2 ∧ p.2 = q.1))) :
      ‖V p q‖ ≤ 4 * eps := by
    rcases p with ⟨i, j⟩; rcases q with ⟨k, l⟩
    push Not at hoff
    obtain ⟨hne, hnswap⟩ := hoff
    -- Case A: `k = l`.
    by_cases hkl : k = l
    · subst hkl
      by_cases hjk : j = k
      · subst hjk
        have hik : i ≠ j := fun h => hne (Prod.ext h rfl)
        have h := hF_left i j j j hik hik
        simp only [↓reduceIte] at h; linarith
      · have h := hF_right i j k k hjk hjk
        simp only [↓reduceIte] at h; linarith
    -- Case B: `i = j`.
    by_cases hij : i = j
    · subst hij
      rw [hsym_norm]
      by_cases hli : l = i
      · subst hli
        have hki : k ≠ l := fun h => hne (Prod.ext h.symm rfl)
        have h := hF_left k l l l hki hki
        simp only [↓reduceIte] at h; linarith
      · have h := hF_right k l i i hli hli
        simp only [↓reduceIte] at h; linarith
    -- Now `i ≠ j` and `k ≠ l`.
    -- Subcase C1: `i = k` (then `j ≠ l`).
    by_cases hik : i = k
    · subst hik
      have hjl : j ≠ l := fun h => hne (Prod.ext rfl h)
      by_cases hBj : j.val = (i.val + 1) % d
      · have hBl : l.val ≠ (i.val + 1) % d := fun h => hjl (Fin.ext (hBj.trans h.symm))
        rw [hsym_norm]
        have := hsh_fst i l j (Ne.symm (fun h => hkl h.symm)) hBl
        linarith
      · have := hsh_fst i j l hij hBj
        linarith
    -- Subcase C2: `j = l` (then `i ≠ k`).
    by_cases hjl : j = l
    · subst hjl
      by_cases hBi : j.val = (i.val + 1) % d
      · have hBk : j.val ≠ (k.val + 1) % d := fun h => by
          have hi := i.isLt; have hk := k.isLt
          have h1 : (i.val + 1) % d = (k.val + 1) % d := hBi.symm.trans h
          have heq : i.val = k.val := by
            by_cases hi1 : i.val + 1 < d <;> by_cases hk1 : k.val + 1 < d
            · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hk1] at h1; omega
            · have hk2 : k.val + 1 = d := by omega
              rw [Nat.mod_eq_of_lt hi1, hk2, Nat.mod_self] at h1; omega
            · have hi2 : i.val + 1 = d := by omega
              rw [hi2, Nat.mod_self, Nat.mod_eq_of_lt hk1] at h1; omega
            · omega
          exact hik (Fin.ext heq)
        rw [hsym_norm]
        have := hsh_snd k j i hkl hBk
        linarith
      · have := hsh_snd i j k hij hBi
        linarith
    -- Subcase C3: `i = l` (then `j ≠ k` since `¬(i = l ∧ j = k)`).
    by_cases hil : i = l
    · subst hil
      have hjk : j ≠ k := fun h => hnswap rfl h
      have hswap_bd : ‖V (i, j) (k, i) + V (i, j) (i, k)‖ ≤ eps := by
        have := hF_right i j k i hjk (Ne.symm hij)
        simpa [hkl] using this
      have hpair_bd : ‖V (i, j) (i, k)‖ ≤ eps := by
        by_cases hBj : j.val = (i.val + 1) % d
        · have hBk : k.val ≠ (i.val + 1) % d := fun h => hjk (Fin.ext (hBj.trans h.symm))
          rw [hsym_norm]
          exact (hsh_fst i k j (Ne.symm hkl) hBk).trans hrt_le_eps
        · exact (hsh_fst i j k hij hBj).trans hrt_le_eps
      have htri : ‖V (i, j) (k, i)‖ ≤ ‖V (i, j) (k, i) + V (i, j) (i, k)‖ + ‖V (i, j) (i, k)‖ := by
        simpa using norm_sub_le (V (i, j) (k, i) + V (i, j) (i, k)) (V (i, j) (i, k))
      linarith
    -- Subcase C4: `j = k` (then `i ≠ l`, symmetric to C3 by Hermiticity).
    by_cases hjk : j = k
    · subst hjk
      rw [hsym_norm]
      have hswap_bd : ‖V (j, l) (i, j) + V (j, l) (j, i)‖ ≤ eps := by
        have := hF_right j l i j (Ne.symm hil) (Ne.symm hkl)
        simpa [hij] using this
      have hpair_bd : ‖V (j, l) (j, i)‖ ≤ eps := by
        by_cases hBl : l.val = (j.val + 1) % d
        · have hBi : i.val ≠ (j.val + 1) % d := fun h => hil (Fin.ext (h.trans hBl.symm))
          rw [hsym_norm]
          exact (hsh_fst j i l (Ne.symm hij) hBi).trans hrt_le_eps
        · exact (hsh_fst j l i hkl hBl).trans hrt_le_eps
      have htri : ‖V (j, l) (i, j)‖ ≤ ‖V (j, l) (i, j) + V (j, l) (j, i)‖ + ‖V (j, l) (j, i)‖ := by
        simpa using norm_sub_le (V (j, l) (i, j) + V (j, l) (j, i)) (V (j, l) (j, i))
      linarith
    -- Case D: `i, j, k, l` are 4 pairwise distinct indices!
    have hcaseB (a b c e : Fin d)
        (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)
        (hBab : b.val ≠ (a.val + 1) % d) : ‖V (a, b) (c, e)‖ ≤ 3 * eps := by
      by_cases hBae : e.val ≠ (a.val + 1) % d
      · have h1 := bp_four_point_B_bound hd hV hVtr hac hbe hab hBab hae hBae
        linarith
      · push Not at hBae
        have hBac : c.val ≠ (a.val + 1) % d := fun h => hce (Fin.ext (h.trans hBae.symm))
        have h1 := bp_four_point_B_bound hd hV hVtr hae hbc hab hBab hac hBac
        have h2 : ‖V (a, b) (c, e) + V (a, b) (e, c)‖ ≤ eps := by
          have := hF_right a b c e hbc hbe
          simpa [hce] using this
        have htri : ‖V (a, b) (c, e)‖ ≤ ‖V (a, b) (c, e) + V (a, b) (e, c)‖ + ‖V (a, b) (e, c)‖ := by
          simpa using norm_sub_le (V (a, b) (c, e) + V (a, b) (e, c)) (V (a, b) (e, c))
        linarith
    by_cases hBij : j.val ≠ (i.val + 1) % d
    · have := hcaseB i j k l hij hik hil hjk hjl hkl hBij
      linarith
    · push Not at hBij
      have hBji : i.val ≠ (j.val + 1) % d := fun h => not_both_cyclic_shift hd i j hBij h
      have h1 := hcaseB j i k l (Ne.symm hij) hjk hjl hik hil hkl hBji
      have h2 := hF_herm i j k l (Ne.symm hik) (Ne.symm hjk) hij
      have htri : ‖V (i, j) (k, l)‖ ≤ ‖V (i, j) (k, l) + V (j, i) (k, l)‖ + ‖V (j, i) (k, l)‖ := by
        simpa using norm_sub_le (V (i, j) (k, l) + V (j, i) (k, l)) (V (j, i) (k, l))
      linarith
  have hterm_le (p q : Fin d × Fin d) :
      Complex.normSq ((V - twirlV V) p q) ≤ (10 * eps) ^ 2 := by
    simp only [Matrix.sub_apply, twirlV]
    by_cases h : p = q ∨ (p.1 = q.2 ∧ p.2 = q.1)
    · simp only [h, ↓reduceIte, sub_self, Complex.normSq_zero]; positivity
    · simp only [h, ↓reduceIte, sub_zero]
      rw [← Complex.sq_norm]
      have h4 := hentry p q h
      have h10 : ‖V p q‖ ≤ 10 * eps := by linarith
      exact pow_le_pow_left₀ (norm_nonneg _) h10 2
  calc ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, Complex.normSq ((V - twirlV V) p q)
      ≤ ∑ _p : Fin d × Fin d, ∑ _q : Fin d × Fin d, (10 * eps) ^ 2 :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hterm_le p q
    _ = (10 * (d : ℝ) ^ 2 * eps) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]; ring

private theorem hermitian_sq_trace_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (A * A).trace.re = ∑ p : ι, ∑ q : ι, Complex.normSq (A p q) := by
  conv_lhs => rw [← hA.eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum, Complex.star_def]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  have hh := congrFun (congrFun hA.eq p) q
  simp only [conjTranspose_apply, Complex.star_def] at hh
  rw [← hh, RingHomCompTriple.comp_apply, RingHom.id_apply, conj_mul_eq_normSq,
    Complex.ofReal_re, Complex.normSq_conj]

private theorem mod_succ_ne_self_obs {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    i.val ≠ (i.val + 1) % d := by
  have hi := i.isLt
  by_cases h : i.val + 1 < d
  · rw [Nat.mod_eq_of_lt h]; omega
  · have htop : i.val + 1 = d := by omega
    rw [htop, Nat.mod_self]; omega

/-! ## Section 2: Quantitative Estimates on `V₀` and Forced Inertia (`PROOF_v143.md §4`) -/

/-- Upper bounds on `u = Tr(V R_d)` and `ε = √(d u)` for any trace-1 BP detector `V` of `S_d`. -/
private theorem detect_u_eps_bounds {d : ℕ} (hd : 3 ≤ d)
    {V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hV : IsProductPositive V) (hVtr : V.trace.re = 1)
    (hneg : (V * cyclicObstructionUnnorm d).trace.re < 0) :
    let u := (V * cyclicR d).trace.re
    let eps := Real.sqrt ((d : ℝ) * u)
    0 ≤ u ∧
    u ≤ ((d : ℝ) ^ (40 * (d - 1)))⁻¹ ∧
    u ≤ ((d : ℝ) ^ 80)⁻¹ ∧
    eps ≤ ((d : ℝ) ^ 39)⁻¹ ∧
    (V * cyclicY d).trace.re < 0 := by
  intro u eps
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  obtain ⟨hu0, _, _⟩ := bp_trace_cyclicR_ge hd hV
  have hS_split : (V * cyclicObstructionUnnorm d).trace.re =
      u + ((d : ℝ) ^ (40 * d))⁻¹ * (V * cyclicY d).trace.re := by
    rw [cyclicObstructionUnnorm_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
  have hVY_neg : (V * cyclicY d).trace.re < 0 := by
    have hwt_pos : (0 : ℝ) < ((d : ℝ) ^ (40 * d))⁻¹ := by positivity
    nlinarith
  -- Cauchy–Schwarz: `-(V * Y).trace.re ≤ ‖V‖_F * ‖Y‖_F ≤ 1 * 4 d = 4 d`.
  have hVY_abs : -(V * cyclicY d).trace.re ≤ 4 * (d : ℝ) := by
    have hVf : (V * V).trace.re ≤ 1 := by
      have := bp_frobenius_sq_le_trace_sq V hV
      rw [hVtr, one_pow] at this; exact this
    have hYf : (cyclicY d * cyclicY d).trace.re ≤ 16 * (d : ℝ) ^ 2 :=
      cyclicY_frobenius_sq_le hd
    have hYh : (cyclicY d).IsHermitian := (cyclicY_posDef_and_pt hd).1.isHermitian
    have hcs_sq : ((V * cyclicY d).trace.re) ^ 2 ≤
        (V * V).trace.re * (cyclicY d * cyclicY d).trace.re := by
      have hV_sq := hermitian_sq_trace_re hV.1
      have hY_sq := hermitian_sq_trace_re hYh
      have hle_sum : |(V * cyclicY d).trace.re| ≤
          ∑ pq : (Fin d × Fin d) × (Fin d × Fin d), ‖V pq.1 pq.2‖ * ‖cyclicY d pq.2 pq.1‖ := by
        have hre : (V * cyclicY d).trace.re =
            ∑ pq : (Fin d × Fin d) × (Fin d × Fin d), (V pq.1 pq.2 * cyclicY d pq.2 pq.1).re := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
            Fintype.sum_prod_type]
        rw [hre]
        calc |∑ pq : (Fin d × Fin d) × (Fin d × Fin d), (V pq.1 pq.2 * cyclicY d pq.2 pq.1).re|
            ≤ ∑ pq : (Fin d × Fin d) × (Fin d × Fin d), |(V pq.1 pq.2 * cyclicY d pq.2 pq.1).re| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ pq : (Fin d × Fin d) × (Fin d × Fin d), ‖V pq.1 pq.2 * cyclicY d pq.2 pq.1‖ :=
                Finset.sum_le_sum fun pq _ => Complex.abs_re_le_norm _
          _ = _ := Finset.sum_congr rfl fun pq _ => norm_mul _ _
      have hsq1 : ((V * cyclicY d).trace.re) ^ 2 ≤
          (∑ pq : (Fin d × Fin d) × (Fin d × Fin d), ‖V pq.1 pq.2‖ * ‖cyclicY d pq.2 pq.1‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hle_sum 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((Fin d × Fin d) × (Fin d × Fin d)))
        (fun pq => ‖V pq.1 pq.2‖) (fun pq => ‖cyclicY d pq.2 pq.1‖)
      have h1 : ∑ pq : (Fin d × Fin d) × (Fin d × Fin d), ‖V pq.1 pq.2‖ ^ 2 = (V * V).trace.re := by
        rw [hV_sq, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Complex.sq_norm _
      have h2 : ∑ pq : (Fin d × Fin d) × (Fin d × Fin d), ‖cyclicY d pq.2 pq.1‖ ^ 2 =
          (cyclicY d * cyclicY d).trace.re := by
        rw [hY_sq, Fintype.sum_prod_type, Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Complex.sq_norm _
      rw [h1, h2] at hcs
      linarith
    have hV_nn : 0 ≤ (V * V).trace.re := by
      rw [hermitian_sq_trace_re hV.1]
      exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _
    have hY_nn : 0 ≤ (cyclicY d * cyclicY d).trace.re := by
      rw [hermitian_sq_trace_re hYh]
      exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _
    have hsq_le : (-(V * cyclicY d).trace.re) ^ 2 ≤ (4 * (d : ℝ)) ^ 2 := by
      have : (V * V).trace.re * (cyclicY d * cyclicY d).trace.re ≤ 1 * (16 * (d : ℝ) ^ 2) :=
        mul_le_mul hVf hYf hY_nn (by norm_num)
      nlinarith
    nlinarith
  have hu_le_raw : u ≤ 4 * (d : ℝ) * ((d : ℝ) ^ (40 * d))⁻¹ := by
    have hwt_pos : (0 : ℝ) < ((d : ℝ) ^ (40 * d))⁻¹ := by positivity
    nlinarith
  have h4d_le : 4 * (d : ℝ) ≤ (d : ℝ) ^ 40 := by
    have h1 : (d : ℝ) ^ 40 = (d : ℝ) * (d : ℝ) ^ 39 := by ring
    have h2 : (4 : ℝ) ≤ (d : ℝ) ^ 39 := by
      calc (4 : ℝ) ≤ 3 ^ 2 := by norm_num
        _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hd3 2
        _ ≤ (d : ℝ) ^ 39 := pow_le_pow_right₀ (by linarith) (by omega)
    rw [h1]; nlinarith
  have hu_le_main : u ≤ ((d : ℝ) ^ (40 * (d - 1)))⁻¹ := by
    have hpow : (d : ℝ) ^ (40 * d) = (d : ℝ) ^ 40 * (d : ℝ) ^ (40 * (d - 1)) := by
      rw [← pow_add]; congr 1; omega
    calc u ≤ 4 * (d : ℝ) * ((d : ℝ) ^ (40 * d))⁻¹ := hu_le_raw
      _ ≤ (d : ℝ) ^ 40 * ((d : ℝ) ^ (40 * d))⁻¹ :=
          mul_le_mul_of_nonneg_right h4d_le (by positivity)
      _ = ((d : ℝ) ^ (40 * (d - 1)))⁻¹ := by
          rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hu_le_80 : u ≤ ((d : ℝ) ^ 80)⁻¹ := by
    have hpow : (d : ℝ) ^ 80 ≤ (d : ℝ) ^ (40 * (d - 1)) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    exact hu_le_main.trans (inv_anti₀ (by positivity) hpow)
  have heps_le : eps ≤ ((d : ℝ) ^ 39)⁻¹ := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : (d : ℝ) * u ≤ (d : ℝ) * ((d : ℝ) ^ 80)⁻¹ :=
      mul_le_mul_of_nonneg_left hu_le_80 hd_pos.le
    have h2 : (d : ℝ) * ((d : ℝ) ^ 80)⁻¹ ≤ (((d : ℝ) ^ 39)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul, show 39 * 2 = 78 by norm_num]
      rw [show (d : ℝ) ^ 80 = (d : ℝ) * (d : ℝ) ^ 79 by ring, mul_inv,
        ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
    linarith
  exact ⟨hu0, hu_le_main, hu_le_80, heps_le, hVY_neg⟩

/-- Deleted-index quadratic lower bound `Re(z^* H z) ≥ -8 d^{-40}` for `z i₀ = 0`, `‖z‖_∞ ≤ 2`. -/
private theorem deleted_index_H_quad_lb {d : ℕ} (hd : 3 ≤ d)
    (V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hV0_bp : IsProductPositive (twirlV V))
    (hV0_tr_re : (twirlV V).trace.re = 1)
    (hb_le : (∑ p : Fin d × Fin d,
      if p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d then (twirlV V p p).re else 0) ≤
      (twirlV V * cyclicR d).trace.re)
    (hu_main : (twirlV V * cyclicR d).trace.re ≤ ((d : ℝ) ^ (40 * (d - 1)))⁻¹)
    (i0 : Fin d) (z : Fin d → ℂ) (hz0 : z i0 = 0) (hz2 : ∀ j : Fin d, ‖z j‖ ≤ 2) :
    let V0 := twirlV V
    let H : Matrix (Fin d) (Fin d) ℂ :=
      fun i j => if i = j then V0 (i, i) (i, i) else V0 (i, j) (j, i)
    (-(8 * ((d : ℝ) ^ 40)⁻¹) : ℝ) ≤ (star z ⬝ᵥ H.mulVec z).re := by
  intro V0 H
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  let next (i : Fin d) : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
  let b : ℝ := ∑ p : Fin d × Fin d,
    if p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d then (V0 p p).re else 0
  let lam : ℝ := ((d : ℝ) ^ 20)⁻¹
  have hlam_pos : 0 < lam := by positivity
  let rk (j : Fin d) : ℕ := (j.val + d - i0.val) % d
  let a : Fin d → ℂ := fun j => if j = i0 then 0 else ((lam ^ (-(rk j : ℤ)) : ℝ) : ℂ)
  let bvec : Fin d → ℂ := fun j => if j = i0 then 0 else z j * ((lam ^ (rk j : ℤ) : ℝ) : ℂ)
  have hpt_nn := (ConeDuality.partialTranspose_bp hV0_bp).2 a bvec
  have hexp :
      (star (fun p : Fin d × Fin d => a p.1 * bvec p.2) ⬝ᵥ
        (partialTranspose V0).mulVec (fun p => a p.1 * bvec p.2)).re =
      (star z ⬝ᵥ H.mulVec z).re +
      ∑ p : Fin d, ∑ q : Fin d,
        if p = q then (0 : ℝ) else
          (V0 (p, q) (p, q)).re * Complex.normSq (a p) * Complex.normSq (bvec q) := by
    have hab_diag (p : Fin d) : a p * bvec p = z p := by
      by_cases hp : p = i0
      · subst hp; simp [a, bvec, hz0]
      · simp only [a, bvec, hp, ↓reduceIte]
        have hcan : ((lam ^ (-(rk p : ℤ)) : ℝ) : ℂ) * ((lam ^ (rk p : ℤ) : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← zpow_add₀ hlam_pos.ne', neg_add_cancel, zpow_zero,
            Complex.ofReal_one]
        calc ((lam ^ (-(rk p : ℤ)) : ℝ) : ℂ) * (z p * ((lam ^ (rk p : ℤ) : ℝ) : ℂ))
            = z p * (((lam ^ (-(rk p : ℤ)) : ℝ) : ℂ) * ((lam ^ (rk p : ℤ) : ℝ) : ℂ)) := by ring
          _ = z p := by rw [hcan, mul_one]
    have hV0_im (p : Fin d × Fin d) : (V0 p p).im = 0 := by
      have h := congrFun (congrFun hV0_bp.1.eq p) p
      simp only [conjTranspose_apply, Complex.star_def] at h
      have him := congrArg Complex.im h
      simp only [Complex.conj_im] at him; linarith
    have hV0_real (p : Fin d × Fin d) : V0 p p = ((V0 p p).re : ℂ) :=
      Complex.ext rfl (hV0_im p)
    have htot :
        star (fun p : Fin d × Fin d => a p.1 * bvec p.2) ⬝ᵥ
          (partialTranspose V0).mulVec (fun p => a p.1 * bvec p.2) =
        (star z ⬝ᵥ H.mulVec z) +
        ∑ p : Fin d, ∑ q : Fin d,
          if p = q then (0 : ℂ) else
            V0 (p, q) (p, q) * ((Complex.normSq (a p) * Complex.normSq (bvec q) : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec, Pi.star_apply, partialTranspose, Fintype.sum_prod_type]
      have hinner (p q : Fin d) :
          star (a p * bvec q) * (∑ r : Fin d, ∑ s : Fin d, V0 (p, s) (r, q) * (a r * bvec s)) =
          if p = q then star (z p) * ∑ r : Fin d, H p r * z r
          else V0 (p, q) (p, q) * ((Complex.normSq (a p) * Complex.normSq (bvec q) : ℝ) : ℂ) := by
        by_cases hpq : p = q
        · subst hpq
          simp only [↓reduceIte, hab_diag]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single r]
          · rw [hab_diag]
            by_cases hpr : p = r
            · subst hpr; simp [H]
            · simp [H, hpr]
          · intro s _ hs
            have hne1 : (p, s) ≠ (r, p) := fun h => by
              have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
              exact hs (h2.trans h1)
            simp [V0, twirlV, hne1, hs]
          · intro hc; exact absurd (Finset.mem_univ r) hc
        · simp only [hpq, ↓reduceIte]
          rw [Finset.sum_eq_single p]
          · rw [Finset.sum_eq_single q]
            · rw [star_mul, Complex.ofReal_mul, ← conj_mul_eq_normSq, ← conj_mul_eq_normSq]
              simp only [Complex.star_def]; ring
            · intro s _ hs
              have hne1 : (p, s) ≠ (p, q) := fun h => hs (congrArg Prod.snd h)
              have hne2 : ¬(p = q ∧ s = p) := fun ⟨h1, _⟩ => hpq h1
              simp [V0, twirlV, hne1, hne2]
            · intro hc; exact absurd (Finset.mem_univ q) hc
          · intro r _ hr
            refine Finset.sum_eq_zero fun s _ => ?_
            have hne1 : (p, s) ≠ (r, q) := fun h => hr (congrArg Prod.fst h).symm
            have hne2 : ¬(p = q ∧ s = r) := fun ⟨h1, _⟩ => hpq h1
            simp [V0, twirlV, hne1, hne2]
          · intro hc; exact absurd (Finset.mem_univ p) hc
      simp_rw [hinner]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      simp only [↓reduceIte]
      have hrest : ∑ q ∈ (Finset.univ : Finset (Fin d)).erase p,
          (if p = q then star (z p) * ∑ r : Fin d, H p r * z r
           else V0 (p, q) (p, q) * ((Complex.normSq (a p) * Complex.normSq (bvec q) : ℝ) : ℂ)) =
          ∑ q : Fin d,
            if p = q then (0 : ℂ) else
              V0 (p, q) (p, q) * ((Complex.normSq (a p) * Complex.normSq (bvec q) : ℝ) : ℂ) := by
        conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
        rw [ite_eq_left_iff.mpr (fun hn => absurd rfl hn), zero_add]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hne : p ≠ q := Ne.symm (Finset.mem_erase.mp hq).1
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), ite_eq_right_iff.mpr (fun h => absurd h hne)]
      rw [hrest]
    rw [htot, Complex.add_re, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p = q
    · simp only [hpq, ↓reduceIte, Complex.zero_re]
    · simp only [hpq, ↓reduceIte]
      conv_lhs => rw [hV0_real (p, q)]
      rw [← Complex.ofReal_mul, Complex.ofReal_re]; ring
  have hnorm_a (p : Fin d) :
      Complex.normSq (a p) = if p = i0 then 0 else lam ^ (-(2 * (rk p : ℤ))) := by
    by_cases hp : p = i0
    · simp [a, hp]
    · simp only [a, hp, ↓reduceIte, Complex.normSq_ofReal]
      rw [← zpow_add₀ hlam_pos.ne']; congr 1; omega
  have hnorm_b (q : Fin d) :
      Complex.normSq (bvec q) ≤ if q = i0 then 0 else 4 * lam ^ (2 * (rk q : ℤ)) := by
    by_cases hq : q = i0
    · simp [bvec, hq]
    · simp only [bvec, hq, ↓reduceIte, map_mul, Complex.normSq_ofReal]
      have hz4 : Complex.normSq (z q) ≤ 4 := by
        rw [← Complex.sq_norm]
        have := pow_le_pow_left₀ (norm_nonneg _) (hz2 q) 2; norm_num at this; exact this
      have hlam2 : lam ^ (rk q : ℤ) * lam ^ (rk q : ℤ) = lam ^ (2 * (rk q : ℤ)) := by
        rw [← zpow_add₀ hlam_pos.ne']; congr 1; omega
      rw [hlam2]
      exact mul_le_mul_of_nonneg_right hz4 (by positivity)
  have hoff_le :
      (∑ p : Fin d, ∑ q : Fin d,
        if p = q then (0 : ℝ) else
          (V0 (p, q) (p, q)).re * Complex.normSq (a p) * Complex.normSq (bvec q)) ≤
      8 * ((d : ℝ) ^ 40)⁻¹ := by
    have hterm (p q : Fin d) :
        (if p = q then (0 : ℝ) else
          (V0 (p, q) (p, q)).re * Complex.normSq (a p) * Complex.normSq (bvec q)) ≤
        (if q = next p then 4 * ((d : ℝ) ^ 40)⁻¹ * (V0 (p, q) (p, q)).re else 0) +
        (if p ≠ q ∧ q.val ≠ (p.val + 1) % d then
          4 * (d : ℝ) ^ (40 * (d - 2)) * (V0 (p, q) (p, q)).re else 0) := by
      have hVnn : 0 ≤ (V0 (p, q) (p, q)).re := (bp_diag_bounds hV0_bp hV0_tr_re (p, q)).1
      by_cases hpq : p = q
      · subst hpq
        have hnc : p ≠ next p := fun h => mod_succ_ne_self_obs (by omega) p (congrArg Fin.val h)
        simp [hnc]
      · simp only [hpq, ↓reduceIte]
        by_cases h0 : p = i0 ∨ q = i0
        · rcases h0 with rfl | rfl
          · simp only [hnorm_a, ↓reduceIte, mul_zero, zero_mul]
            split_ifs <;> positivity
          · have hb0 : Complex.normSq (bvec q) = 0 := by simp [bvec]
            rw [hb0, mul_zero]
            split_ifs <;> positivity
        · push Not at h0
          obtain ⟨hp0, hq0⟩ := h0
          have hna : Complex.normSq (a p) = lam ^ (-(2 * (rk p : ℤ))) := by simp [hnorm_a, hp0]
          have hnb : Complex.normSq (bvec q) ≤ 4 * lam ^ (2 * (rk q : ℤ)) := by
            simpa [hq0] using hnorm_b q
          have hprod_le : Complex.normSq (a p) * Complex.normSq (bvec q) ≤
              4 * lam ^ (2 * ((rk q : ℤ) - (rk p : ℤ))) := by
            rw [hna]
            calc lam ^ (-(2 * (rk p : ℤ))) * Complex.normSq (bvec q)
                ≤ lam ^ (-(2 * (rk p : ℤ))) * (4 * lam ^ (2 * (rk q : ℤ))) :=
                  mul_le_mul_of_nonneg_left hnb (by positivity)
              _ = 4 * (lam ^ (-(2 * (rk p : ℤ))) * lam ^ (2 * (rk q : ℤ))) := by ring
              _ = 4 * lam ^ (2 * ((rk q : ℤ) - (rk p : ℤ))) := by
                  rw [← zpow_add₀ hlam_pos.ne']; congr 2; omega
          by_cases hc : q = next p
          · subst hc
            simp only [↓reduceIte, next, ne_eq, not_true_eq_false, and_false, add_zero]
            have hrk_step : (rk (next p) : ℤ) - (rk p : ℤ) = 1 := by
              have hp_lt := p.isLt; have hi0_lt := i0.isLt
              have hp_ne : p.val ≠ i0.val := fun h => hp0 (Fin.ext h)
              have hq_ne : (p.val + 1) % d ≠ i0.val := fun h => hq0 (Fin.ext h)
              dsimp only [rk, next]
              have hnp_lt : (p.val + 1) % d < d := Nat.mod_lt _ (by omega)
              have hrk_val (x : ℕ) (hx : x < d) :
                  (x + d - i0.val) % d = if i0.val ≤ x then x - i0.val else x + d - i0.val := by
                split_ifs with hle
                · rw [show x + d - i0.val = (x - i0.val) + d by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                · exact Nat.mod_eq_of_lt (by omega)
              rw [hrk_val _ hnp_lt, hrk_val _ hp_lt]
              by_cases hp1 : p.val + 1 < d
              · rw [Nat.mod_eq_of_lt hp1] at hq_ne ⊢
                split_ifs <;> omega
              · have hp_top : p.val + 1 = d := by omega
                rw [hp_top, Nat.mod_self] at hq_ne ⊢
                split_ifs <;> omega
            rw [hrk_step, mul_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast] at hprod_le
            have hlam2 : lam ^ 2 = ((d : ℝ) ^ 40)⁻¹ := by
              dsimp only [lam]; rw [inv_pow, ← pow_mul]
            rw [hlam2] at hprod_le
            calc (V0 (p, next p) (p, next p)).re * Complex.normSq (a p) * Complex.normSq (bvec (next p))
                = (V0 (p, next p) (p, next p)).re * (Complex.normSq (a p) * Complex.normSq (bvec (next p))) := by ring
              _ ≤ (V0 (p, next p) (p, next p)).re * (4 * ((d : ℝ) ^ 40)⁻¹) :=
                  mul_le_mul_of_nonneg_left hprod_le hVnn
              _ = 4 * ((d : ℝ) ^ 40)⁻¹ * (V0 (p, next p) (p, next p)).re := by ring
          · have hnc : q.val ≠ (p.val + 1) % d := fun h => hc (Fin.ext h)
            simp only [hc, hpq, hnc, ne_eq, not_false_eq_true, and_self, ↓reduceIte, zero_add]
            have hrk_p_lt : rk p < d := Nat.mod_lt _ (by omega)
            have hrk_q_pos : 1 ≤ rk q := by
              have hq_lt := q.isLt; have hi0_lt := i0.isLt
              have hq_ne : q.val ≠ i0.val := fun h => hq0 (Fin.ext h)
              dsimp only [rk]
              by_cases hle : i0.val ≤ q.val
              · rw [show q.val + d - i0.val = (q.val - i0.val) + d by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                omega
              · rw [Nat.mod_eq_of_lt (by omega)]; omega
            have hdiff_ge : -((d - 2 : ℕ) : ℤ) ≤ (rk q : ℤ) - (rk p : ℤ) := by omega
            have hlam_le1 : lam ≤ 1 := by
              dsimp only [lam]
              exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hd3]))
            have hpow_le : lam ^ (2 * ((rk q : ℤ) - (rk p : ℤ))) ≤ (d : ℝ) ^ (40 * (d - 2)) := by
              have h1 : lam ^ (2 * ((rk q : ℤ) - (rk p : ℤ))) ≤ lam ^ (-(2 * ((d - 2 : ℕ) : ℤ))) :=
                zpow_le_zpow_right_of_le_one₀ hlam_pos hlam_le1 (by omega)
              have h2 : lam ^ (-(2 * ((d - 2 : ℕ) : ℤ))) = (d : ℝ) ^ (40 * (d - 2)) := by
                dsimp only [lam]
                rw [_root_.zpow_neg,
                  show (2 * ((d - 2 : ℕ) : ℤ)) = ((2 * (d - 2) : ℕ) : ℤ) by push_cast; ring,
                  zpow_natCast, inv_pow, inv_inv, ← pow_mul,
                  show 20 * (2 * (d - 2)) = 40 * (d - 2) by omega]
              linarith only [h1, h2]
            calc (V0 (p, q) (p, q)).re * Complex.normSq (a p) * Complex.normSq (bvec q)
                = (V0 (p, q) (p, q)).re * (Complex.normSq (a p) * Complex.normSq (bvec q)) := by ring
              _ ≤ (V0 (p, q) (p, q)).re * (4 * (d : ℝ) ^ (40 * (d - 2))) :=
                  mul_le_mul_of_nonneg_left (hprod_le.trans (by linarith only [hpow_le])) hVnn
              _ = 4 * (d : ℝ) ^ (40 * (d - 2)) * (V0 (p, q) (p, q)).re := by ring
    have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun p _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun q _ => hterm p q
    simp_rw [Finset.sum_add_distrib] at hsum_le
    have hC_sum : (∑ p : Fin d, ∑ q : Fin d,
        if q = next p then 4 * ((d : ℝ) ^ 40)⁻¹ * (V0 (p, q) (p, q)).re else 0) ≤
        4 * ((d : ℝ) ^ 40)⁻¹ := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
      have hdc_le : ∑ p : Fin d, (V0 (p, next p) (p, next p)).re ≤ 1 := by
        have hle_tot : ∑ p : Fin d, (V0 (p, next p) (p, next p)).re ≤
            ∑ p : Fin d, ∑ q : Fin d, (V0 (p, q) (p, q)).re :=
          Finset.sum_le_sum fun p _ =>
            Finset.single_le_sum (fun q _ => (bp_diag_bounds hV0_bp hV0_tr_re (p, q)).1)
              (Finset.mem_univ (next p))
        have htr : ∑ p : Fin d, ∑ q : Fin d, (V0 (p, q) (p, q)).re = 1 := by
          simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Fintype.sum_prod_type] using hV0_tr_re
        linarith only [hle_tot, htr]
      have h4pos : (0 : ℝ) ≤ 4 * ((d : ℝ) ^ 40)⁻¹ := by positivity
      nlinarith only [hdc_le, h4pos]
    have hB_sum : (∑ p : Fin d, ∑ q : Fin d,
        if p ≠ q ∧ q.val ≠ (p.val + 1) % d then
          4 * (d : ℝ) ^ (40 * (d - 2)) * (V0 (p, q) (p, q)).re else 0) ≤
        4 * ((d : ℝ) ^ 40)⁻¹ := by
      have hpull : (∑ p : Fin d, ∑ q : Fin d,
          if p ≠ q ∧ q.val ≠ (p.val + 1) % d then
            4 * (d : ℝ) ^ (40 * (d - 2)) * (V0 (p, q) (p, q)).re else 0) =
          4 * (d : ℝ) ^ (40 * (d - 2)) * b := by
        dsimp only [b]; rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
      rw [hpull]
      have hpow_mul : (d : ℝ) ^ (40 * (d - 2)) * ((d : ℝ) ^ (40 * (d - 1)))⁻¹ =
          ((d : ℝ) ^ 40)⁻¹ := by
        rw [show 40 * (d - 1) = 40 * (d - 2) + 40 by omega, pow_add, mul_inv,
          ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      calc 4 * (d : ℝ) ^ (40 * (d - 2)) * b
          ≤ 4 * (d : ℝ) ^ (40 * (d - 2)) * ((d : ℝ) ^ (40 * (d - 1)))⁻¹ :=
            mul_le_mul_of_nonneg_left (hb_le.trans hu_main) (by positivity)
        _ = 4 * ((d : ℝ) ^ 40)⁻¹ := by rw [mul_assoc, hpow_mul]
    linarith only [hsum_le, hC_sum, hB_sum]
  linarith only [hpt_nn, hexp, hoff_le]

/-- Pin diagonal `H_{ii} ≥ c/2` and off-diagonal `‖H_{ij}‖ > 3 c / 4` from row sums and deleted-index bounds. -/
private theorem twirl_H_pinning {d : ℕ} (hd : 3 ≤ d)
    (H : Matrix (Fin d) (Fin d) ℂ) (hH_herm : H.IsHermitian)
    (c b u t : ℝ)
    (hc_gt_2alpha : 2 * cyclicAlpha d / (d : ℝ) < c)
    (hc_gt_inv_d2 : 1 / (d : ℝ) ^ 2 < c)
    (htrH : H.trace.re = 1 - (d : ℝ) * c - b)
    (ht_def : t = (star (fun _ : Fin d => (1 : ℂ)) ⬝ᵥ H.mulVec (fun _ => 1)).re + (d : ℝ) * c + b)
    (hb_bounds : 0 ≤ b ∧ b ≤ u)
    (ht_bounds : 0 ≤ t ∧ t ≤ u)
    (hu80 : u ≤ ((d : ℝ) ^ 80)⁻¹)
    (he_bd : ∀ i : Fin d, ‖(H.mulVec (fun _ => 1)) i + (c : ℂ)‖ ≤ ((d : ℝ) ^ 30)⁻¹)
    (hdel : ∀ (i0 : Fin d) (z : Fin d → ℂ), z i0 = 0 → (∀ j : Fin d, ‖z j‖ ≤ 2) →
      -(8 * ((d : ℝ) ^ 40)⁻¹) ≤ (star z ⬝ᵥ H.mulVec z).re) :
    (∀ i : Fin d, c / 2 ≤ (H i i).re) ∧
    (∀ i j : Fin d, i ≠ j → (3 / 4 : ℝ) * c < ‖H i j‖) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith only [hd3]
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hc_pos : 0 < c := lt_trans (by positivity) hc_gt_inv_d2
  have hu0 : 0 ≤ u := hb_bounds.1.trans hb_bounds.2
  let ones : Fin d → ℂ := fun _ => 1
  let δ (i : Fin d) : ℝ := (H i i).re - ((d : ℝ) - 2) * c
  have hδ_sum : ∑ i : Fin d, δ i ≤ c / (100 * (d : ℝ) ^ 2) := by
    have h1 : ∑ i : Fin d, δ i = 1 - (d : ℝ) * ((d : ℝ) - 1) * c - b := by
      simp only [δ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have htr : ∑ i : Fin d, (H i i).re = H.trace.re := by
        simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
      linarith only [htr, htrH]
    have h2 : 1 < (d : ℝ) * ((d : ℝ) - 1 + cyclicEta d) * c := by
      have hden : 0 < (d : ℝ) * ((d : ℝ) - 1 + cyclicEta d) :=
        mul_pos hd_pos (by linarith only [hd3, cyclicEta_pos hd])
      have hα_eq : 2 * cyclicAlpha d / (d : ℝ) = 1 / ((d : ℝ) * ((d : ℝ) - 1 + cyclicEta d)) := by
        dsimp only [cyclicAlpha]
        rw [one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul,
          ← one_div, div_div, mul_comm ((d : ℝ) - 1 + cyclicEta d) (d : ℝ)]
      rw [hα_eq, one_div, inv_lt_iff_one_lt_mul₀' hden] at hc_gt_2alpha
      exact hc_gt_2alpha
    have h3 : (d : ℝ) * cyclicEta d * c = c / (100 * (d : ℝ) ^ 2) := by
      dsimp only [cyclicEta]
      rw [mul_one_div, show (100 : ℝ) * (d : ℝ) ^ 3 = (d : ℝ) * (100 * (d : ℝ) ^ 2) by ring,
        div_mul_eq_div_div, div_self hd_ne, one_div, mul_comm, div_eq_mul_inv]
    linarith only [h1, h2, h3, hb_bounds.1]
  let err : ℝ := 8 * ((d : ℝ) ^ 40)⁻¹ + 2 * ((d : ℝ) ^ 30)⁻¹ + u
  have herr_nn : 0 ≤ err := by dsimp only [err]; positivity
  have hA_eq (i : Fin d) :
      let z : Fin d → ℂ := fun k => if k = i then 0 else 1
      (star z ⬝ᵥ H.mulVec z).re =
        δ i + t - b - 2 * ((H.mulVec ones) i + (c : ℂ)).re := by
    intro z
    have hz_eq : z = ones - (fun k => if k = i then (1 : ℂ) else 0) := by
      funext k; by_cases hk : k = i <;> simp [z, ones, hk]
    let ei : Fin d → ℂ := fun k => if k = i then 1 else 0
    have hquad : (star z ⬝ᵥ H.mulVec z).re =
        (star ones ⬝ᵥ H.mulVec ones).re - 2 * ((H.mulVec ones) i).re + (H i i).re := by
      rw [hz_eq, Matrix.mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
      have h1 : star ei ⬝ᵥ H.mulVec ones = (H.mulVec ones) i := by
        simp only [dotProduct, Pi.star_apply, ei]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk; simp [hk]
        · intro hc; exact absurd (Finset.mem_univ i) hc
      have h2 : star ones ⬝ᵥ H.mulVec ei = star ((H.mulVec ones) i) := by
        rw [← h1]
        simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, star_star, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        have hh := congrFun (congrFun hH_herm.eq k) l
        simp only [conjTranspose_apply] at hh
        rw [← hh, star_star]; ring
      have h3 : star ei ⬝ᵥ H.mulVec ei = H i i := by
        simp only [dotProduct, mulVec, Pi.star_apply, ei]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, star_one, one_mul]
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hk; simp [hk]
          · intro hc; exact absurd (Finset.mem_univ i) hc
        · intro k _ hk; simp [hk]
        · intro hc; exact absurd (Finset.mem_univ i) hc
      rw [h1, h2, h3]
      simp only [Complex.sub_re, Complex.star_def, Complex.conj_re]; ring
    rw [hquad]
    simp only [Complex.add_re, Complex.ofReal_re]
    dsimp only [δ]
    linarith only [ht_def]
  have hδ_lb (i : Fin d) : -err ≤ δ i := by
    let z : Fin d → ℂ := fun k => if k = i then 0 else 1
    have hA_lb := hdel i z (by simp [z]) (fun k => by by_cases hk : k = i <;> simp [z, hk])
    have hA := hA_eq i
    dsimp only at hA
    dsimp only [z] at hA_lb
    have he_re : |((H.mulVec ones) i + (c : ℂ)).re| ≤ ((d : ℝ) ^ 30)⁻¹ :=
      (Complex.abs_re_le_norm _).trans (he_bd i)
    have hre_ge : -((d : ℝ) ^ 30)⁻¹ ≤ ((H.mulVec ones) i + (c : ℂ)).re := by
      linarith only [neg_abs_le ((H.mulVec ones) i + (c : ℂ)).re, he_re]
    dsimp only [err]
    linarith only [hA_lb, hA, hre_ge, ht_bounds.2, hb_bounds.1]
  have hδ_ub (i : Fin d) : δ i ≤ c / (100 * (d : ℝ) ^ 2) + ((d : ℝ) - 1) * err := by
    have hrest : -(((d : ℝ) - 1) * err) ≤ ∑ j ∈ (Finset.univ : Finset (Fin d)).erase i, δ j := by
      calc -(((d : ℝ) - 1) * err)
          = ∑ _j ∈ (Finset.univ : Finset (Fin d)).erase i, (-err) := by
              simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
              ring
        _ ≤ _ := Finset.sum_le_sum fun j _ => hδ_lb j
    have hsplit : ∑ j : Fin d, δ j = δ i + ∑ j ∈ (Finset.univ : Finset (Fin d)).erase i, δ j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    linarith only [hδ_sum, hrest, hsplit]
  have herr_tiny : (d : ℝ) * err ≤ c / (100 * (d : ℝ) ^ 2) := by
    have h1 : err ≤ 11 * ((d : ℝ) ^ 30)⁻¹ := by
      dsimp only [err]
      have h40 : ((d : ℝ) ^ 40)⁻¹ ≤ ((d : ℝ) ^ 30)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith only [hd3]) (by omega))
      have h80 : u ≤ ((d : ℝ) ^ 30)⁻¹ :=
        hu80.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith only [hd3]) (by omega)))
      linarith only [h40, h80]
    have hpow : 1100 * (d : ℝ) ^ 5 ≤ (d : ℝ) ^ 30 := by
      have h1 : (1100 : ℝ) ≤ 3 ^ 7 := by norm_num
      have h2 : (3 : ℝ) ^ 7 ≤ (d : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hd3 7
      have h3 : (d : ℝ) ^ 12 ≤ (d : ℝ) ^ 30 := pow_le_pow_right₀ (by linarith only [hd3]) (by omega)
      have h4 : (d : ℝ) ^ 7 * (d : ℝ) ^ 5 = (d : ℝ) ^ 12 := by ring
      have h5 : (0 : ℝ) ≤ (d : ℝ) ^ 5 := by positivity
      nlinarith only [h1, h2, h3, h4, h5]
    have hle : (d : ℝ) * err ≤ 11 * (d : ℝ) * ((d : ℝ) ^ 30)⁻¹ := by
      nlinarith only [h1, hd_pos]
    have hlt : 11 * (d : ℝ) * ((d : ℝ) ^ 30)⁻¹ ≤ (1 / (d : ℝ) ^ 2) / (100 * (d : ℝ) ^ 2) := by
      rw [show (1 / (d : ℝ) ^ 2) / (100 * (d : ℝ) ^ 2) = 1 / (100 * (d : ℝ) ^ 4) by ring,
        ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 : 11 * (d : ℝ) * (100 * (d : ℝ) ^ 4) = 1100 * (d : ℝ) ^ 5 := by ring
      linarith only [hpow, h5]
    have hdiv : (1 / (d : ℝ) ^ 2) / (100 * (d : ℝ) ^ 2) < c / (100 * (d : ℝ) ^ 2) :=
      div_lt_div_of_pos_right hc_gt_inv_d2 (by positivity)
    linarith only [hle, hlt, hdiv]
  have hH_diag (i : Fin d) : c / 2 ≤ (H i i).re ∧ (H i i).re ≤ (d : ℝ) * c := by
    have hlb := hδ_lb i
    have hub := hδ_ub i
    have herr_le : err ≤ c / 2 := by
      have h100 : (d : ℝ) * err ≤ c / 100 := by
        have h9 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith only [hd3]
        have hle_c : c / (100 * (d : ℝ) ^ 2) ≤ c / 100 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [h9, hc_pos]
        linarith only [herr_tiny, hle_c]
      nlinarith only [h100, hd3, herr_nn, hc_pos]
    have hδ_le_2c : δ i ≤ 2 * c := by
      have h1 : c / (100 * (d : ℝ) ^ 2) ≤ c := by
        rw [div_le_iff₀ (by positivity)]
        have h9 : (1 : ℝ) ≤ 100 * (d : ℝ) ^ 2 := by nlinarith only [hd3]
        nlinarith only [h9, hc_pos]
      have h2 : ((d : ℝ) - 1) * err ≤ c := by
        have hdm : ((d : ℝ) - 1) * err ≤ (d : ℝ) * err := by linarith only [herr_nn]
        linarith only [hdm, herr_tiny, h1]
      linarith only [hub, h1, h2]
    dsimp only [δ] at hlb hδ_le_2c
    exact ⟨by nlinarith only [hlb, herr_le, hd3, hc_pos], by nlinarith only [hδ_le_2c, hd3, hc_pos]⟩
  have hH_off (i j : Fin d) (hij : i ≠ j) : (3 / 4 : ℝ) * c < ‖H i j‖ := by
    let z0 : Fin d → ℂ := fun k => if k = i then 0 else 1
    let g : ℂ := (H.mulVec z0) j
    have hg_eq : g = ((H.mulVec ones) j + (c : ℂ)) - (H j i + (c : ℂ)) := by
      dsimp only [g, mulVec, dotProduct, z0, ones]
      have hsplit : ∑ k : Fin d, H j k * (if k = i then (0 : ℂ) else 1) =
          (∑ k : Fin d, H j k * 1) - H j i := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ (fun k => H j k * 1) (Finset.mem_univ i)]
        simp only [↓reduceIte, mul_zero, zero_add]
        have hrest : ∑ k ∈ (Finset.univ : Finset (Fin d)).erase i,
            H j k * (if k = i then (0 : ℂ) else 1) =
            ∑ k ∈ (Finset.univ : Finset (Fin d)).erase i, H j k * 1 :=
          Finset.sum_congr rfl fun k hk => by
            have hne : k ≠ i := (Finset.mem_erase.mp hk).1
            simp [hne]
        rw [hrest, mul_one]; ring
      rw [hsplit]; ring
    have hg_bd : ‖g‖ ≤ 2 * (d : ℝ) * (c / (50 * (d : ℝ) ^ 2) + c / (16 * (d : ℝ)) +
        8 * ((d : ℝ) ^ 40)⁻¹) := by
      by_cases hg0 : g = 0
      · rw [hg0, norm_zero]; positivity
      let w : ℂ := -g / ((‖g‖ : ℝ) : ℂ)
      have hw_norm : ‖w‖ = 1 := by
        have hn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg0
        dsimp only [w]
        rw [norm_div, norm_neg, Complex.norm_of_nonneg (norm_nonneg g), div_self hn]
      have hw_mul : w * star g = ((-‖g‖ : ℝ) : ℂ) := by
        have hn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg0
        dsimp only [w]
        rw [div_mul_eq_mul_div, neg_mul, Complex.star_def, Complex.mul_conj,
          ← Complex.sq_norm, sq, Complex.ofReal_mul, Complex.ofReal_neg]
        field_simp [Complex.ofReal_ne_zero.mpr hn]
      let ej : Fin d → ℂ := fun k => if k = j then 1 else 0
      let s : ℂ := ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) * w
      let z : Fin d → ℂ := z0 + s • ej
      have hz_i : z i = 0 := by simp [z, z0, ej, hij]
      have hz_norm (k : Fin d) : ‖z k‖ ≤ 2 := by
        dsimp only [z, z0, ej, s]
        by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hkj : k = j
          · subst hkj
            simp only [hki, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
            calc ‖(1 : ℂ) + ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) * w‖
                ≤ ‖(1 : ℂ)‖ + ‖((1 / (4 * (d : ℝ)) : ℝ) : ℂ) * w‖ := norm_add_le _ _
              _ = 1 + 1 / (4 * (d : ℝ)) := by
                  rw [norm_one, norm_mul, hw_norm, mul_one,
                    Complex.norm_of_nonneg (by positivity)]
              _ ≤ 2 := by
                  have : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hd3]
                  linarith only [this]
          · simp [hki, hkj]
      have hlb := hdel i z hz_i hz_norm
      have hexp : (star z ⬝ᵥ H.mulVec z).re =
          (star z0 ⬝ᵥ H.mulVec z0).re - (1 / (2 * (d : ℝ))) * ‖g‖ +
            (1 / (16 * (d : ℝ) ^ 2)) * (H j j).re := by
        dsimp only [z]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul, add_dotProduct,
          dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul,
          dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        have h1 : star ej ⬝ᵥ H.mulVec z0 = g := by
          simp only [dotProduct, Pi.star_apply, ej, g]
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [hk]
          · intro hc; exact absurd (Finset.mem_univ j) hc
        have h2 : star z0 ⬝ᵥ H.mulVec ej = star g := by
          rw [← h1]
          simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, star_star, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          have hh := congrFun (congrFun hH_herm.eq k) l
          simp only [conjTranspose_apply] at hh
          rw [← hh, star_star]; ring
        have h3 : star ej ⬝ᵥ H.mulVec ej = H j j := by
          simp only [dotProduct, mulVec, Pi.star_apply, ej]
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte, star_one, one_mul]
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hk; simp [hk]
            · intro hc; exact absurd (Finset.mem_univ j) hc
          · intro k _ hk; simp [hk]
          · intro hc; exact absurd (Finset.mem_univ j) hc
        rw [h1, h2, h3]
        have hcross : (s * star g + star s * g).re = -(1 / (2 * (d : ℝ))) * ‖g‖ := by
          have hconj : star s * g = star (s * star g) := by
            symm; rw [star_mul, star_star, mul_comm]
          have hs_g : s * star g = ((-(1 / (4 * (d : ℝ)) * ‖g‖) : ℝ) : ℂ) := by
            dsimp only [s]
            rw [mul_assoc, hw_mul, ← Complex.ofReal_mul]; push_cast; ring
          rw [hconj, hs_g, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.ofReal_re]
          ring
        have hss : star s * s = ((1 / (16 * (d : ℝ) ^ 2) : ℝ) : ℂ) := by
          have hwu : star w * w = 1 := by
            rw [Complex.star_def, conj_mul_eq_normSq, ← Complex.sq_norm, hw_norm]; simp
          dsimp only [s]
          rw [star_mul, Complex.star_def, Complex.conj_ofReal]
          calc (starRingEnd ℂ) w * ((1 / (4 * (d : ℝ)) : ℝ) : ℂ) *
                (((1 / (4 * (d : ℝ)) : ℝ) : ℂ) * w)
              = (((1 / (4 * (d : ℝ)) : ℝ) : ℂ) * ((1 / (4 * (d : ℝ)) : ℝ) : ℂ)) *
                  (star w * w) := by simp only [Complex.star_def]; ring
            _ = ((1 / (16 * (d : ℝ) ^ 2) : ℝ) : ℂ) := by
                  rw [hwu, mul_one, ← Complex.ofReal_mul]; congr 1; ring
        have hre_all :
            ((star z0 ⬝ᵥ H.mulVec z0 + s * star g) + (star s * g + star s * (s * H j j))).re =
            (star z0 ⬝ᵥ H.mulVec z0).re + (s * star g + star s * g).re +
              (star s * s * H j j).re := by
          simp only [Complex.add_re, mul_assoc]; ring
        rw [hre_all, hcross, hss, Complex.re_ofReal_mul]; ring
      have hAi_ub : (star z0 ⬝ᵥ H.mulVec z0).re ≤ c / (50 * (d : ℝ) ^ 2) := by
        have hA := hA_eq i
        have hub := hδ_ub i
        have he_re : -((H.mulVec ones) i + (c : ℂ)).re ≤ ((d : ℝ) ^ 30)⁻¹ := by
          have := (Complex.abs_re_le_norm _).trans (he_bd i)
          linarith only [(neg_le_abs _).trans this]
        have herr_split : t + 2 * ((d : ℝ) ^ 30)⁻¹ ≤ err := by
          dsimp only [err]
          have h40nn : (0 : ℝ) ≤ 8 * ((d : ℝ) ^ 40)⁻¹ := by positivity
          linarith only [ht_bounds.2, h40nn]
        have h1 : (star z0 ⬝ᵥ H.mulVec z0).re ≤ c / (100 * (d : ℝ) ^ 2) + (d : ℝ) * err := by
          dsimp only [z0]; linarith only [hA, hub, hb_bounds.1, he_re, herr_split]
        have h50 : c / (100 * (d : ℝ) ^ 2) + c / (100 * (d : ℝ) ^ 2) = c / (50 * (d : ℝ) ^ 2) := by ring
        linarith only [h1, herr_tiny, h50]
      have hHjj_ub : (1 / (16 * (d : ℝ) ^ 2)) * (H j j).re ≤ c / (16 * (d : ℝ)) := by
        have h1 := (hH_diag j).2
        calc (1 / (16 * (d : ℝ) ^ 2)) * (H j j).re
            ≤ (1 / (16 * (d : ℝ) ^ 2)) * ((d : ℝ) * c) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = c / (16 * (d : ℝ)) := by
              rw [show (16 : ℝ) * (d : ℝ) ^ 2 = (d : ℝ) * (16 * (d : ℝ)) by ring,
                one_div, mul_inv, mul_comm ((d : ℝ)⁻¹), mul_assoc,
                ← mul_assoc ((d : ℝ)⁻¹), inv_mul_cancel₀ hd_ne, one_mul, mul_comm, div_eq_mul_inv]
      have hstep : (1 / (2 * (d : ℝ))) * ‖g‖ ≤
          c / (50 * (d : ℝ) ^ 2) + c / (16 * (d : ℝ)) + 8 * ((d : ℝ) ^ 40)⁻¹ := by
        linarith only [hlb, hexp, hAi_ub, hHjj_ub]
      have hmul := mul_le_mul_of_nonneg_left hstep (show (0 : ℝ) ≤ 2 * (d : ℝ) by positivity)
      have hlhs : 2 * (d : ℝ) * ((1 / (2 * (d : ℝ))) * ‖g‖) = ‖g‖ := by
        rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
      linarith only [hmul, hlhs]
    have hHji_close : ‖H j i + (c : ℂ)‖ < c / 4 := by
      have htri : ‖H j i + (c : ℂ)‖ ≤ ‖g‖ + ‖(H.mulVec ones) j + (c : ℂ)‖ := by
        have : H j i + (c : ℂ) = ((H.mulVec ones) j + (c : ℂ)) - g := by rw [hg_eq]; ring
        rw [this]
        have := norm_sub_le ((H.mulVec ones) j + (c : ℂ)) g
        linarith only [this]
      have h1 : 2 * (d : ℝ) * (c / (50 * (d : ℝ) ^ 2) + c / (16 * (d : ℝ))) ≤ (83 / 600 : ℝ) * c := by
        have hsimp : 2 * (d : ℝ) * (c / (50 * (d : ℝ) ^ 2) + c / (16 * (d : ℝ))) =
            c / (25 * (d : ℝ)) + c / 8 := by
          have ha : 2 * (d : ℝ) * (c / (50 * (d : ℝ) ^ 2)) = c / (25 * (d : ℝ)) := by
            field_simp [hd_ne]; ring
          have hb : 2 * (d : ℝ) * (c / (16 * (d : ℝ))) = c / 8 := by
            field_simp [hd_ne]; ring
          rw [mul_add, ha, hb]
        rw [hsimp]
        have hd_75 : c / (25 * (d : ℝ)) ≤ c / 75 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hd3, hc_pos]
        linarith only [hd_75]
      have htail : 2 * (d : ℝ) * (8 * ((d : ℝ) ^ 40)⁻¹) + ((d : ℝ) ^ 30)⁻¹ < c / 100 := by
        have h16 : 2 * (d : ℝ) * (8 * ((d : ℝ) ^ 40)⁻¹) ≤ 16 * ((d : ℝ) ^ 30)⁻¹ := by
          have hpow : (d : ℝ) ^ 40 = (d : ℝ) * (d : ℝ) ^ 39 := by ring
          have hcan : (d : ℝ) * ((d : ℝ) ^ 40)⁻¹ = ((d : ℝ) ^ 39)⁻¹ := by
            rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
          rw [show 2 * (d : ℝ) * (8 * ((d : ℝ) ^ 40)⁻¹) = 16 * ((d : ℝ) * ((d : ℝ) ^ 40)⁻¹) by ring,
            hcan]
          have hle : ((d : ℝ) ^ 39)⁻¹ ≤ ((d : ℝ) ^ 30)⁻¹ :=
            inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith only [hd3]) (by omega))
          linarith only [hle]
        have hpow : 1700 * (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 30 := by
          have h1 : (1700 : ℝ) ≤ 3 ^ 7 := by norm_num
          have h2 : (3 : ℝ) ^ 7 ≤ (d : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hd3 7
          have h3 : (d : ℝ) ^ 9 ≤ (d : ℝ) ^ 30 := pow_le_pow_right₀ (by linarith only [hd3]) (by omega)
          have h4 : (d : ℝ) ^ 7 * (d : ℝ) ^ 2 = (d : ℝ) ^ 9 := by ring
          have h5 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
          nlinarith only [h1, h2, h3, h4, h5]
        have h17 : 17 * ((d : ℝ) ^ 30)⁻¹ ≤ (1 / (d : ℝ) ^ 2) / 100 := by
          rw [show (1 / (d : ℝ) ^ 2) / 100 = 1 / (100 * (d : ℝ) ^ 2) by ring,
            ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [hpow]
        have hlt : (1 / (d : ℝ) ^ 2) / 100 < c / 100 :=
          div_lt_div_of_pos_right hc_gt_inv_d2 (by norm_num)
        linarith only [h16, h17, hlt]
      have hdist :
          2 * (d : ℝ) * (c / (50 * (d : ℝ) ^ 2) + c / (16 * (d : ℝ)) + 8 * ((d : ℝ) ^ 40)⁻¹) =
          2 * (d : ℝ) * (c / (50 * (d : ℝ) ^ 2) + c / (16 * (d : ℝ))) +
            2 * (d : ℝ) * (8 * ((d : ℝ) ^ 40)⁻¹) := by ring
      linarith only [htri, hg_bd, he_bd j, h1, htail, hdist, hc_pos]
    have hnorm_sym : ‖H i j‖ = ‖H j i‖ := by
      have hh := congrFun (congrFun hH_herm.eq i) j
      simp only [conjTranspose_apply] at hh
      rw [← hh, norm_star]
    rw [hnorm_sym]
    have htri : c ≤ ‖H j i‖ + ‖H j i + (c : ℂ)‖ := by
      have hc_eq : (c : ℂ) = (H j i + (c : ℂ)) - H j i := by ring
      have hn : ‖(c : ℂ)‖ = c := Complex.norm_of_nonneg hc_pos.le
      conv_lhs => rw [← hn, hc_eq]
      have := norm_sub_le (H j i + (c : ℂ)) (H j i)
      linarith only [this]
    linarith only [htri, hHji_close]
  exact ⟨fun i => (hH_diag i).1, hH_off⟩

/-- Tangential row bounds on the twirled matrix `V₀ = twirlV V` at `h = 0`. -/
private theorem twirl_row_bounds {d : ℕ} (hd : 3 ≤ d)
    (V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hV0_bp : IsProductPositive (twirlV V))
    (hV0_tr_re : (twirlV V).trace.re = 1)
    (hb_le : (∑ p : Fin d × Fin d,
      if p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d then (twirlV V p p).re else 0) ≤
      (twirlV V * cyclicR d).trace.re)
    (i : Fin d) :
    let V0 := twirlV V
    let u := (V0 * cyclicR d).trace.re
    let eps := Real.sqrt ((d : ℝ) * u)
    let next (r : Fin d) : Fin d := ⟨(r.val + 1) % d, Nat.mod_lt _ (by omega)⟩
    let prev (r : Fin d) : Fin d := ⟨(r.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩
    let H : Matrix (Fin d) (Fin d) ℂ :=
      fun r s => if r = s then V0 (r, r) (r, r) else V0 (r, s) (s, r)
    let ci (r : Fin d) : ℝ := (V0 (r, next r) (r, next r)).re
    ‖(H.mulVec (fun _ => 1)) i + (ci i : ℂ)‖ ≤ eps + u ∧
    ‖(H.mulVec (fun _ => 1)) i + (ci (prev i) : ℂ)‖ ≤ eps + u := by
  intro V0 u eps next prev H ci
  let ones : Fin d → ℂ := fun _ => 1
  let b : ℝ := ∑ p : Fin d × Fin d,
    if p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d then (V0 p p).re else 0
  have hnext_prev (r : Fin d) : next (prev r) = r := by
    apply Fin.ext; dsimp only [next, prev]
    have hr := r.isLt
    by_cases h0 : r.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (show d - 1 < d by omega),
        show d - 1 + 1 = d by omega, Nat.mod_self]
    · rw [show r.val + d - 1 = (r.val - 1) + d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show r.val - 1 < d by omega),
        show r.val - 1 + 1 = r.val by omega, Nat.mod_eq_of_lt hr]
  have hprev_next (r : Fin d) : prev (next r) = r := by
    apply Fin.ext; dsimp only [next, prev]
    have hr := r.isLt
    by_cases ht : r.val + 1 < d
    · rw [Nat.mod_eq_of_lt ht, show r.val + 1 + d - 1 = r.val + d by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · have heq : r.val + 1 = d := by omega
      rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  have hH_herm : H.IsHermitian := by
    ext r s
    rw [conjTranspose_apply]
    dsimp only [H]
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte]
      have hh := congrFun (congrFun hV0_bp.1.eq (r, r)) (r, r)
      simpa [conjTranspose_apply] using hh
    · simp only [hrs, Ne.symm hrs, ↓reduceIte]
      have hh := congrFun (congrFun hV0_bp.1.eq (r, s)) (s, r)
      simpa [conjTranspose_apply] using hh
  have htan := bp_phase_tangential_bounds hd hV0_bp hV0_tr_re (fun _ => (0 : Fin 5))
  have hph0 (r : Fin d) : phaseVec (fun _ : Fin d => (0 : Fin 5)) r = 1 := by simp [phaseVec]
  have hV0_im (p : Fin d × Fin d) : (V0 p p).im = 0 := by
    have h := congrFun (congrFun hV0_bp.1.eq p) p
    simp only [conjTranspose_apply, Complex.star_def] at h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him; linarith
  have hV0_real (p : Fin d × Fin d) : V0 p p = ((V0 p p).re : ℂ) :=
    Complex.ext rfl (hV0_im p)
  have hA : ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      V0 (i, j) (k, l) * star (phaseVec (fun _ => 0) j) *
        phaseVec (fun _ => 0) k * phaseVec (fun _ => 0) l =
      (H.mulVec ones) i + (ci i : ℂ) +
      ((∑ j : Fin d, if i ≠ j ∧ j.val ≠ (i.val + 1) % d then (V0 (i, j) (i, j)).re else 0 : ℝ) : ℂ) := by
    simp only [hph0, star_one, mul_one]
    have hinner (j : Fin d) : ∑ k : Fin d, ∑ l : Fin d, V0 (i, j) (k, l) =
        if i = j then V0 (i, i) (i, i) else V0 (i, j) (i, j) + V0 (i, j) (j, i) := by
      by_cases hij : i = j
      · subst hij
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp
          · intro l _ hl; simp [V0, twirlV, Ne.symm hl]
          · intro hc; exact absurd (Finset.mem_univ i) hc
        · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [V0, twirlV, Ne.symm hk]
        · intro hc; exact absurd (Finset.mem_univ i) hc
      · simp only [hij, ↓reduceIte]
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin d)))]
        · rw [Finset.sum_pair hij]
          have h1 : ∑ l : Fin d, V0 (i, j) (i, l) = V0 (i, j) (i, j) := by
            rw [Finset.sum_eq_single j]
            · intro l _ hl; simp [V0, twirlV, Ne.symm hij, Ne.symm hl]
            · intro hc; exact absurd (Finset.mem_univ j) hc
          have h2 : ∑ l : Fin d, V0 (i, j) (j, l) = V0 (i, j) (j, i) := by
            rw [Finset.sum_eq_single i]
            · intro l _ hl; simp [V0, twirlV, hij, Ne.symm hl]
            · intro hc; exact absurd (Finset.mem_univ i) hc
          rw [h1, h2]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          refine Finset.sum_eq_zero fun l _ => by simp [V0, twirlV, Ne.symm hk.1, Ne.symm hk.2]
    simp_rw [hinner]
    simp only [mulVec, dotProduct, ones, mul_one, Complex.ofReal_sum]
    have hterm (j : Fin d) :
        (if i = j then V0 (i, i) (i, i) else V0 (i, j) (i, j) + V0 (i, j) (j, i)) =
        H i j + (if j = next i then (ci i : ℂ) else 0) +
        ((if i ≠ j ∧ j.val ≠ (i.val + 1) % d then (V0 (i, j) (i, j)).re else 0 : ℝ) : ℂ) := by
      by_cases hij : i = j
      · subst hij
        have hnc : i ≠ next i := fun h => mod_succ_ne_self_obs (by omega) i (congrArg Fin.val h)
        simp [H, hnc]
      · by_cases hc : j = next i
        · subst hc
          simp [H, hij, ci, next, ← hV0_real]; ring
        · have hnc : j.val ≠ (i.val + 1) % d := fun h => hc (Fin.ext h)
          simp [H, hij, hc, hnc, ← hV0_real]; ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hB_row_le : ‖((∑ j : Fin d, if i ≠ j ∧ j.val ≠ (i.val + 1) % d
      then (V0 (i, j) (i, j)).re else 0 : ℝ) : ℂ)‖ ≤ u := by
    obtain ⟨_, _, hB_bd⟩ := bp_trace_cyclicR_ge hd hV0_bp
    have hnn : 0 ≤ ∑ j : Fin d, if i ≠ j ∧ j.val ≠ (i.val + 1) % d
        then (V0 (i, j) (i, j)).re else 0 :=
      Finset.sum_nonneg fun j _ => by
        split_ifs with h
        · exact (hB_bd (i, j) h.1 h.2).1
        · exact le_rfl
    have hle_b : (∑ j : Fin d, if i ≠ j ∧ j.val ≠ (i.val + 1) % d
        then (V0 (i, j) (i, j)).re else 0) ≤ b := by
      dsimp only [b]; rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum
        (f := fun r : Fin d => ∑ j : Fin d, if r ≠ j ∧ j.val ≠ (r.val + 1) % d then (V0 (r, j) (r, j)).re else 0)
        (fun r _ => Finset.sum_nonneg fun j _ => by
          split_ifs with h
          · exact (hB_bd (r, j) h.1 h.2).1
          · exact le_rfl) (Finset.mem_univ i)
    rw [Complex.norm_of_nonneg hnn]
    linarith only [hle_b, hb_le]
  have h1 : ‖(H.mulVec ones) i + (ci i : ℂ)‖ ≤ eps + u := by
    have h := htan.1 i
    rw [hA] at h
    have htri := norm_sub_le ((H.mulVec ones) i + (ci i : ℂ) +
      ((∑ j : Fin d, if i ≠ j ∧ j.val ≠ (i.val + 1) % d then (V0 (i, j) (i, j)).re else 0 : ℝ) : ℂ))
      ((∑ j : Fin d, if i ≠ j ∧ j.val ≠ (i.val + 1) % d then (V0 (i, j) (i, j)).re else 0 : ℝ) : ℂ)
    rw [add_sub_cancel_right] at htri
    linarith only [h, htri, hB_row_le]
  have hB_eq : ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      V0 (j, i) (k, l) * star (phaseVec (fun _ => 0) j) *
        phaseVec (fun _ => 0) k * phaseVec (fun _ => 0) l =
      star ((H.mulVec ones) i + (ci (prev i) : ℂ)) +
      ((∑ j : Fin d, if j ≠ i ∧ i.val ≠ (j.val + 1) % d then (V0 (j, i) (j, i)).re else 0 : ℝ) : ℂ) := by
    simp only [hph0, star_one, mul_one]
    have hinner (j : Fin d) : ∑ k : Fin d, ∑ l : Fin d, V0 (j, i) (k, l) =
        if j = i then V0 (i, i) (i, i) else V0 (j, i) (j, i) + V0 (j, i) (i, j) := by
      by_cases hji : j = i
      · subst hji
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hl; simp [V0, twirlV, Ne.symm hl]
          · intro hc; exact absurd (Finset.mem_univ j) hc
        · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [V0, twirlV, Ne.symm hk]
        · intro hc; exact absurd (Finset.mem_univ j) hc
      · simp only [hji, ↓reduceIte]
        rw [← Finset.sum_subset (Finset.subset_univ ({j, i} : Finset (Fin d)))]
        · rw [Finset.sum_pair hji]
          have h1 : ∑ l : Fin d, V0 (j, i) (j, l) = V0 (j, i) (j, i) := by
            rw [Finset.sum_eq_single i]
            · intro l _ hl; simp [V0, twirlV, Ne.symm hji, Ne.symm hl]
            · intro hc; exact absurd (Finset.mem_univ i) hc
          have h2 : ∑ l : Fin d, V0 (j, i) (i, l) = V0 (j, i) (i, j) := by
            rw [Finset.sum_eq_single j]
            · intro l _ hl; simp [V0, twirlV, hji, Ne.symm hl]
            · intro hc; exact absurd (Finset.mem_univ j) hc
          rw [h1, h2]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          refine Finset.sum_eq_zero fun l _ => by simp [V0, twirlV, Ne.symm hk.1, Ne.symm hk.2]
    simp_rw [hinner]
    simp only [mulVec, dotProduct, ones, mul_one, star_add, star_sum, Complex.star_def,
      Complex.conj_ofReal, Complex.ofReal_sum]
    have hterm (j : Fin d) :
        (if j = i then V0 (i, i) (i, i) else V0 (j, i) (j, i) + V0 (j, i) (i, j)) =
        (starRingEnd ℂ) (H i j) + (if j = prev i then (ci (prev i) : ℂ) else 0) +
        ((if j ≠ i ∧ i.val ≠ (j.val + 1) % d then (V0 (j, i) (j, i)).re else 0 : ℝ) : ℂ) := by
      have hHj : (starRingEnd ℂ) (H i j) = H j i := by
        have h := congrFun (congrFun hH_herm.eq j) i
        simpa [conjTranspose_apply, Complex.star_def] using h
      rw [hHj]
      by_cases hji : j = i
      · subst hji
        have hnp : j ≠ prev j := fun h => mod_succ_ne_self_obs (by omega) j (by
          have h1 := hnext_prev j
          rw [← h] at h1
          exact (congrArg Fin.val h1).symm)
        simp [H, hnp]
      · by_cases hp : j = prev i
        · subst hp
          have hni : next (prev i) = i := hnext_prev i
          have hi_eq : i.val = ((prev i).val + 1) % d := (congrArg Fin.val hni).symm
          simp [H, hji, ci, hni, hi_eq, ← hV0_real]; ring
        · have hnc : i.val ≠ (j.val + 1) % d := fun h => by
            have hni : next j = i := Fin.ext h.symm
            exact hp (by rw [← hprev_next j, hni])
          simp [H, hji, hp, hnc, ← hV0_real]; ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hB_col_le : ‖((∑ j : Fin d, if j ≠ i ∧ i.val ≠ (j.val + 1) % d
      then (V0 (j, i) (j, i)).re else 0 : ℝ) : ℂ)‖ ≤ u := by
    obtain ⟨_, _, hB_bd⟩ := bp_trace_cyclicR_ge hd hV0_bp
    have hnn : 0 ≤ ∑ j : Fin d, if j ≠ i ∧ i.val ≠ (j.val + 1) % d
        then (V0 (j, i) (j, i)).re else 0 :=
      Finset.sum_nonneg fun j _ => by
        split_ifs with h
        · exact (hB_bd (j, i) h.1 h.2).1
        · exact le_rfl
    have hle_b : (∑ j : Fin d, if j ≠ i ∧ i.val ≠ (j.val + 1) % d
        then (V0 (j, i) (j, i)).re else 0) ≤ b := by
      dsimp only [b]; rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.single_le_sum
        (f := fun r : Fin d => ∑ j : Fin d, if j ≠ r ∧ r.val ≠ (j.val + 1) % d then (V0 (j, r) (j, r)).re else 0)
        (fun r _ => Finset.sum_nonneg fun j _ => by
          split_ifs with h
          · exact (hB_bd (j, r) h.1 h.2).1
          · exact le_rfl) (Finset.mem_univ i)
    rw [Complex.norm_of_nonneg hnn]
    linarith only [hle_b, hb_le]
  have h2 : ‖(H.mulVec ones) i + (ci (prev i) : ℂ)‖ ≤ eps + u := by
    have h := htan.2 i
    rw [hB_eq] at h
    have htri := norm_sub_le (star ((H.mulVec ones) i + (ci (prev i) : ℂ)) +
      ((∑ j : Fin d, if j ≠ i ∧ i.val ≠ (j.val + 1) % d then (V0 (j, i) (j, i)).re else 0 : ℝ) : ℂ))
      ((∑ j : Fin d, if j ≠ i ∧ i.val ≠ (j.val + 1) % d then (V0 (j, i) (j, i)).re else 0 : ℝ) : ℂ)
    rw [add_sub_cancel_right, norm_star] at htri
    linarith only [h, htri, hB_col_le]
  exact ⟨h1, h2⟩

/-- Core quantitative estimates of `PROOF_v143.md §4` on the twirled witness `V₀ = twirlV V`. -/
private theorem twirl_block_estimates {d : ℕ} (hd : 3 ≤ d)
    {V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hV : IsProductPositive V) (hVtr : V.trace.re = 1)
    (hneg : (V * cyclicObstructionUnnorm d).trace.re < 0) :
    let V0 := twirlV V
    let u := (V * cyclicR d).trace.re
    let eps := Real.sqrt ((d : ℝ) * u)
    let c : ℝ := (d : ℝ)⁻¹ * ∑ i : Fin d, (V0 (i, ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)
      (i, ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)).re
    (1 / (d : ℝ) ^ 2 < c) ∧
    (10 * (d : ℝ) ^ 2 * eps < c / 10) ∧
    (∀ i : Fin d, c / 2 ≤ (V0 (i, i) (i, i)).re) ∧
    (∀ i j : Fin d, i ≠ j →
      (V0 (i, j) (i, j)).re ≤ 2 * c ∧
      (3 / 4 : ℝ) * c < ‖V0 (i, j) (j, i)‖) := by
  intro V0 u eps c
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  obtain ⟨hu0, hu_main, hu80, heps39, hVY_neg⟩ := detect_u_eps_bounds hd hV hVtr hneg
  obtain ⟨hV0_bp, hV0_tr, hV0_R, hV0_Y⟩ := twirlV_props V hV
  have hV0_tr_re : V0.trace.re = 1 := by rw [hV0_tr, hVtr]
  have hV0_u : (V0 * cyclicR d).trace.re = u := by rw [hV0_R]
  have hV0_Y_neg : (V0 * cyclicY d).trace.re < 0 := by rw [hV0_Y]; exact hVY_neg
  let next (i : Fin d) : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
  let prev (i : Fin d) : Fin d := ⟨(i.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩
  have hnext_prev (i : Fin d) : next (prev i) = i := by
    apply Fin.ext; dsimp [next, prev]; have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d),
        show d - 1 + 1 = d by omega, Nat.mod_self]
    · rw [show i.val + d - 1 = (i.val - 1) + d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.val - 1 < d),
        show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
  have hprev_next (i : Fin d) : prev (next i) = i := by
    apply Fin.ext; dsimp [next, prev]; have hi := i.isLt
    by_cases hlt : i.val + 1 < d
    · rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + d - 1 = i.val + d by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have htop : i.val + 1 = d := by omega
      rw [htop, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d)]; omega
  let H : Matrix (Fin d) (Fin d) ℂ := fun i j => if i = j then V0 (i, i) (i, i) else V0 (i, j) (j, i)
  have hH_herm : H.IsHermitian := by
    ext i j
    rw [conjTranspose_apply]
    by_cases hij : i = j
    · subst hij
      have h := congrFun (congrFun hV0_bp.1.eq (i, i)) (i, i)
      simpa [H, conjTranspose_apply] using h
    · have hji : j ≠ i := Ne.symm hij
      have h := congrFun (congrFun hV0_bp.1.eq (i, j)) (j, i)
      simpa [H, hij, hji, conjTranspose_apply] using h
  have hH_diag_im (i : Fin d) : (H i i).im = 0 := by
    have h := congrFun (congrFun hH_herm.eq i) i
    simp only [conjTranspose_apply, Complex.star_def] at h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him; linarith
  let ci (i : Fin d) : ℝ := (V0 (i, next i) (i, next i)).re
  have hc_sum : ∑ i : Fin d, ci i = (d : ℝ) * c := by
    dsimp only [c, ci, next]
    rw [← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
  let b : ℝ := ∑ p : Fin d × Fin d,
    if p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d then (V0 p p).re else 0
  have hb_bounds : 0 ≤ b ∧ b ≤ u := by
    obtain ⟨_, _, hB_bd⟩ := bp_trace_cyclicR_ge hd hV0_bp
    have hnn : 0 ≤ b := Finset.sum_nonneg fun p _ => by
      split_ifs with h
      · exact (hB_bd p h.1 h.2).1
      · exact le_rfl
    have hle : b ≤ u := by
      have htr_R : (V0 * cyclicR d).trace.re =
          (V0 * cyclicRPhase d).trace.re + b := by
        rw [cyclicR, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
        congr 1
        simp only [b, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cyclicOtherProj,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p]
        · by_cases hB : p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d <;> simp [hB]
        · intro q _ hq; simp [hq]
        · intro hc; exact absurd (Finset.mem_univ p) hc
      have hP_nn : 0 ≤ (V0 * cyclicRPhase d).trace.re := by
        rw [cyclicRPhase_eq_sum_phase (by omega : 1 ≤ d), Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul, show (5 : ℂ)⁻¹ = ((5⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
          Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
        refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun h _ => ?_)
        have hq : (V0 * vecMulVec (phaseProd h) (star (phaseProd h))).trace =
            star (phaseProd h) ⬝ᵥ V0.mulVec (phaseProd h) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply,
            Pi.star_apply, dotProduct, mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
        rw [hq]; exact hV0_bp.2 (phaseVec h) (phaseVec h)
      linarith [hV0_u]
    exact ⟨hnn, hle⟩
  -- Trace decomposition of `V0` and evaluation of `t = 1^* H 1 + d c + b` and `Tr(V0 Y)`.
  let ones : Fin d → ℂ := fun _ => 1
  have htrH : H.trace.re = 1 - (d : ℝ) * c - b := by
    have hsplit : V0.trace.re = H.trace.re + (∑ i : Fin d, ci i) + b := by
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Fintype.sum_prod_type, b, H, ci, ↓reduceIte]
      have hterm (i j : Fin d) :
          (V0 (i, j) (i, j)).re =
          (if j = i then (V0 (i, i) (i, i)).re else 0) +
          (if j = next i then (V0 (i, next i) (i, next i)).re else 0) +
          (if i ≠ j ∧ j.val ≠ (i.val + 1) % d then (V0 (i, j) (i, j)).re else 0) := by
        by_cases h1 : j = i
        · subst h1
          have hnc : j ≠ next j := fun h => mod_succ_ne_self_obs (by omega) j (congrArg Fin.val h)
          simp [hnc]
        · by_cases h2 : j = next i
          · subst h2
            simp [h1, next]
          · have h2' : j.val ≠ (i.val + 1) % d := fun h => h2 (Fin.ext h)
            simp [h1, Ne.symm h1, h2, h2']
      have hsum_eq : ∑ i : Fin d, ∑ j : Fin d, (V0 (i, j) (i, j)).re =
          ∑ i : Fin d, ∑ j : Fin d,
            ((if j = i then (V0 (i, i) (i, i)).re else 0) +
             (if j = next i then (V0 (i, next i) (i, next i)).re else 0) +
             (if i ≠ j ∧ j.val ≠ (i.val + 1) % d then (V0 (i, j) (i, j)).re else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm i j
      rw [hsum_eq]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith [hV0_tr_re, hc_sum]
  let t : ℝ := (star ones ⬝ᵥ H.mulVec ones).re + (d : ℝ) * c + b
  have ht_bounds : 0 ≤ t ∧ t ≤ u := by
    have hprod_eq : (star (phaseProd (fun _ => (0 : Fin 5))) ⬝ᵥ
        V0.mulVec (phaseProd (fun _ => (0 : Fin 5)))).re = t := by
      have hp0 (p : Fin d × Fin d) : phaseProd (fun _ : Fin d => (0 : Fin 5)) p = 1 := by
        simp [phaseProd, phaseVec]
      have hsum : star (phaseProd (fun _ => (0 : Fin 5))) ⬝ᵥ
          V0.mulVec (phaseProd (fun _ => (0 : Fin 5))) =
          ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, V0 p q := by
        simp only [dotProduct, mulVec, Pi.star_apply, hp0, star_one, one_mul, mul_one]
      rw [hsum]
      have hrow (p : Fin d × Fin d) :
          ∑ q : Fin d × Fin d, V0 p q =
          if p.1 = p.2 then V0 p p else V0 p p + V0 p (p.2, p.1) := by
        by_cases hdiag : p.1 = p.2
        · rw [Finset.sum_eq_single p]
          · simp [hdiag]
          · intro q _ hq
            have hfl : ¬(p.1 = q.2 ∧ p.2 = q.1) := fun ⟨a, b⟩ =>
              hq (Prod.ext (by rw [← b, hdiag]) (by rw [← a, ← hdiag]))
            simp [V0, twirlV, Ne.symm hq, hfl]
          · intro hc; exact absurd (Finset.mem_univ p) hc
        · let p' : Fin d × Fin d := (p.2, p.1)
          have hne : p ≠ p' := fun h => hdiag (congrArg Prod.fst h)
          rw [← Finset.sum_subset (Finset.subset_univ ({p, p'} : Finset _))]
          · rw [Finset.sum_pair hne]; simp [hdiag, p']
          · intro q _ hq
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
            have hfl : ¬(p.1 = q.2 ∧ p.2 = q.1) := fun ⟨a, b⟩ => hq.2 (Prod.ext b.symm a.symm)
            simp [V0, twirlV, Ne.symm hq.1, hfl]
      simp_rw [hrow, Complex.re_sum]
      have h1 : (∑ p : Fin d × Fin d, (if p.1 = p.2 then V0 p p else V0 p p + V0 p (p.2, p.1)).re) =
          (∑ i : Fin d, ∑ j : Fin d, (H i j).re) +
          (∑ p : Fin d × Fin d, if p.1 = p.2 then (0 : ℝ) else (V0 p p).re) := by
        simp only [Fintype.sum_prod_type]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst hij; simp [H]
        · simp [H, hij, Complex.add_re]; ring
      have hH1 : (star ones ⬝ᵥ H.mulVec ones).re = ∑ i : Fin d, ∑ j : Fin d, (H i j).re := by
        simp [ones, dotProduct, mulVec, Complex.re_sum]
      have hoff : ∑ p : Fin d × Fin d, (if p.1 = p.2 then (0 : ℝ) else (V0 p p).re) =
          (d : ℝ) * c + b := by
        have hdiag_sum : ∑ p : Fin d × Fin d, (V0 p p).re =
            (∑ i : Fin d, (H i i).re) +
            ∑ p : Fin d × Fin d, if p.1 = p.2 then (0 : ℝ) else (V0 p p).re := by
          simp only [Fintype.sum_prod_type, H, ↓reduceIte]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have : ∑ j : Fin d, (V0 (i, j) (i, j)).re =
              (V0 (i, i) (i, i)).re + ∑ j : Fin d, if i = j then (0 : ℝ) else (V0 (i, j) (i, j)).re := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
            congr 1
            have h0 : (if i = i then (0 : ℝ) else (V0 (i, i) (i, i)).re) = 0 := by simp
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h0, zero_add]
            refine Finset.sum_congr rfl fun j hj => by
              have hne : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
              simp [hne]
          exact this
        have htr_re : ∑ p : Fin d × Fin d, (V0 p p).re = 1 := by
          simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using hV0_tr_re
        have hH_re : ∑ i : Fin d, (H i i).re = H.trace.re := by
          simp [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
        linarith
      rw [h1, ← hH1, hoff]; dsimp only [t]; ring
    obtain ⟨_, hph, _⟩ := bp_trace_cyclicR_ge hd hV0_bp
    have hnn := hV0_bp.2 (phaseVec (fun _ => (0 : Fin 5))) (phaseVec (fun _ => (0 : Fin 5)))
    have hle := hph (fun _ => (0 : Fin 5))
    rw [hV0_u] at hle
    exact ⟨by rwa [← hprod_eq], by rwa [← hprod_eq]⟩
  -- Evaluate `(V0 * cyclicY d).trace.re = t - d c / 2 + b + α < 0`, giving `c > 2 α / d > 1 / d^2`.
  have htrV0Y : (V0 * cyclicY d).trace.re = t - (d : ℝ) * c / 2 + b + cyclicAlpha d := by
    have hF : (V0 * flipOp d).trace.re = (star ones ⬝ᵥ H.mulVec ones).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, flipOp, Fintype.sum_prod_type,
        Complex.re_sum, ones, dotProduct, mulVec, Pi.star_apply, star_one, one_mul, mul_one]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst hij; simp [H]
          · simp [H, hij]
        · intro l _ hl; simp [hl]
        · intro hc; exact absurd (Finset.mem_univ i) hc
      · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [hk]
      · intro hc; exact absurd (Finset.mem_univ j) hc
    have hC : (V0 * cyclicShiftProj d).trace.re = (d : ℝ) * c := by
      rw [← hc_sum]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cyclicShiftProj,
        Fintype.sum_prod_type, Complex.re_sum, ci]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (next i)]
      · rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single (next i)]
          · simp [next]
          · intro l _ hl; simp [hl]
          · intro hc; exact absurd (Finset.mem_univ _) hc
        · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [hk]
        · intro hc; exact absurd (Finset.mem_univ i) hc
      · intro j _ hj; refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
          by_cases h : (k, l) = (i, j) ∧ l.val = (k.val + 1) % d
          · have h1 : k = i := congrArg Prod.fst h.1
            have h2 : l = j := congrArg Prod.snd h.1
            subst h1; subst h2
            exact absurd (Fin.ext h.2) hj
          · rw [ite_eq_right_iff.mpr fun h' => absurd h' h, mul_zero, Complex.zero_re]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    have hB : (V0 * cyclicOtherProj d).trace.re = b := by
      simp only [b, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cyclicOtherProj, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p]
      · by_cases hB : p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d <;> simp [hB]
      · intro q _ hq; simp [hq]
      · intro hc; exact absurd (Finset.mem_univ p) hc
    dsimp only [cyclicY]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hF, hC, hB, hV0_tr_re, mul_one]
    dsimp only [t]; ring
  have hc_gt_2alpha : 2 * cyclicAlpha d / (d : ℝ) < c := by
    have h1 : (d : ℝ) * c / 2 > cyclicAlpha d := by linarith [htrV0Y, hV0_Y_neg, ht_bounds.1, hb_bounds.1]
    rw [div_lt_iff₀ hd_pos]; linarith
  have hc_gt_inv_d2 : 1 / (d : ℝ) ^ 2 < c := by
    have hη_lt : cyclicEta d < 1 := by
      dsimp only [cyclicEta]
      rw [div_lt_one (by positivity)]
      have : (27 : ℝ) ≤ (d : ℝ) ^ 3 := by nlinarith [sq_nonneg (d : ℝ)]
      linarith
    have hα_lb : 1 / (d : ℝ) ^ 2 < 2 * cyclicAlpha d / (d : ℝ) := by
      dsimp only [cyclicAlpha]
      have hden : 0 < (d : ℝ) - 1 + cyclicEta d := by linarith [cyclicEta_pos hd]
      have h1 : 2 * (1 / (2 * ((d : ℝ) - 1 + cyclicEta d))) / (d : ℝ) =
          1 / ((d : ℝ) * ((d : ℝ) - 1 + cyclicEta d)) := by field_simp
      rw [h1, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hc_pos : 0 < c := lt_trans (by positivity) hc_gt_inv_d2
  have h10_eps : 10 * (d : ℝ) ^ 2 * eps < c / 10 := by
    have hpow : 100 * (d : ℝ) ^ 4 < (d : ℝ) ^ 39 := by
      have h1 : (100 : ℝ) < 3 ^ 5 := by norm_num
      have h2 : (3 : ℝ) ^ 5 ≤ (d : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hd3 5
      have h3 : (d : ℝ) ^ 9 ≤ (d : ℝ) ^ 39 := pow_le_pow_right₀ (by linarith) (by omega)
      have h4 : (d : ℝ) ^ 5 * (d : ℝ) ^ 4 = (d : ℝ) ^ 9 := by ring
      nlinarith
    have hle : 10 * (d : ℝ) ^ 2 * eps ≤ 10 * (d : ℝ) ^ 2 * ((d : ℝ) ^ 39)⁻¹ :=
      mul_le_mul_of_nonneg_left heps39 (by positivity)
    have hlt : 10 * (d : ℝ) ^ 2 * ((d : ℝ) ^ 39)⁻¹ < (1 / (d : ℝ) ^ 2) / 10 := by
      rw [show (1 / (d : ℝ) ^ 2) / 10 = 1 / (10 * (d : ℝ) ^ 2) by ring,
        ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  -- Step 4.2: tangential bounds on `V0` at `h = 0` via `twirl_row_bounds`.
  have hrow_bounds (i : Fin d) :
      ‖(H.mulVec ones) i + (ci i : ℂ)‖ ≤ eps + u ∧
      ‖(H.mulVec ones) i + (ci (prev i) : ℂ)‖ ≤ eps + u := by
    have h := twirl_row_bounds hd V hV0_bp hV0_tr_re (by rw [hV0_u]; exact hb_bounds.2) i
    dsimp only at h
    rw [hV0_u] at h
    exact h
  -- Propagate `|ci i - ci (prev i)| ≤ 2 (ε + u)` around the cycle to get `|ci i - c| ≤ 2 d (ε + u)`.
  have hstep_c (i : Fin d) : |ci i - ci (prev i)| ≤ 2 * (eps + u) := by
    obtain ⟨h1, h2⟩ := hrow_bounds i
    have hdiff : ((ci i - ci (prev i) : ℝ) : ℂ) =
        ((H.mulVec ones) i + (ci i : ℂ)) - ((H.mulVec ones) i + (ci (prev i) : ℂ)) := by
      push_cast; ring
    have hnorm : |ci i - ci (prev i)| = ‖((ci i - ci (prev i) : ℝ) : ℂ)‖ :=
      (Complex.norm_real _).symm
    rw [hnorm, hdiff]
    exact (norm_sub_le _ _).trans (by linarith)
  have hdiff_c (i j : Fin d) : |ci i - ci j| ≤ 2 * (d : ℝ) * (eps + u) := by
    have hstep_nat : ∀ k : ℕ, ∀ a : Fin d,
        |ci (⟨(a.val + k) % d, Nat.mod_lt _ (by omega)⟩) - ci a| ≤ (k : ℝ) * (2 * (eps + u)) := by
      intro k
      induction k with
      | zero =>
          intro a
          have : (⟨(a.val + 0) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = a :=
            Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
          rw [this, sub_self, abs_zero, Nat.cast_zero, zero_mul]
      | succ k ih =>
          intro a
          let ak : Fin d := ⟨(a.val + k) % d, Nat.mod_lt _ (by omega)⟩
          let ak1 : Fin d := ⟨(a.val + (k + 1)) % d, Nat.mod_lt _ (by omega)⟩
          have hprev_eq : prev ak1 = ak := Fin.ext (by
            dsimp only [prev, ak1, ak]
            have h1 : ((a.val + (k + 1)) % d + d - 1) % d = ((a.val + k) % d + 1 + d - 1) % d := by
              have hmod : (a.val + (k + 1)) % d = ((a.val + k) % d + 1) % d := by
                rw [show a.val + (k + 1) = (a.val + k) + 1 by omega, Nat.add_mod,
                  Nat.mod_eq_of_lt (show 1 < d by omega)]
              rw [hmod]
              have hr : (a.val + k) % d < d := Nat.mod_lt _ (by omega)
              by_cases hlt : (a.val + k) % d + 1 < d
              · rw [Nat.mod_eq_of_lt hlt]
              · have heq : (a.val + k) % d + 1 = d := by omega
                rw [heq, Nat.mod_self, zero_add, show d + d - 1 = (d - 1) + d by omega,
                  Nat.add_mod_right]
            rw [h1]
            have hr : (a.val + k) % d < d := Nat.mod_lt _ (by omega)
            rw [show (a.val + k) % d + 1 + d - 1 = (a.val + k) % d + d by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hr])
          have hs := hstep_c ak1
          rw [hprev_eq] at hs
          have htri : |ci ak1 - ci a| ≤ |ci ak1 - ci ak| + |ci ak - ci a| := by
            simpa using abs_add_le (ci ak1 - ci ak) (ci ak - ci a)
          have hih := ih a
          push_cast; linarith
    let k : ℕ := (i.val + d - j.val) % d
    have hk_lt : k < d := Nat.mod_lt _ (by omega)
    have hi_eq : (⟨(j.val + k) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = i :=
      Fin.ext (by
        dsimp only [k]
        have hi := i.isLt; have hj := j.isLt
        by_cases hle : j.val ≤ i.val
        · have hk1 : (i.val + d - j.val) % d = i.val - j.val := by
            rw [show i.val + d - j.val = (i.val - j.val) + d by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hk1, show j.val + (i.val - j.val) = i.val by omega, Nat.mod_eq_of_lt hi]
        · have hk1 : (i.val + d - j.val) % d = i.val + d - j.val :=
            Nat.mod_eq_of_lt (by omega)
          rw [hk1, show j.val + (i.val + d - j.val) = i.val + d by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi])
    have h := hstep_nat k j
    rw [hi_eq] at h
    have hk_le : (k : ℝ) ≤ d := by exact_mod_cast hk_lt.le
    have heu : 0 ≤ eps + u := add_nonneg (Real.sqrt_nonneg _) hu0
    nlinarith
  have hci_dev (i : Fin d) : |ci i - c| ≤ 2 * (d : ℝ) * (eps + u) := by
    have havg : ci i - c = (d : ℝ)⁻¹ * ∑ j : Fin d, (ci i - ci j) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hc_sum]
      field_simp [hd_ne]
    rw [havg, abs_mul, abs_inv, abs_of_pos hd_pos]
    calc (d : ℝ)⁻¹ * |∑ j : Fin d, (ci i - ci j)|
        ≤ (d : ℝ)⁻¹ * ∑ j : Fin d, |ci i - ci j| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hd_pos.le)
      _ ≤ (d : ℝ)⁻¹ * ∑ _j : Fin d, (2 * (d : ℝ) * (eps + u)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hdiff_c i j) (inv_nonneg.mpr hd_pos.le)
      _ = 2 * (d : ℝ) * (eps + u) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hd_ne]
  have he_bd (i : Fin d) : ‖(H.mulVec ones) i + (c : ℂ)‖ ≤ ((d : ℝ) ^ 30)⁻¹ := by
    have h1 := (hrow_bounds i).1
    have h2 := hci_dev i
    have hsplit : (H.mulVec ones) i + (c : ℂ) =
        ((H.mulVec ones) i + (ci i : ℂ)) - ((ci i - c : ℝ) : ℂ) := by push_cast; ring
    have htri : ‖(H.mulVec ones) i + (c : ℂ)‖ ≤ (2 * (d : ℝ) + 1) * (eps + u) := by
      rw [hsplit]
      have hns := norm_sub_le ((H.mulVec ones) i + (ci i : ℂ)) ((ci i - c : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at hns
      linarith only [hns, h1, h2]
    have hu_le_eps : u ≤ ((d : ℝ) ^ 39)⁻¹ :=
      hu80.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith only [hd3]) (by omega)))
    have hpow : (2 * (d : ℝ) + 1) * 2 ≤ (d : ℝ) ^ 9 := by
      have hp1 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 9 :=
        pow_le_pow_right₀ (by linarith only [hd3]) (by omega)
      have hp2 : (d : ℝ) ^ 3 = (d : ℝ) * (d : ℝ) * (d : ℝ) := by ring
      nlinarith only [hd3, hp1, hp2]
    have hle2 : (2 * (d : ℝ) + 1) * (eps + u) ≤ (2 * (d : ℝ) + 1) * (2 * ((d : ℝ) ^ 39)⁻¹) := by
      nlinarith only [hd3, heps39, hu_le_eps]
    have hle3 : (2 * (d : ℝ) + 1) * (2 * ((d : ℝ) ^ 39)⁻¹) ≤ ((d : ℝ) ^ 30)⁻¹ := by
      rw [show (2 * (d : ℝ) + 1) * (2 * ((d : ℝ) ^ 39)⁻¹) =
          ((2 * (d : ℝ) + 1) * 2) * ((d : ℝ) ^ 39)⁻¹ by ring]
      calc ((2 * (d : ℝ) + 1) * 2) * ((d : ℝ) ^ 39)⁻¹
          ≤ (d : ℝ) ^ 9 * ((d : ℝ) ^ 39)⁻¹ :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = ((d : ℝ) ^ 30)⁻¹ := by
            rw [show (d : ℝ) ^ 39 = (d : ℝ) ^ 9 * (d : ℝ) ^ 30 by ring, mul_inv,
              ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    linarith only [htri, hle2, hle3]
  -- Step 4.3: Deleted-index lower bound `Re(z^* H z) ≥ -8 d^{-40}` via `deleted_index_H_quad_lb`.
  have hdel (i0 : Fin d) (z : Fin d → ℂ) (hz0 : z i0 = 0) (hz2 : ∀ j : Fin d, ‖z j‖ ≤ 2) :
      -(8 * ((d : ℝ) ^ 40)⁻¹) ≤ (star z ⬝ᵥ H.mulVec z).re :=
    deleted_index_H_quad_lb hd V hV0_bp hV0_tr_re
      (by rw [hV0_u]; exact hb_bounds.2) (by rw [hV0_u]; exact hu_main) i0 z hz0 hz2
  -- Step 4.4: Pin `H i i ≥ c/2` and `‖H i j‖ > 3 c / 4` via `twirl_H_pinning`.
  obtain ⟨hH_diag_lb, hH_off⟩ := twirl_H_pinning hd H hH_herm c b u t
    hc_gt_2alpha hc_gt_inv_d2 htrH rfl hb_bounds ht_bounds hu80 he_bd hdel
  -- Assemble all four outputs of `twirl_block_estimates`.
  refine ⟨hc_gt_inv_d2, h10_eps, fun i => by simpa [H] using hH_diag_lb i, fun i j hij => ?_⟩
  refine ⟨?_, by simpa [H, hij] using hH_off i j hij⟩
  by_cases hc : j.val = (i.val + 1) % d
  · have hj_eq : j = next i := Fin.ext hc
    subst hj_eq
    have hdev := hci_dev i
    have hle : ci i ≤ c + 2 * (d : ℝ) * (eps + u) := by
      linarith only [(le_abs_self (ci i - c)).trans hdev]
    have h2du : 2 * (d : ℝ) * (eps + u) ≤ c := by
      have hu_le : u ≤ eps := by
        have hu1 : u ≤ 1 := hu80.trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hd3])))
        have h2 : u ^ 2 ≤ (d : ℝ) * u := by
          calc u ^ 2 = u * u := sq u
            _ ≤ 1 * u := mul_le_mul_of_nonneg_right hu1 hu0
            _ ≤ (d : ℝ) * u := mul_le_mul_of_nonneg_right (by linarith only [hd3]) hu0
        exact Real.le_sqrt_of_sq_le h2
      have hstep : 2 * (d : ℝ) * (eps + u) ≤ 10 * (d : ℝ) ^ 2 * eps := by
        have heps_nn : 0 ≤ eps := Real.sqrt_nonneg _
        have h4 : 4 * (d : ℝ) ≤ 10 * (d : ℝ) ^ 2 := by
          have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
            calc (d : ℝ) = (d : ℝ) * 1 := (mul_one _).symm
              _ ≤ (d : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_left (by linarith only [hd3]) hd_pos.le
              _ = (d : ℝ) ^ 2 := (sq _).symm
          linarith only [hd_sq, hd3]
        calc 2 * (d : ℝ) * (eps + u)
            ≤ 2 * (d : ℝ) * (eps + eps) := mul_le_mul_of_nonneg_left (by linarith only [hu_le]) (by positivity)
          _ = (4 * (d : ℝ)) * eps := by ring
          _ ≤ (10 * (d : ℝ) ^ 2) * eps := mul_le_mul_of_nonneg_right h4 heps_nn
      linarith only [hstep, h10_eps, hc_pos]
    dsimp only [ci] at hle; linarith only [hle, h2du]
  · obtain ⟨_, _, hB_bd⟩ := bp_trace_cyclicR_ge hd hV0_bp
    have h1 := (hB_bd (i, j) hij hc).2
    rw [hV0_u] at h1
    have hu_le_c : u ≤ 2 * c := by
      have h80 : ((d : ℝ) ^ 80)⁻¹ ≤ 1 / (d : ℝ) ^ 2 := by
        rw [one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith only [hd3]) (by omega))
      linarith only [hu80, h80, hc_gt_inv_d2, hc_pos]
    linarith only [h1, hu_le_c]

/-- Quadratic perturbation bound: `|(star w ⬝ᵥ E.mulVec w).re| ≤ √(∑ |E p q|^2) * ∑ |w p|^2`. -/
private theorem quad_re_abs_le_frob {ι : Type*} [Fintype ι]
    (E : Matrix ι ι ℂ) (w : ι → ℂ) :
    |(star w ⬝ᵥ E.mulVec w).re| ≤
      Real.sqrt (∑ p : ι, ∑ q : ι, Complex.normSq (E p q)) *
        ∑ p : ι, Complex.normSq (w p) := by
  have h1 : |(star w ⬝ᵥ E.mulVec w).re| ≤
      ∑ pq : ι × ι, ‖E pq.1 pq.2‖ * (‖w pq.1‖ * ‖w pq.2‖) := by
    have hexp : star w ⬝ᵥ E.mulVec w =
        ∑ pq : ι × ι, star (w pq.1) * E pq.1 pq.2 * w pq.2 := by
      simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hexp]
    calc |(∑ pq : ι × ι, star (w pq.1) * E pq.1 pq.2 * w pq.2).re|
        ≤ ‖∑ pq : ι × ι, star (w pq.1) * E pq.1 pq.2 * w pq.2‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ pq : ι × ι, ‖star (w pq.1) * E pq.1 pq.2 * w pq.2‖ := norm_sum_le _ _
      _ = ∑ pq : ι × ι, ‖E pq.1 pq.2‖ * (‖w pq.1‖ * ‖w pq.2‖) :=
          Finset.sum_congr rfl fun pq _ => by
            rw [norm_mul, norm_mul, norm_star]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun pq => ‖E pq.1 pq.2‖) (fun pq => ‖w pq.1‖ * ‖w pq.2‖)
  have hE : ∑ pq : ι × ι, ‖E pq.1 pq.2‖ ^ 2 = ∑ p : ι, ∑ q : ι, Complex.normSq (E p q) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Complex.sq_norm _
  have hw : ∑ pq : ι × ι, (‖w pq.1‖ * ‖w pq.2‖) ^ 2 = (∑ p : ι, Complex.normSq (w p)) ^ 2 := by
    rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by
      rw [mul_pow, Complex.sq_norm, Complex.sq_norm]
  rw [hE, hw] at hcs
  have hnn : 0 ≤ Real.sqrt (∑ p : ι, ∑ q : ι, Complex.normSq (E p q)) *
      ∑ p : ι, Complex.normSq (w p) :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun p _ => Complex.normSq_nonneg _)
  have hsq : |(star w ⬝ᵥ E.mulVec w).re| ^ 2 ≤
      (Real.sqrt (∑ p : ι, ∑ q : ι, Complex.normSq (E p q)) *
        ∑ p : ι, Complex.normSq (w p)) ^ 2 := by
    have hE_nn : 0 ≤ ∑ p : ι, ∑ q : ι, Complex.normSq (E p q) :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _
    rw [mul_pow, Real.sq_sqrt hE_nn]
    exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans hcs
  nlinarith [abs_nonneg (star w ⬝ᵥ E.mulVec w).re]

/-- Exact cardinality of strict upper pairs `{(i, j) : Fin d × Fin d | i < j}` is `d * (d - 1) / 2`. -/
private theorem card_upper_pairs (d : ℕ) :
    ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2)).card =
      d * (d - 1) / 2 := by
  let U := (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2)
  let L := (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.2 < p.1)
  let D := (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 = p.2)
  have hUL : U.card = L.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => by simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (fun p1 _ p2 _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq => ⟨(q.2, q.1), by
        simp only [U, L, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq,
        Prod.ext rfl rfl⟩)
  have hD : D.card = d := by
    have hbij : D = Finset.univ.image (fun i : Fin d => (i, i)) := by
      ext ⟨i, j⟩
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; subst h; exact ⟨i, rfl⟩
      · rintro ⟨k, h⟩; exact (congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
    simp
  have hdisj1 : Disjoint U L := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
  have hdisj2 : Disjoint (U ∪ L) D := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [U, L, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h | h <;> exact (ne_of_lt h) (by first | exact h2 | exact h2.symm)
  have hunion : (U ∪ L) ∪ D = Finset.univ := by
    ext ⟨i, j⟩
    simp only [U, L, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have htot : U.card + L.card + D.card = d * d := by
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
    exact this
  have hdd : d * (d - 1) + d = d * d := by
    cases d with
    | zero => simp
    | succ n => simp [Nat.mul_succ]
  have heven : ∃ m : ℕ, d * (d - 1) = 2 * m := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨k * (2 * k - 1), ?_⟩
      rw [show k + k = 2 * k by omega]
      ring
    · refine ⟨k * (2 * k + 1), ?_⟩
      rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring
  obtain ⟨m, hm⟩ := heven
  rw [hm] at hdd ⊢
  rw [Nat.mul_div_right m (by omega)]
  change U.card = m
  rw [← hdd, ← hUL, hD] at htot
  omega

private def pairLo {d : ℕ} (p : Fin d × Fin d) : Fin d × Fin d :=
  if p.2.val = (p.1.val + 1) % d then (p.2, p.1) else (p.1, p.2)

private def pairHi {d : ℕ} (p : Fin d × Fin d) : Fin d × Fin d :=
  if p.2.val = (p.1.val + 1) % d then (p.1, p.2) else (p.2, p.1)

private noncomputable def pairPhi {d : ℕ}
    (V0 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (p : Fin d × Fin d) : ℂ :=
  -(star (V0 (pairLo p) (pairHi p))) / ((‖V0 (pairLo p) (pairHi p)‖ : ℝ) : ℂ)

private noncomputable def pairVNeg {d : ℕ}
    (V0 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (p : Fin d × Fin d) :
    Fin d × Fin d → ℂ := fun q =>
  if q = pairLo p then 1 else if q = pairHi p then ((1 / 3 : ℝ) : ℂ) * pairPhi V0 p else 0

private noncomputable def pairVPos {d : ℕ}
    (V0 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (p : Fin d × Fin d) :
    Fin d × Fin d → ℂ := fun q =>
  if q = pairLo p then -(((1 / 3 : ℝ) : ℂ) * star (pairPhi V0 p)) else if q = pairHi p then 1 else 0

private lemma pairLo_hi_swap {d : ℕ} (p : Fin d × Fin d) :
    (pairHi p).1 = (pairLo p).2 ∧ (pairHi p).2 = (pairLo p).1 := by
  dsimp only [pairLo, pairHi]; split_ifs <;> exact ⟨rfl, rfl⟩

private lemma pairLo_ne_hi {d : ℕ} (p : Fin d × Fin d) (hp : p.1 < p.2) :
    pairLo p ≠ pairHi p := by
  dsimp only [pairLo, pairHi]
  split_ifs
  · intro h; exact (ne_of_lt hp) (congrArg Prod.fst h).symm
  · intro h; exact (ne_of_lt hp) (congrArg Prod.fst h)

private lemma pairLo_B {d : ℕ} (hd : 3 ≤ d) (p : Fin d × Fin d) (hp : p.1 < p.2) :
    (pairLo p).1 ≠ (pairLo p).2 ∧ (pairLo p).2.val ≠ ((pairLo p).1.val + 1) % d := by
  by_cases hc : p.2.val = (p.1.val + 1) % d
  · have hnc : p.1.val ≠ (p.2.val + 1) % d := fun h => not_both_cyclic_shift hd p.1 p.2 hc h
    have hlo_eq : pairLo p = (p.2, p.1) := by dsimp only [pairLo]; simp [hc]
    rw [hlo_eq]
    exact ⟨(ne_of_lt hp).symm, hnc⟩
  · have hlo_eq : pairLo p = (p.1, p.2) := by dsimp only [pairLo]; simp [hc]
    rw [hlo_eq]
    exact ⟨ne_of_lt hp, hc⟩

private lemma pair_mem_iff {d : ℕ} (p q : Fin d × Fin d) :
    (q = pairLo p ∨ q = pairHi p) ↔ (q = p ∨ q = (p.2, p.1)) := by
  dsimp only [pairLo, pairHi]; split_ifs <;> tauto

private lemma pairBlocksDisj {d : ℕ} (p1 p2 : Fin d × Fin d) (h1 : p1.1 < p1.2)
    (h2 : p2.1 < p2.2) (hne : p1 ≠ p2) (q : Fin d × Fin d) :
    ¬((q = pairLo p1 ∨ q = pairHi p1) ∧ (q = pairLo p2 ∨ q = pairHi p2)) := by
  rw [pair_mem_iff p1 q, pair_mem_iff p2 q]
  rintro ⟨hq1 | hq1, hq2 | hq2⟩
  · exact hne (hq1.symm.trans hq2)
  · have h := hq1.symm.trans hq2
    have h1' : p1.1 = p2.2 := congrArg Prod.fst h
    have h2' : p1.2 = p2.1 := congrArg Prod.snd h
    exact lt_asymm h1 (by rw [h1', h2']; exact h2)
  · have h := hq1.symm.trans hq2
    have h1' : p1.2 = p2.1 := congrArg Prod.fst h
    have h2' : p1.1 = p2.2 := congrArg Prod.snd h
    exact lt_asymm h1 (by rw [h2', h1']; exact h2)
  · have h := hq1.symm.trans hq2
    exact hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))

private lemma twirl_orth_blocks {d : ℕ} (W : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (p1 p2 : Fin d × Fin d) (h1 : p1.1 < p1.2) (h2 : p2.1 < p2.2) (hne : p1 ≠ p2)
    (x y : Fin d × Fin d → ℂ)
    (hx : ∀ q, q ≠ pairLo p1 → q ≠ pairHi p1 → x q = 0)
    (hy : ∀ q, q ≠ pairLo p2 → q ≠ pairHi p2 → y q = 0) :
    star x ⬝ᵥ (twirlV W).mulVec y = 0 := by
  simp only [dotProduct, mulVec, Pi.star_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases hq1 : q = pairLo p1 ∨ q = pairHi p1
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_)
    by_cases hr2 : r = pairLo p2 ∨ r = pairHi p2
    · have hne_qr : q ≠ r := fun h => pairBlocksDisj p1 p2 h1 h2 hne q ⟨hq1, h ▸ hr2⟩
      have hnsw_qr : ¬(q.1 = r.2 ∧ q.2 = r.1) := fun ⟨a, b⟩ => by
        have hr_sw : (r.2, r.1) = q := Prod.ext a.symm b.symm
        have hr_in : (r.2, r.1) = pairLo p2 ∨ (r.2, r.1) = pairHi p2 := by
          rw [pair_mem_iff p2 _]
          rw [pair_mem_iff p2 r] at hr2
          rcases hr2 with rfl | rfl <;> simp
        exact pairBlocksDisj p1 p2 h1 h2 hne q ⟨hq1, hr_sw ▸ hr_in⟩
      simp [twirlV, hne_qr, hnsw_qr]
    · push Not at hr2; rw [hy r hr2.1 hr2.2, mul_zero]
  · push Not at hq1; rw [hx q hq1.1 hq1.2, star_zero, zero_mul]

private lemma pairVNeg_eq_zero {d : ℕ} (V0 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (p q : Fin d × Fin d) (h1 : q ≠ pairLo p) (h2 : q ≠ pairHi p) :
    pairVNeg V0 p q = 0 := by
  simp only [pairVNeg, h1, h2, ↓reduceIte]

private lemma pairVPos_eq_zero {d : ℕ} (V0 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (p q : Fin d × Fin d) (h1 : q ≠ pairLo p) (h2 : q ≠ pairHi p) :
    pairVPos V0 p q = 0 := by
  simp only [pairVPos, h1, h2, ↓reduceIte]

private lemma pairVPos_norm_sq {d : ℕ} (V0 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (p : Fin d × Fin d) (hp : p.1 < p.2)
    (hphi_unit : star (pairPhi V0 p) * pairPhi V0 p = 1) :
    star (pairVPos V0 p) ⬝ᵥ pairVPos V0 p = ((10 / 9 : ℝ) : ℂ) := by
  have hne := pairLo_ne_hi p hp
  have h1 : ∀ q ∉ ({pairLo p, pairHi p} : Finset (Fin d × Fin d)),
      star (pairVPos V0 p q) * pairVPos V0 p q = 0 := by
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    rw [pairVPos_eq_zero V0 p q hq.1 hq.2, star_zero, zero_mul]
  dsimp only [dotProduct, Pi.star_apply]
  rw [← Finset.sum_subset (Finset.subset_univ ({pairLo p, pairHi p} : Finset _)) (fun q _ hq => h1 q hq),
    Finset.sum_pair hne]
  simp only [pairVPos, ↓reduceIte, hne.symm, star_one, one_mul, star_neg, star_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  calc -(pairPhi V0 p * ((1 / 3 : ℝ) : ℂ)) * -(((1 / 3 : ℝ) : ℂ) * (starRingEnd ℂ) (pairPhi V0 p)) + 1
      = (((1 / 3 : ℝ) : ℂ) * ((1 / 3 : ℝ) : ℂ)) * (star (pairPhi V0 p) * pairPhi V0 p) + 1 := by
          simp only [Complex.star_def]; ring
    _ = ((10 / 9 : ℝ) : ℂ) := by rw [hphi_unit, mul_one]; push_cast; ring

/-- Positive-complement spectral lower bound `Re ⟨vP, W vP⟩ ≥ (c/10) ‖vP‖^2` for `vP = v - vN`. -/
private theorem twirl_pos_complement_lb {d : ℕ} (hd : 3 ≤ d)
    (W : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hV0_herm : (twirlV W).IsHermitian)
    (c : ℝ) (hc_pos : 0 < c)
    (hdiag_lb : ∀ i : Fin d, c / 2 ≤ (twirlV W (i, i) (i, i)).re)
    (hphi_unit : ∀ p : Fin d × Fin d, p.1 < p.2 →
      star (pairPhi (twirlV W) p) * pairPhi (twirlV W) p = 1)
    (hpos_block : ∀ p : Fin d × Fin d, p.1 < p.2 →
      (c / 5) * (10 / 9 : ℝ) ≤
        (star (pairVPos (twirlV W) p) ⬝ᵥ (twirlV W).mulVec (pairVPos (twirlV W) p)).re)
    (hfrob_le : Real.sqrt (∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
      Complex.normSq ((W - twirlV W) p q)) ≤ c / 10)
    (eU : Fin (d * (d - 1) / 2) ≃
      {p : Fin d × Fin d // p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2)})
    (v : Fin d × Fin d → ℂ) :
    let V0 := twirlV W
    let f : Fin (d * (d - 1) / 2) → (Fin d × Fin d → ℂ) := fun k => pairVNeg V0 (eU k).1
    let vN : Fin d × Fin d → ℂ := ∑ k, (((9 / 10 : ℝ) : ℂ) * (star (f k) ⬝ᵥ v)) • f k
    let vP : Fin d × Fin d → ℂ := v - vN
    (c / 10) * ∑ q : Fin d × Fin d, Complex.normSq (vP q) ≤ (star vP ⬝ᵥ W.mulVec vP).re := by
  intro V0 f vN vP
  have hmem_lt (k : Fin (d * (d - 1) / 2)) : (eU k).1.1 < (eU k).1.2 :=
    (Finset.mem_filter.mp (eU k).2).2
  have hV0_im (p : Fin d × Fin d) : (V0 p p).im = 0 := by
    have h := congrFun (congrFun hV0_herm.eq p) p
    simp only [conjTranspose_apply, Complex.star_def] at h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him; linarith
  have hV0_real (p : Fin d × Fin d) : V0 p p = ((V0 p p).re : ℂ) :=
    Complex.ext rfl (hV0_im p)
  have hvN_diag (i : Fin d) : vN (i, i) = 0 := by
    dsimp only [vN]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hlt := hmem_lt k
    have h1 : (i, i) ≠ pairLo (eU k).1 := fun h => (pairLo_B hd _ hlt).1 (by rw [← h])
    have h2 : (i, i) ≠ pairHi (eU k).1 := fun h => by
      have hsw := pairLo_hi_swap (eU k).1
      have : (pairHi (eU k).1).1 = (pairHi (eU k).1).2 := by rw [← h]
      rw [hsw.1, hsw.2] at this
      exact (pairLo_B hd _ hlt).1 this.symm
    rw [show f k (i, i) = pairVNeg V0 (eU k).1 (i, i) from rfl,
      pairVNeg_eq_zero V0 _ _ h1 h2, mul_zero]
  have hvP_block (k : Fin (d * (d - 1) / 2)) :
      let p := (eU k).1
      let cP : ℂ := ((9 / 10 : ℝ) : ℂ) * (star (pairVPos V0 p) ⬝ᵥ v)
      vP (pairLo p) = cP * pairVPos V0 p (pairLo p) ∧
      vP (pairHi p) = cP * pairVPos V0 p (pairHi p) := by
    intro p cP
    have hlt := hmem_lt k
    have hne := pairLo_ne_hi p hlt
    have hvN_at (q : Fin d × Fin d) (hq : q = pairLo p ∨ q = pairHi p) :
        vN q = (((9 / 10 : ℝ) : ℂ) * (star (f k) ⬝ᵥ v)) * f k q := by
      dsimp only [vN]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · intro j _ hj
        have hpne : (eU j).1 ≠ p := fun h => hj (eU.injective (Subtype.ext h))
        have hnot : ¬(q = pairLo (eU j).1 ∨ q = pairHi (eU j).1) := fun h2 =>
          pairBlocksDisj (eU j).1 p (hmem_lt j) hlt hpne q ⟨h2, hq⟩
        push Not at hnot
        rw [show f j q = pairVNeg V0 (eU j).1 q from rfl,
          pairVNeg_eq_zero V0 _ _ hnot.1 hnot.2, mul_zero]
      · intro hc; exact absurd (Finset.mem_univ k) hc
    have hfk : f k = pairVNeg V0 p := rfl
    have hf_dot : star (f k) ⬝ᵥ v =
        v (pairLo p) + ((1 / 3 : ℝ) : ℂ) * star (pairPhi V0 p) * v (pairHi p) := by
      rw [hfk]
      have hsupp : ∀ q ∉ ({pairLo p, pairHi p} : Finset (Fin d × Fin d)),
          star (pairVNeg V0 p q) * v q = 0 := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        rw [pairVNeg_eq_zero V0 p q hq.1 hq.2, star_zero, zero_mul]
      dsimp only [dotProduct, Pi.star_apply]
      rw [← Finset.sum_subset (Finset.subset_univ ({pairLo p, pairHi p} : Finset _))
        (fun q _ hq => hsupp q hq), Finset.sum_pair hne]
      simp only [pairVNeg, ↓reduceIte, hne.symm, star_one, one_mul, star_mul, Complex.star_def,
        Complex.conj_ofReal]
      ring
    have hpos_dot : star (pairVPos V0 p) ⬝ᵥ v =
        -(((1 / 3 : ℝ) : ℂ) * pairPhi V0 p) * v (pairLo p) + v (pairHi p) := by
      have hsupp : ∀ q ∉ ({pairLo p, pairHi p} : Finset (Fin d × Fin d)),
          star (pairVPos V0 p q) * v q = 0 := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        rw [pairVPos_eq_zero V0 p q hq.1 hq.2, star_zero, zero_mul]
      dsimp only [dotProduct, Pi.star_apply]
      rw [← Finset.sum_subset (Finset.subset_univ ({pairLo p, pairHi p} : Finset _))
        (fun q _ hq => hsupp q hq), Finset.sum_pair hne]
      simp only [pairVPos, ↓reduceIte, hne.symm, star_one, one_mul, star_neg, star_mul,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      ring
    have hu := hphi_unit p hlt
    constructor
    · dsimp only [vP, Pi.sub_apply]
      rw [hvN_at (pairLo p) (Or.inl rfl), hfk]
      dsimp only [cP]
      rw [hf_dot, hpos_dot]
      have h1 : pairVNeg V0 p (pairLo p) = 1 := by simp [pairVNeg]
      have h2 : pairVPos V0 p (pairLo p) = -(((1 / 3 : ℝ) : ℂ) * star (pairPhi V0 p)) := by
        simp [pairVPos]
      rw [h1, h2]
      generalize pairPhi V0 p = φ at hu ⊢
      push_cast
      linear_combination -((1 / 10 : ℂ) * v (pairLo p)) * hu
    · dsimp only [vP, Pi.sub_apply]
      rw [hvN_at (pairHi p) (Or.inr rfl), hfk]
      dsimp only [cP]
      rw [hf_dot, hpos_dot]
      have h1 : pairVNeg V0 p (pairHi p) = ((1 / 3 : ℝ) : ℂ) * pairPhi V0 p := by
        simp [pairVNeg, hne.symm]
      have h2 : pairVPos V0 p (pairHi p) = 1 := by simp [pairVPos, hne.symm]
      rw [h1, h2]
      generalize pairPhi V0 p = φ at hu ⊢
      push_cast
      linear_combination -((1 / 10 : ℂ) * v (pairHi p)) * hu
  let vP_diag : Fin d × Fin d → ℂ := fun q => if q.1 = q.2 then v q else 0
  let cPos : Fin (d * (d - 1) / 2) → ℂ := fun k =>
    ((9 / 10 : ℝ) : ℂ) * (star (pairVPos V0 (eU k).1) ⬝ᵥ v)
  have hvP_eq : vP = vP_diag + ∑ k : Fin (d * (d - 1) / 2), cPos k • pairVPos V0 (eU k).1 := by
    funext ⟨i, j⟩
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have hdiag_vP : vP (i, i) = v (i, i) := by dsimp only [vP]; simp [hvN_diag i]
      rw [hdiag_vP]
      have hsum0 : ∑ k : Fin (d * (d - 1) / 2), cPos k * pairVPos V0 (eU k).1 (i, i) = 0 :=
        Finset.sum_eq_zero fun k _ => by
          have hlt := hmem_lt k
          have h1 : (i, i) ≠ pairLo (eU k).1 := fun h => (pairLo_B hd _ hlt).1 (by rw [← h])
          have h2 : (i, i) ≠ pairHi (eU k).1 := fun h => by
            have hsw := pairLo_hi_swap (eU k).1
            have : (pairHi (eU k).1).1 = (pairHi (eU k).1).2 := by rw [← h]
            rw [hsw.1, hsw.2] at this; exact (pairLo_B hd _ hlt).1 this.symm
          rw [pairVPos_eq_zero V0 _ _ h1 h2, mul_zero]
      simp [vP_diag, hsum0]
    · have hvP_d0 : vP_diag (i, j) = 0 := by simp [vP_diag, hij]
      rw [hvP_d0, zero_add]
      let p0 : Fin d × Fin d := if i < j then (i, j) else (j, i)
      have hp0_mem : p0 ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, p0]
        rcases lt_trichotomy i j with h | h | h
        · simp [h]
        · exact absurd h hij
        · simp [not_lt.mpr h.le, h]
      let k0 : Fin (d * (d - 1) / 2) := eU.symm ⟨p0, hp0_mem⟩
      have hk0_eq : (eU k0).1 = p0 := by simp [k0]
      have hij_in : (i, j) = pairLo p0 ∨ (i, j) = pairHi p0 := by
        rw [pair_mem_iff p0 (i, j)]
        dsimp only [p0]; split_ifs <;> simp
      rw [Finset.sum_eq_single k0]
      · dsimp only [cPos]
        rw [hk0_eq]
        have hblk := hvP_block k0
        dsimp only at hblk
        rw [hk0_eq] at hblk
        rcases hij_in with heq | heq
        · rw [heq]; exact hblk.1
        · rw [heq]; exact hblk.2
      · intro k _ hk
        have hpne : (eU k).1 ≠ p0 := fun h => hk (by
          have : eU k = ⟨p0, hp0_mem⟩ := Subtype.ext h
          rw [← eU.symm_apply_apply k, this])
        have hnot : ¬((i, j) = pairLo (eU k).1 ∨ (i, j) = pairHi (eU k).1) := fun h2 =>
          pairBlocksDisj (eU k).1 p0 (hmem_lt k) (Finset.mem_filter.mp hp0_mem).2 hpne (i, j) ⟨h2, hij_in⟩
        push Not at hnot
        rw [pairVPos_eq_zero V0 _ _ hnot.1 hnot.2, mul_zero]
      · intro hc; exact absurd (Finset.mem_univ k0) hc
  have hP_V0_lb : (c / 5) * ∑ q : Fin d × Fin d, Complex.normSq (vP q) ≤
      (star vP ⬝ᵥ V0.mulVec vP).re := by
    have hdiag_orth_V0 (k : Fin (d * (d - 1) / 2)) :
        star vP_diag ⬝ᵥ V0.mulVec (pairVPos V0 (eU k).1) = 0 ∧
        star (pairVPos V0 (eU k).1) ⬝ᵥ V0.mulVec vP_diag = 0 := by
      have h1 : star vP_diag ⬝ᵥ V0.mulVec (pairVPos V0 (eU k).1) = 0 := by
        simp only [dotProduct, mulVec, Pi.star_apply]
        refine Finset.sum_eq_zero fun q _ => ?_
        by_cases hq : q.1 = q.2
        · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_)
          by_cases hr : r = pairLo (eU k).1 ∨ r = pairHi (eU k).1
          · have hr_ne : r.1 ≠ r.2 := by
              rcases hr with rfl | rfl
              · exact (pairLo_B hd _ (hmem_lt k)).1
              · have hsw := pairLo_hi_swap (eU k).1; rw [hsw.1, hsw.2]
                exact (pairLo_B hd _ (hmem_lt k)).1.symm
            have hne1 : q ≠ r := fun h => hr_ne (h ▸ hq)
            have hne2 : ¬(q.1 = r.2 ∧ q.2 = r.1) := fun ⟨a, b⟩ => hr_ne (b.symm.trans (hq.symm.trans a))
            simp [V0, twirlV, hne1, hne2]
          · push Not at hr; rw [pairVPos_eq_zero V0 _ _ hr.1 hr.2, mul_zero]
        · simp [vP_diag, hq]
      have h2 : star (pairVPos V0 (eU k).1) ⬝ᵥ V0.mulVec vP_diag =
          star (star vP_diag ⬝ᵥ V0.mulVec (pairVPos V0 (eU k).1)) := by
        simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, star_star, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have hh := congrFun (congrFun hV0_herm.eq p) q
        simp only [conjTranspose_apply] at hh
        dsimp only [V0]
        rw [← hh, star_star]; ring
      exact ⟨h1, by rw [h2, h1, star_zero]⟩
    have hvPos_orth (k1 k2 : Fin (d * (d - 1) / 2)) (hne : k1 ≠ k2) :
        star (pairVPos V0 (eU k1).1) ⬝ᵥ pairVPos V0 (eU k2).1 = 0 := by
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      have hpne : (eU k1).1 ≠ (eU k2).1 := fun h => hne (eU.injective (Subtype.ext h))
      by_cases h1 : q = pairLo (eU k1).1 ∨ q = pairHi (eU k1).1
      · have h2 : ¬(q = pairLo (eU k2).1 ∨ q = pairHi (eU k2).1) := fun h2 =>
          pairBlocksDisj _ _ (hmem_lt k1) (hmem_lt k2) hpne q ⟨h1, h2⟩
        push Not at h2; rw [pairVPos_eq_zero V0 _ _ h2.1 h2.2, mul_zero]
      · push Not at h1; rw [pairVPos_eq_zero V0 _ _ h1.1 h1.2, star_zero, zero_mul]
    have hdiag_V0 : (star vP_diag ⬝ᵥ V0.mulVec vP_diag).re =
        ∑ i : Fin d, (V0 (i, i) (i, i)).re * Complex.normSq (v (i, i)) := by
      simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [vP_diag, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte]
            conv_lhs => rw [hV0_real (i, i)]
            have : star (v (i, i)) * (((V0 (i, i) (i, i)).re : ℝ) : ℂ) * v (i, i) =
                (((V0 (i, i) (i, i)).re * Complex.normSq (v (i, i)) : ℝ) : ℂ) := by
              rw [Complex.ofReal_mul, ← conj_mul_eq_normSq]; simp only [Complex.star_def]; ring
            rw [← mul_assoc, this, Complex.ofReal_re]
          · intro l _ hl; simp [Ne.symm hl]
          · intro hc; exact absurd (Finset.mem_univ i) hc
        · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by
            by_cases hkl : k = l
            · subst hkl; simp [V0, twirlV, Ne.symm hk]
            · simp [hkl]
        · intro hc; exact absurd (Finset.mem_univ i) hc
      · intro j _ hj; simp [vP_diag, Ne.symm hj]
      · intro hc; exact absurd (Finset.mem_univ i) hc
    have hdiag_norm : ∑ q : Fin d × Fin d, Complex.normSq (vP_diag q) =
        ∑ i : Fin d, Complex.normSq (v (i, i)) := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [vP_diag]
      · intro j _ hj; simp [vP_diag, Ne.symm hj]
      · intro hc; exact absurd (Finset.mem_univ i) hc
    have hvP_quad : (star vP ⬝ᵥ V0.mulVec vP).re =
        (star vP_diag ⬝ᵥ V0.mulVec vP_diag).re +
        ∑ k : Fin (d * (d - 1) / 2),
          Complex.normSq (cPos k) *
            (star (pairVPos V0 (eU k).1) ⬝ᵥ V0.mulVec (pairVPos V0 (eU k).1)).re := by
      rw [hvP_eq, Matrix.mulVec_add, star_add, add_dotProduct, dotProduct_add, dotProduct_add]
      have hcross1 : star vP_diag ⬝ᵥ V0.mulVec (∑ k, cPos k • pairVPos V0 (eU k).1) = 0 := by
        rw [Matrix.mulVec_sum, dotProduct_sum]
        exact Finset.sum_eq_zero fun k _ => by
          rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, (hdiag_orth_V0 k).1, mul_zero]
      have hcross2 : star (∑ k, cPos k • pairVPos V0 (eU k).1) ⬝ᵥ V0.mulVec vP_diag = 0 := by
        rw [star_sum, sum_dotProduct]
        exact Finset.sum_eq_zero fun k _ => by
          rw [star_smul, smul_dotProduct, smul_eq_mul, (hdiag_orth_V0 k).2, mul_zero]
      have htail : (star (∑ k, cPos k • pairVPos V0 (eU k).1) ⬝ᵥ
          V0.mulVec (∑ k, cPos k • pairVPos V0 (eU k).1)).re =
          ∑ k, Complex.normSq (cPos k) *
            (star (pairVPos V0 (eU k).1) ⬝ᵥ V0.mulVec (pairVPos V0 (eU k).1)).re := by
        rw [Matrix.mulVec_sum, star_sum, sum_dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dotProduct_sum, Finset.sum_eq_single k]
        · rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
            smul_eq_mul, ← mul_assoc, Complex.star_def, conj_mul_eq_normSq, Complex.re_ofReal_mul]
        · intro j _ hj
          have hpne : (eU k).1 ≠ (eU j).1 := fun h => hj (eU.injective (Subtype.ext h)).symm
          have horth := twirl_orth_blocks W _ _ (hmem_lt k) (hmem_lt j) hpne
            (pairVPos V0 (eU k).1) (pairVPos V0 (eU j).1)
            (pairVPos_eq_zero V0 _) (pairVPos_eq_zero V0 _)
          rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
            smul_eq_mul, horth, mul_zero, mul_zero]
        · intro hc; exact absurd (Finset.mem_univ k) hc
      rw [hcross1, hcross2, add_zero, zero_add, Complex.add_re, htail]
    have hvP_norm : ∑ q : Fin d × Fin d, Complex.normSq (vP q) =
        (∑ i : Fin d, Complex.normSq (v (i, i))) +
        ∑ k : Fin (d * (d - 1) / 2), Complex.normSq (cPos k) * (10 / 9 : ℝ) := by
      have hdot : (star vP ⬝ᵥ vP).re = ∑ q : Fin d × Fin d, Complex.normSq (vP q) := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
          conj_mul_eq_normSq, Complex.ofReal_re]
      rw [← hdot, hvP_eq, star_add, add_dotProduct, dotProduct_add, dotProduct_add]
      have horth1 : star vP_diag ⬝ᵥ (∑ k, cPos k • pairVPos V0 (eU k).1) = 0 := by
        rw [dotProduct_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [dotProduct_smul, smul_eq_mul]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q _ => ?_)
        by_cases hq : q.1 = q.2
        · have hlt := hmem_lt k
          have h1 : q ≠ pairLo (eU k).1 := fun h => (pairLo_B hd _ hlt).1 (by rw [← h]; exact hq)
          have h2 : q ≠ pairHi (eU k).1 := fun h => by
            have hsw := pairLo_hi_swap (eU k).1
            have : (pairHi (eU k).1).1 = (pairHi (eU k).1).2 := by rw [← h]; exact hq
            rw [hsw.1, hsw.2] at this; exact (pairLo_B hd _ hlt).1 this.symm
          rw [pairVPos_eq_zero V0 _ _ h1 h2, mul_zero]
        · simp [vP_diag, hq]
      have horth2 : star (∑ k, cPos k • pairVPos V0 (eU k).1) ⬝ᵥ vP_diag = 0 := by
        have : star (∑ k, cPos k • pairVPos V0 (eU k).1) ⬝ᵥ vP_diag =
            star (star vP_diag ⬝ᵥ (∑ k, cPos k • pairVPos V0 (eU k).1)) := by
          simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
        rw [this, horth1, star_zero]
      have htail : (star (∑ k, cPos k • pairVPos V0 (eU k).1) ⬝ᵥ
          (∑ k, cPos k • pairVPos V0 (eU k).1)).re =
          ∑ k, Complex.normSq (cPos k) * (10 / 9 : ℝ) := by
        rw [star_sum, sum_dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dotProduct_sum, Finset.sum_eq_single k]
        · rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            pairVPos_norm_sq V0 _ (hmem_lt k) (hphi_unit _ (hmem_lt k)),
            ← mul_assoc, Complex.star_def, conj_mul_eq_normSq,
            ← Complex.ofReal_mul, Complex.ofReal_re]
        · intro j _ hj
          rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            hvPos_orth k j (Ne.symm hj), mul_zero, mul_zero]
        · intro hc; exact absurd (Finset.mem_univ k) hc
      have hdn : (star vP_diag ⬝ᵥ vP_diag).re = ∑ i : Fin d, Complex.normSq (v (i, i)) := by
        rw [← hdiag_norm]
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
          conj_mul_eq_normSq, Complex.ofReal_re]
      rw [horth1, horth2, add_zero, zero_add, Complex.add_re, hdn, htail]
    rw [hvP_quad, hdiag_V0, hvP_norm, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum fun i _ => ?_
      have hd_lb := hdiag_lb i
      have hnn := Complex.normSq_nonneg (v (i, i))
      nlinarith
    · refine Finset.sum_le_sum fun k _ => ?_
      have hblk := hpos_block (eU k).1 (hmem_lt k)
      have hnn := Complex.normSq_nonneg (cPos k)
      nlinarith
  have hE_bd := quad_re_abs_le_frob (W - V0) vP
  have hsplit : (star vP ⬝ᵥ W.mulVec vP).re =
      (star vP ⬝ᵥ V0.mulVec vP).re + (star vP ⬝ᵥ (W - V0).mulVec vP).re := by
    have : W = V0 + (W - V0) := by abel
    conv_lhs => rw [this]
    rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  have hwnn : 0 ≤ ∑ q : Fin d × Fin d, Complex.normSq (vP q) :=
    Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _
  have hE_ge : -((c / 10) * ∑ q : Fin d × Fin d, Complex.normSq (vP q)) ≤
      (star vP ⬝ᵥ (W - V0).mulVec vP).re := by
    have h1 := (neg_le_abs _).trans hE_bd
    nlinarith [hfrob_le]
  linarith

/-- Every product-positive witness `V` detecting `ρ_d` is invertible and strictly negative definite
on an explicit `d(d-1)/2`-dimensional subspace (`PROOF_v143.md §4`). -/
theorem detect_witness_invertible_and_neg_subspace {d : ℕ} (hd : 3 ≤ d)
    (V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hV : IsProductPositive V)
    (hneg : (V * cyclicObstructionState d).trace.re < 0) :
    (∀ v : Fin d × Fin d → ℂ, v ≠ 0 → V.mulVec v ≠ 0) ∧
    ∃ f : Fin (d * (d - 1) / 2) → (Fin d × Fin d → ℂ),
      LinearIndependent ℂ f ∧
      ∀ c : Fin (d * (d - 1) / 2) → ℂ, c ≠ 0 →
        (star (∑ i, c i • f i) ⬝ᵥ V.mulVec (∑ i, c i • f i)).re < 0 := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  -- Step 1: Prove `0 < V.trace.re` and normalize `W = (V.trace.re)⁻¹ • V`.
  have hVtr_nn : 0 ≤ V.trace.re := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun p _ => ?_
    let ea : Fin d → ℂ := fun i => if i = p.1 then 1 else 0
    let eb : Fin d → ℂ := fun j => if j = p.2 then 1 else 0
    have hq := hV.2 ea eb
    have heq : star (fun q : Fin d × Fin d => ea q.1 * eb q.2) ⬝ᵥ
        V.mulVec (fun q => ea q.1 * eb q.2) = V p p := by
      simp only [dotProduct, mulVec, Pi.star_apply, ea, eb]
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, mul_one, star_one, one_mul]
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hq
          by_cases h1 : q.1 = p.1
          · have h2 : q.2 ≠ p.2 := fun h2 => hq (Prod.ext h1 h2)
            simp [h1, h2]
          · simp [h1]
        · intro hc; exact absurd (Finset.mem_univ p) hc
      · intro q _ hq
        by_cases h1 : q.1 = p.1
        · have h2 : q.2 ≠ p.2 := fun h2 => hq (Prod.ext h1 h2)
          simp [h1, h2]
        · simp [h1]
      · intro hc; exact absurd (Finset.mem_univ p) hc
    rwa [heq] at hq
  have hVtr_pos : 0 < V.trace.re := by
    refine lt_of_le_of_ne hVtr_nn ?_
    intro h0
    have hfrob := bp_frobenius_sq_le_trace_sq V hV
    rw [← h0, sq, mul_zero] at hfrob
    have hV_sq := hermitian_sq_trace_re hV.1
    rw [hV_sq] at hfrob
    have hV0 : V = 0 := by
      ext p q
      have hle : Complex.normSq (V p q) ≤ ∑ r : Fin d × Fin d, ∑ s : Fin d × Fin d, Complex.normSq (V r s) := by
        have h1 : Complex.normSq (V p q) ≤ ∑ s : Fin d × Fin d, Complex.normSq (V p s) :=
          Finset.single_le_sum (fun s _ => Complex.normSq_nonneg _) (Finset.mem_univ q)
        have h2 : ∑ s : Fin d × Fin d, Complex.normSq (V p s) ≤
            ∑ r : Fin d × Fin d, ∑ s : Fin d × Fin d, Complex.normSq (V r s) :=
          Finset.single_le_sum
            (fun r _ => Finset.sum_nonneg fun s _ => Complex.normSq_nonneg _) (Finset.mem_univ p)
        linarith
      have hns : Complex.normSq (V p q) = 0 := le_antisymm (by linarith) (Complex.normSq_nonneg _)
      exact Complex.normSq_eq_zero.mp hns
    rw [hV0, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re] at hneg
    exact lt_irrefl 0 hneg
  let tV : ℝ := V.trace.re
  let W : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := ((tV⁻¹ : ℝ) : ℂ) • V
  have hW_bp : IsProductPositive W := by
    refine ⟨?_, fun a b => ?_⟩
    · dsimp only [W]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hV.1.eq]
      simp
    · dsimp only [W]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      exact mul_nonneg (inv_nonneg.mpr hVtr_pos.le) (hV.2 a b)
  have hW_tr : W.trace.re = 1 := by
    dsimp only [W, tV]
    rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, inv_mul_cancel₀ hVtr_pos.ne']
  obtain ⟨_, _, hStr_pos, hStr_im, _, _, _⟩ := cyclicState_strict_ppt hd
  have hW_negS : (W * cyclicObstructionUnnorm d).trace.re < 0 := by
    have hV_negS : (V * cyclicObstructionUnnorm d).trace.re < 0 := by
      have htr_real : (cyclicObstructionUnnorm d).trace =
          ((cyclicObstructionUnnorm d).trace.re : ℂ) := Complex.ext rfl hStr_im
      have hinv : (cyclicObstructionUnnorm d).trace⁻¹ =
          (((cyclicObstructionUnnorm d).trace.re⁻¹ : ℝ) : ℂ) := by
        conv_lhs => rw [htr_real]
        rw [Complex.ofReal_inv]
      dsimp only [cyclicObstructionState] at hneg
      rw [hinv, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at hneg
      exact (mul_neg_iff.mp hneg).resolve_right (fun h => not_lt.mpr (inv_pos.mpr hStr_pos).le h.1) |>.2
    dsimp only [W]
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hVtr_pos) hV_negS
  -- Step 2: Apply `twirl_block_estimates` and `twirl_diff_frob_le` to `W`.
  let V0 := twirlV W
  let u := (W * cyclicR d).trace.re
  let eps := Real.sqrt ((d : ℝ) * u)
  let c : ℝ := (d : ℝ)⁻¹ * ∑ i : Fin d, (V0 (i, ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)
    (i, ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)).re
  obtain ⟨hc_lb, h10_eps, hdiag_lb, hoff_bd⟩ := twirl_block_estimates hd hW_bp hW_tr hW_negS
  obtain ⟨hu0, _, hu80, _, _⟩ := detect_u_eps_bounds hd hW_bp hW_tr hW_negS
  have hfrob := twirl_diff_frob_le hd hW_bp hW_tr
  have hV0_props := twirlV_props W hW_bp
  have hV0_bp : IsProductPositive V0 := hV0_props.1
  have hV0_tr : V0.trace.re = 1 := by rw [hV0_props.2.1, hW_tr]
  have hV0_u : (V0 * cyclicR d).trace.re = u := by rw [hV0_props.2.2.1]
  have hc_pos : 0 < c := lt_trans (by positivity) hc_lb
  have hV0_im (p : Fin d × Fin d) : (V0 p p).im = 0 := by
    have h := congrFun (congrFun hV0_bp.1.eq p) p
    simp only [conjTranspose_apply, Complex.star_def] at h
    have him := congrArg Complex.im h
    simp only [Complex.conj_im] at him; linarith
  have hV0_real (p : Fin d × Fin d) : V0 p p = ((V0 p p).re : ℂ) :=
    Complex.ext rfl (hV0_im p)
  -- Step 3: 2×2 block estimates on `pairVNeg V0 p` and `pairVPos V0 p`.
  have hlo_weight (p : Fin d × Fin d) (hp : p.1 < p.2) :
      0 ≤ (V0 (pairLo p) (pairLo p)).re ∧ (V0 (pairLo p) (pairLo p)).re ≤ u := by
    obtain ⟨_, _, hB_bd⟩ := bp_trace_cyclicR_ge hd hV0_bp
    obtain ⟨h1, h2⟩ := pairLo_B hd p hp
    have := hB_bd (pairLo p) h1 h2
    rwa [hV0_u] at this
  have hhi_weight (p : Fin d × Fin d) (hp : p.1 < p.2) :
      0 ≤ (V0 (pairHi p) (pairHi p)).re ∧ (V0 (pairHi p) (pairHi p)).re ≤ 2 * c := by
    have hne : (pairHi p).1 ≠ (pairHi p).2 := by
      have h := pairLo_hi_swap p; rw [h.1, h.2]; exact (pairLo_B hd p hp).1.symm
    refine ⟨(bp_diag_bounds hV0_bp hV0_tr (pairHi p)).1, (hoff_bd (pairHi p).1 (pairHi p).2 hne).1⟩
  have hcross_lb (p : Fin d × Fin d) (hp : p.1 < p.2) :
      (3 / 4 : ℝ) * c < ‖V0 (pairLo p) (pairHi p)‖ := by
    have hne : (pairLo p).1 ≠ (pairLo p).2 := (pairLo_B hd p hp).1
    have hsw := pairLo_hi_swap p
    have hhi_eq : pairHi p = ((pairLo p).2, (pairLo p).1) := Prod.ext hsw.1 hsw.2
    rw [hhi_eq]
    exact (hoff_bd (pairLo p).1 (pairLo p).2 hne).2
  have hphi_unit (p : Fin d × Fin d) (hp : p.1 < p.2) :
      star (pairPhi V0 p) * pairPhi V0 p = 1 := by
    have hpos : 0 < ‖V0 (pairLo p) (pairHi p)‖ := lt_trans (by positivity) (hcross_lb p hp)
    have hn : ‖pairPhi V0 p‖ = 1 := by
      dsimp only [pairPhi]
      rw [norm_div, norm_neg, norm_star, Complex.norm_of_nonneg hpos.le, div_self hpos.ne']
    rw [Complex.star_def, conj_mul_eq_normSq, ← Complex.sq_norm, hn]; simp
  have hphi_mul (p : Fin d × Fin d) (hp : p.1 < p.2) :
      V0 (pairLo p) (pairHi p) * pairPhi V0 p = ((-‖V0 (pairLo p) (pairHi p)‖ : ℝ) : ℂ) := by
    have hpos : 0 < ‖V0 (pairLo p) (pairHi p)‖ := lt_trans (by positivity) (hcross_lb p hp)
    dsimp only [pairPhi]
    rw [mul_div_assoc', mul_neg, Complex.star_def, Complex.mul_conj,
      ← Complex.sq_norm, sq, Complex.ofReal_mul, Complex.ofReal_neg]
    field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']
  have hvNeg_norm (p : Fin d × Fin d) (hp : p.1 < p.2) :
      star (pairVNeg V0 p) ⬝ᵥ pairVNeg V0 p = ((10 / 9 : ℝ) : ℂ) := by
    have hne := pairLo_ne_hi p hp
    have h1 : ∀ q ∉ ({pairLo p, pairHi p} : Finset (Fin d × Fin d)),
        star (pairVNeg V0 p q) * pairVNeg V0 p q = 0 := by
      intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      rw [pairVNeg_eq_zero V0 p q hq.1 hq.2, star_zero, zero_mul]
    dsimp only [dotProduct, Pi.star_apply]
    rw [← Finset.sum_subset (Finset.subset_univ ({pairLo p, pairHi p} : Finset _)) (fun q _ hq => h1 q hq),
      Finset.sum_pair hne]
    simp only [pairVNeg, ↓reduceIte, hne.symm, star_one, one_mul, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    have hu := hphi_unit p hp
    calc (1 : ℂ) + (starRingEnd ℂ) (pairPhi V0 p) * ((1 / 3 : ℝ) : ℂ) * (((1 / 3 : ℝ) : ℂ) * pairPhi V0 p)
        = 1 + (((1 / 3 : ℝ) : ℂ) * ((1 / 3 : ℝ) : ℂ)) * (star (pairPhi V0 p) * pairPhi V0 p) := by
            simp only [Complex.star_def]; ring
      _ = ((10 / 9 : ℝ) : ℂ) := by rw [hu, mul_one]; push_cast; ring
  have hV0_block_quad (p : Fin d × Fin d) (hp : p.1 < p.2) (x : Fin d × Fin d → ℂ)
      (hsupp : ∀ q, q ≠ pairLo p → q ≠ pairHi p → x q = 0) :
      (star x ⬝ᵥ V0.mulVec x).re =
        (V0 (pairLo p) (pairLo p)).re * Complex.normSq (x (pairLo p)) +
        (V0 (pairHi p) (pairHi p)).re * Complex.normSq (x (pairHi p)) +
        2 * (star (x (pairLo p)) * V0 (pairLo p) (pairHi p) * x (pairHi p)).re := by
    have hne := pairLo_ne_hi p hp
    have hS : ∀ g : Fin d × Fin d → ℂ, (∀ q, q ≠ pairLo p → q ≠ pairHi p → g q = 0) →
        ∑ q : Fin d × Fin d, g q = g (pairLo p) + g (pairHi p) := fun g hg => by
      rw [← Finset.sum_subset (Finset.subset_univ ({pairLo p, pairHi p} : Finset _))
        (fun q _ hq => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          exact hg q hq.1 hq.2), Finset.sum_pair hne]
    have htot : star x ⬝ᵥ V0.mulVec x =
        star (x (pairLo p)) * V0 (pairLo p) (pairLo p) * x (pairLo p) +
        star (x (pairHi p)) * V0 (pairHi p) (pairHi p) * x (pairHi p) +
        (star (x (pairLo p)) * V0 (pairLo p) (pairHi p) * x (pairHi p) +
          star (x (pairHi p)) * V0 (pairHi p) (pairLo p) * x (pairLo p)) := by
      simp only [dotProduct, mulVec, Pi.star_apply]
      rw [hS _ (fun q h1 h2 => by simp [hsupp q h1 h2])]
      have h1 (q : Fin d × Fin d) : ∑ r : Fin d × Fin d, V0 q r * x r =
          V0 q (pairLo p) * x (pairLo p) + V0 q (pairHi p) * x (pairHi p) :=
        hS _ (fun r h1 h2 => by simp [hsupp r h1 h2])
      rw [h1, h1]; ring
    have hconj : star (x (pairHi p)) * V0 (pairHi p) (pairLo p) * x (pairLo p) =
        star (star (x (pairLo p)) * V0 (pairLo p) (pairHi p) * x (pairHi p)) := by
      have hh := congrFun (congrFun hV0_bp.1.eq (pairLo p)) (pairHi p)
      simp only [conjTranspose_apply] at hh
      rw [star_mul, star_mul, star_star, ← hh, star_star]; ring
    have hd1 : (star (x (pairLo p)) * V0 (pairLo p) (pairLo p) * x (pairLo p)).re =
        (V0 (pairLo p) (pairLo p)).re * Complex.normSq (x (pairLo p)) := by
      conv_lhs => rw [hV0_real (pairLo p)]
      have : star (x (pairLo p)) * ((V0 (pairLo p) (pairLo p)).re : ℂ) * x (pairLo p) =
          (((V0 (pairLo p) (pairLo p)).re * Complex.normSq (x (pairLo p)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, ← conj_mul_eq_normSq]; simp only [Complex.star_def]; ring
      rw [this, Complex.ofReal_re]
    have hd2 : (star (x (pairHi p)) * V0 (pairHi p) (pairHi p) * x (pairHi p)).re =
        (V0 (pairHi p) (pairHi p)).re * Complex.normSq (x (pairHi p)) := by
      conv_lhs => rw [hV0_real (pairHi p)]
      have : star (x (pairHi p)) * ((V0 (pairHi p) (pairHi p)).re : ℂ) * x (pairHi p) =
          (((V0 (pairHi p) (pairHi p)).re * Complex.normSq (x (pairHi p)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, ← conj_mul_eq_normSq]; simp only [Complex.star_def]; ring
      rw [this, Complex.ofReal_re]
    rw [htot, hconj, Complex.add_re, Complex.add_re, Complex.add_re, hd1, hd2, Complex.star_def,
      Complex.conj_re]; ring
  have hneg_block (p : Fin d × Fin d) (hp : p.1 < p.2) :
      (star (pairVNeg V0 p) ⬝ᵥ V0.mulVec (pairVNeg V0 p)).re ≤ -(c / 5) * (10 / 9 : ℝ) := by
    have hne := pairLo_ne_hi p hp
    have hq := hV0_block_quad p hp (pairVNeg V0 p) (pairVNeg_eq_zero V0 p)
    have h1 : pairVNeg V0 p (pairLo p) = 1 := by simp [pairVNeg]
    have h2 : pairVNeg V0 p (pairHi p) = ((1 / 3 : ℝ) : ℂ) * pairPhi V0 p := by
      simp [pairVNeg, hne.symm]
    have hcross_neg : (star (pairVNeg V0 p (pairLo p)) * V0 (pairLo p) (pairHi p) *
        pairVNeg V0 p (pairHi p)).re = -((1 / 3 : ℝ) * ‖V0 (pairLo p) (pairHi p)‖) := by
      rw [h1, h2, star_one, one_mul]
      have hval : V0 (pairLo p) (pairHi p) * (((1 / 3 : ℝ) : ℂ) * pairPhi V0 p) =
          ((-((1 / 3 : ℝ) * ‖V0 (pairLo p) (pairHi p)‖) : ℝ) : ℂ) := by
        calc V0 (pairLo p) (pairHi p) * (((1 / 3 : ℝ) : ℂ) * pairPhi V0 p)
            = ((1 / 3 : ℝ) : ℂ) * (V0 (pairLo p) (pairHi p) * pairPhi V0 p) := by ring
          _ = ((-((1 / 3 : ℝ) * ‖V0 (pairLo p) (pairHi p)‖) : ℝ) : ℂ) := by
                rw [hphi_mul p hp, ← Complex.ofReal_mul]; push_cast; ring
      rw [hval, Complex.ofReal_re]
    rw [hcross_neg, h1, h2, Complex.normSq_one, map_mul, Complex.normSq_ofReal,
      show Complex.normSq (pairPhi V0 p) = 1 by
        have := congrArg Complex.re (hphi_unit p hp)
        simpa [Complex.star_def, conj_mul_eq_normSq] using this, mul_one, mul_one] at hq
    have hlo_u := (hlo_weight p hp).2
    have hhi_2c := (hhi_weight p hp).2
    have hcr := hcross_lb p hp
    have hu_tiny : u ≤ c / 18 := by
      have hpow : 18 * (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 80 := by
        have h1 : (18 : ℝ) ≤ 3 ^ 3 := by norm_num
        have h2 : (3 : ℝ) ^ 3 ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hd3 3
        have h3 : (d : ℝ) ^ 5 ≤ (d : ℝ) ^ 80 := pow_le_pow_right₀ (by linarith) (by omega)
        have h4 : (d : ℝ) ^ 3 * (d : ℝ) ^ 2 = (d : ℝ) ^ 5 := by ring
        nlinarith
      have h1 : ((d : ℝ) ^ 80)⁻¹ ≤ (1 / (d : ℝ) ^ 2) / 18 := by
        rw [show (1 / (d : ℝ) ^ 2) / 18 = 1 / (18 * (d : ℝ) ^ 2) by ring,
          one_div, inv_le_inv₀ (by positivity) (by positivity)]
        exact hpow
      linarith [hu80, hc_lb]
    linarith
  have hpos_block (p : Fin d × Fin d) (hp : p.1 < p.2) :
      (c / 5) * (10 / 9 : ℝ) ≤ (star (pairVPos V0 p) ⬝ᵥ V0.mulVec (pairVPos V0 p)).re := by
    have hne := pairLo_ne_hi p hp
    have hq := hV0_block_quad p hp (pairVPos V0 p) (pairVPos_eq_zero V0 p)
    have h1 : pairVPos V0 p (pairLo p) = -(((1 / 3 : ℝ) : ℂ) * star (pairPhi V0 p)) := by
      simp [pairVPos]
    have h2 : pairVPos V0 p (pairHi p) = 1 := by simp [pairVPos, hne.symm]
    have hcross_pos : (star (pairVPos V0 p (pairLo p)) * V0 (pairLo p) (pairHi p) *
        pairVPos V0 p (pairHi p)).re = (1 / 3 : ℝ) * ‖V0 (pairLo p) (pairHi p)‖ := by
      rw [h1, h2, mul_one, star_neg, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
      have hval : -(pairPhi V0 p * ((1 / 3 : ℝ) : ℂ)) * V0 (pairLo p) (pairHi p) =
          (((1 / 3 : ℝ) * ‖V0 (pairLo p) (pairHi p)‖ : ℝ) : ℂ) := by
        calc -(pairPhi V0 p * ((1 / 3 : ℝ) : ℂ)) * V0 (pairLo p) (pairHi p)
            = -(((1 / 3 : ℝ) : ℂ) * (V0 (pairLo p) (pairHi p) * pairPhi V0 p)) := by ring
          _ = (((1 / 3 : ℝ) * ‖V0 (pairLo p) (pairHi p)‖ : ℝ) : ℂ) := by
                rw [hphi_mul p hp, ← Complex.ofReal_mul]; push_cast; ring
      rw [hval, Complex.ofReal_re]
    rw [hcross_pos, h2, Complex.normSq_one, mul_one] at hq
    have hlo_nn := (hlo_weight p hp).1
    have hhi_nn := (hhi_weight p hp).1
    have hcr := hcross_lb p hp
    nlinarith [Complex.normSq_nonneg (pairVPos V0 p (pairLo p))]
  -- Step 4: Negative subspace `span f` of dimension `d*(d-1)/2`.
  let Uset : Finset (Fin d × Fin d) :=
    (Finset.univ : Finset (Fin d × Fin d)).filter (fun p => p.1 < p.2)
  let Usub := {p : Fin d × Fin d // p ∈ Uset}
  have hcard_U : Fintype.card Usub = d * (d - 1) / 2 := by
    rw [Fintype.card_coe]; exact card_upper_pairs d
  let eU : Fin (d * (d - 1) / 2) ≃ Usub := (Fintype.equivFinOfCardEq hcard_U).symm
  let f : Fin (d * (d - 1) / 2) → (Fin d × Fin d → ℂ) := fun k => pairVNeg V0 (eU k).1
  have hmem_lt (k : Fin (d * (d - 1) / 2)) : (eU k).1.1 < (eU k).1.2 :=
    (Finset.mem_filter.mp (eU k).2).2
  have hf_orth (k1 k2 : Fin (d * (d - 1) / 2)) (hne : k1 ≠ k2) :
      star (f k1) ⬝ᵥ f k2 = 0 := by
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    have hpne : (eU k1).1 ≠ (eU k2).1 := fun h => hne (eU.injective (Subtype.ext h))
    by_cases h1 : q = pairLo (eU k1).1 ∨ q = pairHi (eU k1).1
    · have h2 : ¬(q = pairLo (eU k2).1 ∨ q = pairHi (eU k2).1) := fun h2 =>
        pairBlocksDisj _ _ (hmem_lt k1) (hmem_lt k2) hpne q ⟨h1, h2⟩
      push Not at h2
      rw [show f k2 q = pairVNeg V0 (eU k2).1 q from rfl, pairVNeg_eq_zero V0 _ _ h2.1 h2.2, mul_zero]
    · push Not at h1
      rw [show f k1 q = pairVNeg V0 (eU k1).1 q from rfl, pairVNeg_eq_zero V0 _ _ h1.1 h1.2,
        star_zero, zero_mul]
  have hf_linind : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum k
    have hdot := congrArg (fun v => star (f k) ⬝ᵥ v) hsum
    simp only [dotProduct_zero, dotProduct_sum, dotProduct_smul, smul_eq_mul] at hdot
    rw [Finset.sum_eq_single k] at hdot
    · rw [hvNeg_norm _ (hmem_lt k)] at hdot
      exact (mul_eq_zero.mp hdot).resolve_right (by norm_num)
    · intro j _ hj; rw [hf_orth k j (Ne.symm hj), mul_zero]
    · intro hc; exact absurd (Finset.mem_univ k) hc
  have hfrob_rt : Real.sqrt (∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
      Complex.normSq ((W - V0) p q)) ≤ c / 10 := by
    have h1 : Real.sqrt (∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
        Complex.normSq ((W - V0) p q)) ≤ 10 * (d : ℝ) ^ 2 * eps := by
      rw [Real.sqrt_le_left (by positivity)]
      exact hfrob
    linarith
  have hW_neg_span (coeff : Fin (d * (d - 1) / 2) → ℂ) :
      let w := ∑ k : Fin (d * (d - 1) / 2), coeff k • f k
      (star w ⬝ᵥ W.mulVec w).re ≤ -(c / 10) * ∑ q : Fin d × Fin d, Complex.normSq (w q) := by
    intro w
    have hV0_eval : (star w ⬝ᵥ V0.mulVec w).re ≤ -(c / 5) * ∑ q : Fin d × Fin d, Complex.normSq (w q) := by
      have hq_sum : star w ⬝ᵥ V0.mulVec w =
          ∑ k : Fin (d * (d - 1) / 2),
            ((Complex.normSq (coeff k) : ℝ) : ℂ) * (star (f k) ⬝ᵥ V0.mulVec (f k)) := by
        dsimp only [w]
        rw [Matrix.mulVec_sum, star_sum, sum_dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dotProduct_sum, Finset.sum_eq_single k]
        · rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
            smul_eq_mul, ← mul_assoc, Complex.star_def, conj_mul_eq_normSq]
        · intro j _ hj
          have hpne : (eU k).1 ≠ (eU j).1 := fun h => hj (eU.injective (Subtype.ext h)).symm
          have horth := twirl_orth_blocks W _ _ (hmem_lt k) (hmem_lt j) hpne
            (f k) (f j) (pairVNeg_eq_zero V0 _) (pairVNeg_eq_zero V0 _)
          rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
            smul_eq_mul, horth, mul_zero, mul_zero]
        · intro hc; exact absurd (Finset.mem_univ k) hc
      have hnorm_w : ∑ q : Fin d × Fin d, Complex.normSq (w q) =
          ∑ k : Fin (d * (d - 1) / 2), Complex.normSq (coeff k) * (10 / 9 : ℝ) := by
        have hdot : (star w ⬝ᵥ w).re = ∑ q : Fin d × Fin d, Complex.normSq (w q) := by
          simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
            conj_mul_eq_normSq, Complex.ofReal_re]
        rw [← hdot]
        dsimp only [w]
        rw [star_sum, sum_dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dotProduct_sum, Finset.sum_eq_single k]
        · rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            hvNeg_norm _ (hmem_lt k), ← mul_assoc, Complex.star_def, conj_mul_eq_normSq,
            ← Complex.ofReal_mul, Complex.ofReal_re]
        · intro j _ hj
          rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            hf_orth k j (Ne.symm hj), mul_zero, mul_zero]
        · intro hc; exact absurd (Finset.mem_univ k) hc
      rw [hq_sum, Complex.re_sum, hnorm_w, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [Complex.re_ofReal_mul]
      have hblk := hneg_block (eU k).1 (hmem_lt k)
      have hnn : 0 ≤ Complex.normSq (coeff k) := Complex.normSq_nonneg _
      nlinarith
    have hE_bd := quad_re_abs_le_frob (W - V0) w
    have hsplit : (star w ⬝ᵥ W.mulVec w).re =
        (star w ⬝ᵥ V0.mulVec w).re + (star w ⬝ᵥ (W - V0).mulVec w).re := by
      have : W = V0 + (W - V0) := by abel
      conv_lhs => rw [this]
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    have hwnn : 0 ≤ ∑ q : Fin d × Fin d, Complex.normSq (w q) :=
      Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _
    have hE_le : (star w ⬝ᵥ (W - V0).mulVec w).re ≤ (c / 10) * ∑ q : Fin d × Fin d, Complex.normSq (w q) := by
      have h1 := (le_abs_self _).trans hE_bd
      nlinarith [hfrob_rt]
    linarith
  -- Step 5: Invertibility of `W` via orthogonal decomposition `v = vP + vN` and `twirl_pos_complement_lb`.
  have hW_inv (v : Fin d × Fin d → ℂ) (hv : v ≠ 0) : W.mulVec v ≠ 0 := by
    let coeffN : Fin (d * (d - 1) / 2) → ℂ := fun k =>
      ((9 / 10 : ℝ) : ℂ) * (star (f k) ⬝ᵥ v)
    let vN : Fin d × Fin d → ℂ := ∑ k : Fin (d * (d - 1) / 2), coeffN k • f k
    let vP : Fin d × Fin d → ℂ := v - vN
    have hv_split : v = vP + vN := by dsimp only [vP]; abel
    have hN_le : (star vN ⬝ᵥ W.mulVec vN).re ≤ -(c / 10) * ∑ q : Fin d × Fin d, Complex.normSq (vN q) :=
      hW_neg_span coeffN
    have hP_ge : (c / 10) * ∑ q : Fin d × Fin d, Complex.normSq (vP q) ≤
        (star vP ⬝ᵥ W.mulVec vP).re :=
      twirl_pos_complement_lb hd W hV0_bp.1 c hc_pos hdiag_lb hphi_unit hpos_block hfrob_rt eU v
    have hkey : (star (vP - vN) ⬝ᵥ W.mulVec v).re =
        (star vP ⬝ᵥ W.mulVec vP).re - (star vN ⬝ᵥ W.mulVec vN).re := by
      rw [hv_split, Matrix.mulVec_add, star_sub, sub_dotProduct, dotProduct_add, dotProduct_add]
      have hconj : star vN ⬝ᵥ W.mulVec vP = star (star vP ⬝ᵥ W.mulVec vN) := by
        simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, star_star, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have hh := congrFun (congrFun hW_bp.1.eq p) q
        simp only [conjTranspose_apply] at hh
        rw [← hh, star_star]; ring
      rw [hconj]
      simp only [Complex.sub_re, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
    have hv_sum_pos : 0 < (∑ q : Fin d × Fin d, Complex.normSq (vP q)) +
        ∑ q : Fin d × Fin d, Complex.normSq (vN q) := by
      by_contra hle
      push Not at hle
      have hP_nn : 0 ≤ ∑ q : Fin d × Fin d, Complex.normSq (vP q) :=
        Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _
      have hN_nn : 0 ≤ ∑ q : Fin d × Fin d, Complex.normSq (vN q) :=
        Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _
      have hP0 : ∑ q : Fin d × Fin d, Complex.normSq (vP q) = 0 :=
        le_antisymm (by linarith only [hle, hN_nn]) hP_nn
      have hN0 : ∑ q : Fin d × Fin d, Complex.normSq (vN q) = 0 :=
        le_antisymm (by linarith only [hle, hP_nn]) hN_nn
      have hv0 : v = 0 := by
        funext q
        have hpq_le : Complex.normSq (vP q) ≤ ∑ r : Fin d × Fin d, Complex.normSq (vP r) :=
          Finset.single_le_sum (fun r _ => Complex.normSq_nonneg _) (Finset.mem_univ q)
        have hnq_le : Complex.normSq (vN q) ≤ ∑ r : Fin d × Fin d, Complex.normSq (vN r) :=
          Finset.single_le_sum (fun r _ => Complex.normSq_nonneg _) (Finset.mem_univ q)
        have hpq : vP q = 0 := Complex.normSq_eq_zero.mp (le_antisymm (by linarith only [hP0, hpq_le])
          (Complex.normSq_nonneg _))
        have hnq : vN q = 0 := Complex.normSq_eq_zero.mp (le_antisymm (by linarith only [hN0, hnq_le])
          (Complex.normSq_nonneg _))
        rw [hv_split]; simp [hpq, hnq]
      exact hv hv0
    have hpos : 0 < (star (vP - vN) ⬝ᵥ W.mulVec v).re := by
      nlinarith only [hkey, hN_le, hP_ge, hv_sum_pos, hc_pos]
    intro hzero
    rw [hzero, dotProduct_zero, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  -- Scale back from `W` to `V = tV • W`!
  have hV_eq : V = (tV : ℂ) • W := by
    dsimp only [W]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hVtr_pos.ne', Complex.ofReal_one, one_smul]
  refine ⟨fun v hv h0 => hW_inv v hv ?_, f, hf_linind, fun coeff hc => ?_⟩
  · rw [hV_eq, Matrix.smul_mulVec] at h0
    have hne : (tV : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hVtr_pos.ne'
    exact (smul_eq_zero.mp h0).resolve_left hne
  · let w := ∑ i : Fin (d * (d - 1) / 2), coeff i • f i
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h0 := Fintype.linearIndependent_iff.mp hf_linind coeff hw0
      exact hc (funext h0)
    have hw_pos : 0 < ∑ q : Fin d × Fin d, Complex.normSq (w q) := by
      have hne : ∃ q, w q ≠ 0 := by by_contra h; push Not at h; exact hw_ne (funext h)
      obtain ⟨q0, hq0⟩ := hne
      have h0 : 0 < Complex.normSq (w q0) := Complex.normSq_pos.mpr hq0
      have hle : Complex.normSq (w q0) ≤ ∑ q : Fin d × Fin d, Complex.normSq (w q) :=
        Finset.single_le_sum (fun q _ => Complex.normSq_nonneg _) (Finset.mem_univ q0)
      linarith
    have hW_lt : (star w ⬝ᵥ W.mulVec w).re < 0 := by
      have hle := hW_neg_span coeff
      nlinarith only [hle, hw_pos, hc_pos]
    change (star w ⬝ᵥ V.mulVec w).re < 0
    rw [hV_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg hVtr_pos hW_lt

/-! ## Section 3: Local Compression Separability & Main Theorem 10 -/

/-- Any Hermitian projector `P` on `ℂ^d` with `Re Tr P < d` has a nonzero kernel vector. -/
private theorem exists_kernel_of_proj_trace_lt {d : ℕ}
    (P : Matrix (Fin d) (Fin d) ℂ) (hPh : P.IsHermitian) (hP2 : P * P = P)
    (htr : P.trace.re < (d : ℝ)) :
    ∃ v : Fin d → ℂ, v ≠ 0 ∧ P.mulVec v = 0 := by
  let U : Matrix (Fin d) (Fin d) ℂ := hPh.eigenvectorUnitary
  have hU' : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hPh.eigenvectorUnitary
  have hU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hPh.eigenvectorUnitary
  have hspec : P = U * diagonal (fun i => (hPh.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hPh.spectral_theorem
  have htr_ev : P.trace.re = ∑ i : Fin d, hPh.eigenvalues i := by
    have h1 : P.trace = (diagonal (fun i => (hPh.eigenvalues i : ℂ))).trace := by
      conv_lhs => rw [hspec]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
    rw [h1, Matrix.trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  have hev_01 (i : Fin d) : hPh.eigenvalues i = 0 ∨ hPh.eigenvalues i = 1 := by
    have hD2 : diagonal (fun j => ((hPh.eigenvalues j : ℂ) * (hPh.eigenvalues j : ℂ))) =
        diagonal (fun j => (hPh.eigenvalues j : ℂ)) := by
      have h1 : Uᴴ * (P * P) * U = Uᴴ * P * U := by rw [hP2]
      have hLHS : Uᴴ * (P * P) * U =
          diagonal (fun j => ((hPh.eigenvalues j : ℂ) * (hPh.eigenvalues j : ℂ))) := by
        conv_lhs => rw [hspec]
        calc Uᴴ * (U * diagonal (fun j => (hPh.eigenvalues j : ℂ)) * Uᴴ *
                (U * diagonal (fun j => (hPh.eigenvalues j : ℂ)) * Uᴴ)) * U
            = (Uᴴ * U) * diagonal (fun j => (hPh.eigenvalues j : ℂ)) * (Uᴴ * U) *
                diagonal (fun j => (hPh.eigenvalues j : ℂ)) * (Uᴴ * U) := by
                simp only [Matrix.mul_assoc]
          _ = diagonal (fun j => (hPh.eigenvalues j : ℂ)) *
                diagonal (fun j => (hPh.eigenvalues j : ℂ)) := by
                simp only [hU', Matrix.one_mul, Matrix.mul_one]
          _ = _ := by rw [Matrix.diagonal_mul_diagonal]
      have hRHS : Uᴴ * P * U = diagonal (fun j => (hPh.eigenvalues j : ℂ)) := by
        conv_lhs => rw [hspec]
        calc Uᴴ * (U * diagonal (fun j => (hPh.eigenvalues j : ℂ)) * Uᴴ) * U
            = (Uᴴ * U) * diagonal (fun j => (hPh.eigenvalues j : ℂ)) * (Uᴴ * U) := by
                simp only [Matrix.mul_assoc]
          _ = diagonal (fun j => (hPh.eigenvalues j : ℂ)) := by
                simp only [hU', Matrix.one_mul, Matrix.mul_one]
      rw [← hLHS, ← hRHS]; exact h1
    have hi := congrArg Complex.re (congrFun (congrFun hD2 i) i)
    simp only [diagonal_apply_eq, ← Complex.ofReal_mul, Complex.ofReal_re] at hi
    have hfac : hPh.eigenvalues i * (hPh.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  have hex_zero : ∃ i0 : Fin d, hPh.eigenvalues i0 = 0 := by
    by_contra hall
    push Not at hall
    have hall1 : ∀ i : Fin d, hPh.eigenvalues i = 1 := fun i => (hev_01 i).resolve_left (hall i)
    rw [htr_ev] at htr
    simp [hall1] at htr
  obtain ⟨i0, hi0⟩ := hex_zero
  let ei : Fin d → ℂ := fun k => if k = i0 then 1 else 0
  let v : Fin d → ℂ := U.mulVec ei
  refine ⟨v, ?_, ?_⟩
  · intro hv0
    have h1 : Uᴴ.mulVec v = ei := by
      dsimp only [v]; rw [mulVec_mulVec, hU', one_mulVec]
    rw [hv0, mulVec_zero] at h1
    have h2 := congrFun h1 i0
    simp [ei] at h2
  · dsimp only [v]
    conv_lhs => rw [hspec]
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hU', Matrix.mul_one, ← mulVec_mulVec]
    have hd0 : (diagonal (fun j => (hPh.eigenvalues j : ℂ))).mulVec ei = 0 := by
      funext k
      simp only [mulVec, dotProduct, diagonal_apply, ei, Pi.zero_apply]
      rw [Finset.sum_eq_single i0]
      · by_cases hk : k = i0
        · subst hk; simp [hi0]
        · simp [hk]
      · intro j _ hj; simp [hj]
      · intro hc; exact absurd (Finset.mem_univ i0) hc
    rw [hd0, mulVec_zero]

/-- Main Theorem 10 (`OpenQuantumProblem15.cyclic_strict_ppt_obstruction_all_dims`). -/
theorem cyclic_strict_ppt_obstruction_all_dims_proof
    (d : ℕ) (hd : 3 ≤ d) :
    let rho := cyclicObstructionState d
    IsDensityMatrix rho ∧
    rho.PosDef ∧
    (partialTranspose rho).PosDef ∧
    IsProductPositive (cyclicTanahashiWitness d) ∧
    (cyclicTanahashiWitness d * rho).trace.re < 0 ∧
    ¬ IsSeparable rho ∧
    (∀ V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      IsProductPositive V → (V * rho).trace.re < 0 →
      (∀ v : Fin d × Fin d → ℂ, v ≠ 0 → V.mulVec v ≠ 0) ∧
      ∃ f : Fin (d * (d - 1) / 2) → (Fin d × Fin d → ℂ),
        LinearIndependent ℂ f ∧
        ∀ c : Fin (d * (d - 1) / 2) → ℂ, c ≠ 0 →
          (star (∑ i, c i • f i) ⬝ᵥ V.mulVec (∑ i, c i • f i)).re < 0) ∧
    (∀ (P_A P_B : Matrix (Fin d) (Fin d) ℂ),
      P_A.IsHermitian → P_A * P_A = P_A →
      P_B.IsHermitian → P_B * P_B = P_B →
      (P_A.trace.re < (d : ℝ) ∨ P_B.trace.re < (d : ℝ)) →
      IsSeparableCone ((P_A ⊗ₖ P_B) * rho * (P_A ⊗ₖ P_B))) := by
  intro rho
  have : NeZero d := ⟨by omega⟩
  obtain ⟨_, _, _, _, hdm, hpd, hpt⟩ := cyclicState_strict_ppt hd
  obtain ⟨_, _, hTneg, hnsep⟩ := cyclicTanahashi_detects hd
  refine ⟨hdm, hpd, hpt, cyclicTanahashiWitness_bp hd, hTneg, hnsep,
    fun V hV hneg => detect_witness_invertible_and_neg_subspace hd V hV hneg, ?_⟩
  intro P_A P_B hPAh hPA2 hPBh hPB2 hlt
  let Q : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := P_A ⊗ₖ P_B
  have hQh : Q.IsHermitian := by
    dsimp only [Q]
    rw [Matrix.IsHermitian, conjTranspose_kronecker, hPAh.eq, hPBh.eq]
  have hcomp_herm : (Q * rho * Q).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hQh.eq, hpd.isHermitian.eq, ← Matrix.mul_assoc]
  refine ConeDuality.dual_cone hcomp_herm fun W hW => ?_
  by_contra hneg_comp
  push Not at hneg_comp
  let V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := Q * W * Q
  have hV_bp : IsProductPositive V := by
    refine ⟨?_, fun a b => ?_⟩
    · dsimp only [V]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hQh.eq, hW.1.eq, ← Matrix.mul_assoc]
    · have hQ_prod : Q.mulVec (fun p => a p.1 * b p.2) =
          fun p => (P_A.mulVec a) p.1 * (P_B.mulVec b) p.2 := by
        funext ⟨i, j⟩
        simp only [Q, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap,
          Matrix.of_apply]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      have hquad : star (fun p : Fin d × Fin d => a p.1 * b p.2) ⬝ᵥ V.mulVec (fun p => a p.1 * b p.2) =
          star (Q.mulVec (fun p => a p.1 * b p.2)) ⬝ᵥ W.mulVec (Q.mulVec (fun p => a p.1 * b p.2)) := by
        dsimp only [V]
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          show vecMul (star fun p : Fin d × Fin d => a p.1 * b p.2) Q =
            star (Q.mulVec (fun p => a p.1 * b p.2)) by
              funext q
              simp only [vecMul, dotProduct, mulVec, Pi.star_apply, star_sum, star_mul]
              refine Finset.sum_congr rfl fun r _ => ?_
              have hh := congrFun (congrFun hQh.eq r) q
              simp only [conjTranspose_apply] at hh
              rw [hh]]
      rw [hquad, hQ_prod]
      exact hW.2 (P_A.mulVec a) (P_B.mulVec b)
  have hV_neg : (V * rho).trace.re < 0 := by
    have hcyc : (V * rho).trace = (W * (Q * rho * Q)).trace := by
      dsimp only [V]
      calc (Q * W * Q * rho).trace = (Q * (W * Q * rho)).trace := by simp only [Matrix.mul_assoc]
        _ = (W * Q * rho * Q).trace := Matrix.trace_mul_comm _ _
        _ = (W * (Q * rho * Q)).trace := by simp only [Matrix.mul_assoc]
    rw [hcyc]; exact hneg_comp
  have hV_inv := (detect_witness_invertible_and_neg_subspace hd V hV_bp hV_neg).1
  -- Construct a nonzero product vector in `ker Q ⊆ ker V`, contradicting `hV_inv`!
  have hex_ker : ∃ v : Fin d × Fin d → ℂ, v ≠ 0 ∧ Q.mulVec v = 0 := by
    let e0 : Fin d → ℂ := fun i => if i = ⟨0, by omega⟩ then 1 else 0
    have he0 : e0 ≠ 0 := fun h => by have := congrFun h ⟨0, by omega⟩; simp [e0] at this
    rcases hlt with hA | hB
    · obtain ⟨a, ha_ne, ha_ker⟩ := exists_kernel_of_proj_trace_lt P_A hPAh hPA2 hA
      refine ⟨fun p => a p.1 * e0 p.2, ?_, ?_⟩
      · intro h0
        have : ∃ i, a i ≠ 0 := by by_contra h; push Not at h; exact ha_ne (funext h)
        obtain ⟨i, hi⟩ := this
        have := congrFun h0 (i, ⟨0, by omega⟩)
        simp [e0, hi] at this
      · funext ⟨i, j⟩
        simp only [Q, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap,
          Matrix.of_apply, Pi.zero_apply]
        have hfact : ∑ k : Fin d, ∑ l : Fin d, P_A i k * P_B j l * (a k * e0 l) =
            (∑ k : Fin d, P_A i k * a k) * ∑ l : Fin d, P_B j l * e0 l := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [hfact]
        have h0 := congrFun ha_ker i
        simp only [mulVec, dotProduct, Pi.zero_apply] at h0
        rw [h0, zero_mul]
    · obtain ⟨b, hb_ne, hb_ker⟩ := exists_kernel_of_proj_trace_lt P_B hPBh hPB2 hB
      refine ⟨fun p => e0 p.1 * b p.2, ?_, ?_⟩
      · intro h0
        have : ∃ j, b j ≠ 0 := by by_contra h; push Not at h; exact hb_ne (funext h)
        obtain ⟨j, hj⟩ := this
        have := congrFun h0 (⟨0, by omega⟩, j)
        simp [e0, hj] at this
      · funext ⟨i, j⟩
        simp only [Q, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap,
          Matrix.of_apply, Pi.zero_apply]
        have hfact : ∑ k : Fin d, ∑ l : Fin d, P_A i k * P_B j l * (e0 k * b l) =
            (∑ k : Fin d, P_A i k * e0 k) * ∑ l : Fin d, P_B j l * b l := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [hfact]
        have h0 := congrFun hb_ker j
        simp only [mulVec, dotProduct, Pi.zero_apply] at h0
        rw [h0, mul_zero]
  obtain ⟨v, hv_ne, hv_ker⟩ := hex_ker
  exact hV_inv v hv_ne (by dsimp only [V]; rw [← mulVec_mulVec, hv_ker, mulVec_zero])

end OpenQuantumProblem15.Cyclic143
end
