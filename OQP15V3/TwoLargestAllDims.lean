module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Holes146Cert
public import OQP15V3.TwoLargestFold

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix Finset

namespace OpenQuantumProblem15
namespace TwoLargestAllDims

open PurityContact Blocks NeutralLines TwoLargest2x3 Holes146Cert TwoLargestFold GurvitsBarnum.Contr

/-! ## Universal Top-2 Eigenvalue Sum Bound for Block-Positive Operators (`PROOF_v146` + `PROOF_v148`) -/

private lemma dot_self_eq_re {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((star v ⬝ᵥ v).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp only [dotProduct, Complex.im_sum, Complex.star_def, Pi.star_apply, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    exact Finset.sum_eq_zero fun x _ => by ring

private lemma norm_sq_eq_dot_re {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : ι, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma norm_sq_re_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    0 ≤ (star v ⬝ᵥ v).re := by
  rw [norm_sq_eq_dot_re]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma dot_conj_symm_gen {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]

private lemma mul_conjTranspose_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℂ} (h : Qᴴ * Q = 1) : Q * Qᴴ = 1 :=
  mem_unitaryGroup_iff.mp (mem_unitaryGroup_iff'.mpr h)

/-- Any Hermitian idempotent `P` with trace `2` is `|u⟩⟨u| + |v⟩⟨v|` for orthonormal `u, v`. -/
lemma rank2_proj_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hPh : P.IsHermitian) (hPid : P * P = P) (hPtr : P.trace = 2) :
    ∃ u v : ι → ℂ, (star u ⬝ᵥ u).re = 1 ∧ (star v ⬝ᵥ v).re = 1 ∧ star u ⬝ᵥ v = 0 ∧
      P = vecMulVec u (star u) + vecMulVec v (star v) := by
  obtain ⟨Q, d, hQhQ, hdiag⟩ := exists_cdiag_of_isHermitian hPh
  have hQQh : Q * Qᴴ = 1 := mul_conjTranspose_eq_one hQhQ
  have hd_bool (k : ι) : d k = 0 ∨ d k = 1 := by
    have hD2 : diagonal (fun i => (d i : ℂ)) * diagonal (fun i => (d i : ℂ)) =
        diagonal (fun i => (d i : ℂ)) := by
      have h1 : Qᴴ * (P * P) * Q = Qᴴ * P * Q := by rw [hPid]
      have h2 : Qᴴ * P * Q = diagonal (fun i => (d i : ℂ)) := by
        rw [hdiag, cdiag]
        calc Qᴴ * (Q * diagonal (fun i => (d i : ℂ)) * Qᴴ) * Q
            = (Qᴴ * Q) * diagonal (fun i => (d i : ℂ)) * (Qᴴ * Q) := by simp only [Matrix.mul_assoc]
          _ = diagonal (fun i => (d i : ℂ)) := by rw [hQhQ, Matrix.one_mul, Matrix.mul_one]
      have h3 : Qᴴ * (P * P) * Q = (Qᴴ * P * Q) * (Qᴴ * P * Q) := by
        calc Qᴴ * (P * P) * Q
            = Qᴴ * P * 1 * P * Q := by rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Qᴴ * P * (Q * Qᴴ) * P * Q := by rw [hQQh]
          _ = (Qᴴ * P * Q) * (Qᴴ * P * Q) := by simp only [Matrix.mul_assoc]
      rw [h3, h2] at h1; exact h1
    have hk := congrArg Complex.re (congrFun (congrFun hD2 k) k)
    simp only [diagonal_mul_diagonal, diagonal_apply_eq, ← Complex.ofReal_mul, Complex.ofReal_re] at hk
    have : d k * (d k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  let S : Finset ι := Finset.univ.filter (fun k => d k = 1)
  have hd_sum : ∑ k : ι, d k = 2 := by
    have htr : P.trace = ∑ k : ι, (d k : ℂ) := by
      rw [hdiag, cdiag, Matrix.trace_mul_cycle, hQhQ, Matrix.one_mul, trace_diagonal]
    have hre := congrArg Complex.re (htr.symm.trans hPtr)
    simpa [Complex.re_sum] using hre
  have hS_card : S.card = 2 := by
    have hsum : ∑ k : ι, d k = (S.card : ℝ) := by
      have h1 : ∑ k : ι, d k = ∑ k ∈ S, d k := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        simp only [S, Finset.mem_filter, mem_univ, true_and] at hk
        exact (hd_bool k).resolve_right hk
      rw [h1, Finset.sum_congr rfl fun k hk => (Finset.mem_filter.mp hk).2, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (S.card : ℝ) = 2 := by linarith
    exact_mod_cast this
  obtain ⟨k1, k2, hne, hSeq⟩ := Finset.card_eq_two.mp hS_card
  have hk1_mem : k1 ∈ S := by rw [hSeq]; simp
  have hk2_mem : k2 ∈ S := by rw [hSeq]; simp
  have hk1 : d k1 = 1 := (Finset.mem_filter.mp hk1_mem).2
  have hk2 : d k2 = 1 := (Finset.mem_filter.mp hk2_mem).2
  have hother (k : ι) (h1 : k ≠ k1) (h2 : k ≠ k2) : d k = 0 := by
    have hnot : k ∉ S := by rw [hSeq]; simp [h1, h2]
    simp only [S, Finset.mem_filter, mem_univ, true_and] at hnot
    exact (hd_bool k).resolve_right hnot
  let u : ι → ℂ := fun p => Q p k1
  let v : ι → ℂ := fun p => Q p k2
  have hcol_dot (a b : ι) : star (fun p => Q p a) ⬝ᵥ (fun p => Q p b) = if a = b then 1 else 0 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, dotProduct, Matrix.one_apply] using
      congrFun (congrFun hQhQ a) b
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · rw [show star u ⬝ᵥ u = 1 by simpa using hcol_dot k1 k1, Complex.one_re]
  · rw [show star v ⬝ᵥ v = 1 by simpa using hcol_dot k2 k2, Complex.one_re]
  · simpa [hne] using hcol_dot k1 k2
  · ext p q
    rw [hdiag, cdiag, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, conjTranspose_apply, Matrix.add_apply, vecMulVec_apply, Pi.star_apply]
    have hsum : (∑ k : ι, Q p k * (d k : ℂ) * star (Q q k)) =
        Q p k1 * (d k1 : ℂ) * star (Q q k1) + Q p k2 * (d k2 : ℂ) * star (Q q k2) := by
      rw [Finset.sum_eq_add k1 k2 hne]
      · rintro k _ ⟨h1, h2⟩; rw [hother k h1 h2]; simp
      · intro h; exact absurd (mem_univ _) h
      · intro h; exact absurd (mem_univ _) h
    rw [hsum, hk1, hk2]; simp [u, v]

/-- For Hermitian `W` on a space of dimension `≥ 2`, there exist orthonormal eigenvectors
`u, v` (`W u = r u`, `W v = s v`) maximizing `Re ⟨a, W a⟩ + Re ⟨b, W b⟩` over all orthonormal `a, b`. -/
lemma top2_eigenvectors_max {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {W : Matrix ι ι ℂ} (hWh : W.IsHermitian) :
    ∃ (u v : ι → ℂ) (r s : ℝ),
      (star u ⬝ᵥ u).re = 1 ∧ (star v ⬝ᵥ v).re = 1 ∧ star u ⬝ᵥ v = 0 ∧
      W *ᵥ u = (r : ℂ) • u ∧ W *ᵥ v = (s : ℂ) • v ∧
      ∀ a b : ι → ℂ, (star a ⬝ᵥ a).re = 1 → (star b ⬝ᵥ b).re = 1 → star a ⬝ᵥ b = 0 →
        (star a ⬝ᵥ W *ᵥ a).re + (star b ⬝ᵥ W *ᵥ b).re ≤ r + s := by
  obtain ⟨Q, lam, hQhQ, hdiag⟩ := exists_cdiag_of_isHermitian hWh
  have hQQh : Q * Qᴴ = 1 := mul_conjTranspose_eq_one hQhQ
  have hne_univ : (Finset.univ : Finset ι).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨k1, _, hk1_max⟩ := Finset.exists_max_image Finset.univ lam hne_univ
  have hne_er : (Finset.univ.erase k1 : Finset ι).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (mem_univ k1), Finset.card_univ]; omega
  obtain ⟨k2, hk2_mem, hk2_max⟩ := Finset.exists_max_image (Finset.univ.erase k1) lam hne_er
  have hk2_ne : k2 ≠ k1 := (Finset.mem_erase.mp hk2_mem).1
  have hk12 : lam k2 ≤ lam k1 := hk1_max k2 (mem_univ k2)
  let u : ι → ℂ := fun p => Q p k1
  let v : ι → ℂ := fun p => Q p k2
  have hcol_dot (a b : ι) : star (fun p => Q p a) ⬝ᵥ (fun p => Q p b) = if a = b then 1 else 0 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, dotProduct, Matrix.one_apply] using
      congrFun (congrFun hQhQ a) b
  have heig (k : ι) : W *ᵥ (fun p => Q p k) = (lam k : ℂ) • (fun p => Q p k) := by
    funext p
    have h1 : W * Q = Q * diagonal (fun i => (lam i : ℂ)) := by
      rw [hdiag, cdiag, Matrix.mul_assoc, Matrix.mul_assoc, hQhQ, Matrix.mul_one]
    have h2 := congrFun (congrFun h1 p) k
    rw [Matrix.mul_diagonal] at h2
    simpa [Matrix.mul_apply, mulVec, dotProduct, mul_comm] using h2
  refine ⟨u, v, lam k1, lam k2, ?_, ?_, ?_, heig k1, heig k2, ?_⟩
  · rw [show star u ⬝ᵥ u = 1 by simpa using hcol_dot k1 k1, Complex.one_re]
  · rw [show star v ⬝ᵥ v = 1 by simpa using hcol_dot k2 k2, Complex.one_re]
  · simpa [hk2_ne.symm] using hcol_dot k1 k2
  · intro a b ha hb hab
    let x : ι → ℂ := Qᴴ *ᵥ a
    let y : ι → ℂ := Qᴴ *ᵥ b
    have hdot_rot (p q : ι → ℂ) : star (Qᴴ *ᵥ p) ⬝ᵥ (Qᴴ *ᵥ q) = star p ⬝ᵥ q := by
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, hQQh, one_mulVec]
    have hx_n : (star x ⬝ᵥ x).re = 1 := by rw [hdot_rot]; exact ha
    have hy_n : (star y ⬝ᵥ y).re = 1 := by rw [hdot_rot]; exact hb
    have hxy : star x ⬝ᵥ y = 0 := by rw [hdot_rot]; exact hab
    have hform (p : ι → ℂ) : (star p ⬝ᵥ W *ᵥ p).re = ∑ k : ι, lam k * ‖(Qᴴ *ᵥ p) k‖ ^ 2 := by
      rw [hdiag, cdiag]
      have h1 : star p ⬝ᵥ (Q * diagonal (fun i => (lam i : ℂ)) * Qᴴ) *ᵥ p =
          star (Qᴴ *ᵥ p) ⬝ᵥ diagonal (fun i => (lam i : ℂ)) *ᵥ (Qᴴ *ᵥ p) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          show star p ᵥ* Q = star (Qᴴ *ᵥ p) by rw [star_mulVec, conjTranspose_conjTranspose]]
      rw [h1]
      simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show star ((Qᴴ *ᵥ p) k) * ((lam k : ℂ) * (Qᴴ *ᵥ p) k) =
        (lam k : ℂ) * (star ((Qᴴ *ᵥ p) k) * (Qᴴ *ᵥ p) k) by ring, Complex.re_ofReal_mul,
        Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hform a, hform b]
    let p : ι → ℝ := fun k => ‖x k‖ ^ 2 + ‖y k‖ ^ 2
    have hp_nn (k : ι) : 0 ≤ p k := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hp_sum : ∑ k : ι, p k = 2 := by
      simp only [p, Finset.sum_add_distrib, ← norm_sq_eq_dot_re, hx_n, hy_n]; norm_num
    have hp_le1 (k : ι) : p k ≤ 1 := by
      let e : ι → ℂ := Pi.single k 1
      let rem : ι → ℂ := e - (star x ⬝ᵥ e) • x - (star y ⬝ᵥ e) • y
      have hrem_nn : 0 ≤ (star rem ⬝ᵥ rem).re := norm_sq_re_nonneg rem
      have hxx : star x ⬝ᵥ x = 1 := by rw [dot_self_eq_re, hx_n, Complex.ofReal_one]
      have hyy : star y ⬝ᵥ y = 1 := by rw [dot_self_eq_re, hy_n, Complex.ofReal_one]
      have hyx : star y ⬝ᵥ x = 0 := by rw [dot_conj_symm_gen, hxy, star_zero]
      have hee : star e ⬝ᵥ e = 1 := by simp [e, dotProduct, Pi.single_apply]
      have hxe : star x ⬝ᵥ e = star (x k) := by simp [e, dotProduct, Pi.single_apply]
      have hye : star y ⬝ᵥ e = star (y k) := by simp [e, dotProduct, Pi.single_apply]
      have hrem_eq : star rem ⬝ᵥ rem = 1 - star (x k) * x k - star (y k) * y k := by
        have hex : star e ⬝ᵥ x = star (star x ⬝ᵥ e) := dot_conj_symm_gen x e
        have hey : star e ⬝ᵥ y = star (star y ⬝ᵥ e) := dot_conj_symm_gen y e
        simp only [rem, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, hxx, hyy, hxy, hyx, hee, hex, hey, hxe, hye, star_star]
        ring
      have hre := congrArg Complex.re hrem_eq
      simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re] at hre
      dsimp only [p]; linarith
    have hrew : (∑ k : ι, lam k * ‖x k‖ ^ 2) + (∑ k : ι, lam k * ‖y k‖ ^ 2) = ∑ k : ι, lam k * p k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by dsimp only [p]; ring
    rw [hrew]
    let Rset : Finset ι := (Finset.univ.erase k1).erase k2
    have hsplit_fn (f : ι → ℝ) : ∑ k : ι, f k = f k1 + f k2 + ∑ k ∈ Rset, f k := by
      have h1 := Finset.add_sum_erase Finset.univ f (mem_univ k1)
      have h2 := Finset.add_sum_erase (Finset.univ.erase k1) f hk2_mem
      linarith
    have hsum_p := hsplit_fn p
    have hsum_lp := hsplit_fn (fun k => lam k * p k)
    have hrem_le : ∑ k ∈ Rset, (lam k - lam k2) * p k ≤ 0 := by
      refine Finset.sum_nonpos fun k hk => mul_nonpos_of_nonpos_of_nonneg ?_ (hp_nn k)
      have hk_er : k ∈ Finset.univ.erase k1 := Finset.mem_of_mem_erase hk
      linarith [hk2_max k hk_er]
    have hterm1 : (lam k1 - lam k2) * (p k1 - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hp_le1 k1])
    have hid : (∑ k : ι, lam k * p k) - (lam k1 + lam k2) =
        (lam k1 - lam k2) * (p k1 - 1) + ∑ k ∈ Rset, (lam k - lam k2) * p k := by
      have hsub : ∑ k ∈ Rset, (lam k - lam k2) * p k =
          (∑ k ∈ Rset, lam k * p k) - lam k2 * ∑ k ∈ Rset, p k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      linear_combination hsum_lp + lam k2 * (hp_sum - hsum_p) - hsub
    linarith

/-- Ordered unitary diagonalization of a `2 × 2` Hermitian PSD matrix with trace `2`. -/
private lemma diag_2x2_ordered {A : Sq 2} (hA : A.PosSemidef) (hAtr : A.trace.re = 2) :
    ∃ (Q : Sq 2) (d : ℝ), Q ∈ unitaryGroup (Fin 2) ℂ ∧ 0 ≤ d ∧ d ≤ 1 ∧
      ((Qᴴ * A * Q) 0 0).re = 1 + d ∧ (Qᴴ * A * Q) 0 1 = 0 := by
  obtain ⟨U, lam, hUhU, hdiag⟩ := exists_cdiag_of_isHermitian hA.isHermitian
  have hUUh : U * Uᴴ = 1 := mul_conjTranspose_eq_one hUhU
  have hdiag_conj : Uᴴ * A * U = diagonal (fun k => (lam k : ℂ)) := by
    rw [hdiag, cdiag]
    calc Uᴴ * (U * diagonal (fun k => (lam k : ℂ)) * Uᴴ) * U
        = (Uᴴ * U) * diagonal (fun k => (lam k : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = diagonal (fun k => (lam k : ℂ)) := by rw [hUhU, Matrix.one_mul, Matrix.mul_one]
  have hlam_nn (k : Fin 2) : 0 ≤ lam k := by
    have hpsd : (Uᴴ * A * U).PosSemidef := hA.conjTranspose_mul_mul_same U
    rw [hdiag_conj] at hpsd
    simpa using (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := k))).1
  have hlam_sum : lam 0 + lam 1 = 2 := by
    have htr : (Uᴴ * A * U).trace = A.trace := by
      rw [Matrix.trace_mul_cycle, hUUh, Matrix.one_mul]
    rw [hdiag_conj] at htr
    have hre := congrArg Complex.re htr
    simp only [trace_diagonal, Fin.sum_univ_two, Complex.add_re, Complex.ofReal_re, hAtr] at hre
    exact hre
  by_cases hord : lam 1 ≤ lam 0
  · refine ⟨U, (lam 0 - lam 1) / 2, mem_unitaryGroup_iff'.mpr hUhU, by linarith,
      by linarith [hlam_nn 0, hlam_nn 1], ?_, ?_⟩
    · rw [hdiag_conj]; simp; linarith
    · rw [hdiag_conj]; simp
  · push Not at hord
    let S2 : Sq 2 := !![0, 1; 1, 0]
    have hS2h : S2ᴴ = S2 := by ext i j; fin_cases i <;> fin_cases j <;> simp [S2]
    have hS2sq : S2 * S2 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [S2, Matrix.mul_apply, Fin.sum_univ_two]
    let Q : Sq 2 := U * S2
    have hQhQ : Qᴴ * Q = 1 := by
      dsimp only [Q]; rw [conjTranspose_mul, hS2h]
      calc S2 * Uᴴ * (U * S2) = S2 * (Uᴴ * U) * S2 := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hUhU, Matrix.mul_one, hS2sq]
    have hQconj : Qᴴ * A * Q = diagonal ![(lam 1 : ℂ), (lam 0 : ℂ)] := by
      dsimp only [Q]; rw [conjTranspose_mul, hS2h]
      have h1 : S2 * Uᴴ * A * (U * S2) = S2 * (Uᴴ * A * U) * S2 := by simp only [Matrix.mul_assoc]
      rw [h1, hdiag_conj]
      ext i j; rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
      fin_cases i <;> fin_cases j <;> simp [S2, Fin.sum_univ_two]
    refine ⟨Q, (lam 1 - lam 0) / 2, mem_unitaryGroup_iff'.mpr hQhQ, by linarith,
      by linarith [hlam_nn 0, hlam_nn 1], ?_, ?_⟩
    · rw [hQconj]; simp; linarith
    · rw [hQconj]; simp

private lemma bp_conj_first {n m : ℕ} {W : State n m} (hW : IsProductPositive W)
    {Q : Sq n} (hQ : Q ∈ unitaryGroup (Fin n) ℂ) :
    IsProductPositive ((Q ⊗ₖ (1 : Sq m))ᴴ * W * (Q ⊗ₖ (1 : Sq m))) ∧
    ((Q ⊗ₖ (1 : Sq m))ᴴ * W * (Q ⊗ₖ (1 : Sq m))).trace = W.trace := by
  refine ⟨Budget.local_bp hW Q, ?_⟩
  have hQI_mul : (Q ⊗ₖ (1 : Sq m)) * (Q ⊗ₖ (1 : Sq m))ᴴ = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      show Q * Qᴴ = 1 from mem_unitaryGroup_iff.mp hQ, one_kronecker_one]
  rw [Matrix.trace_mul_cycle, hQI_mul, Matrix.one_mul]

private lemma mulVec_kron_one_conj {n m : ℕ} (Q : Sq n) (u : Fin n × Fin m → ℂ)
    (i : Fin n) (j : Fin m) :
    ((Q ⊗ₖ (1 : Sq m))ᴴ *ᵥ u) (i, j) = ∑ k : Fin n, star (Q k i) * u (k, j) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, kronecker_apply, Matrix.one_apply, apply_ite star, star_zero,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte]

private lemma TrB_conj_first {n m : ℕ} (A : State n m) (Q : Sq n) :
    TrB ((Q ⊗ₖ (1 : Sq m))ᴴ * A * (Q ⊗ₖ (1 : Sq m))) = Qᴴ * TrB A * Q := by
  ext a c
  have hL : TrB ((Q ⊗ₖ (1 : Sq m))ᴴ * A * (Q ⊗ₖ (1 : Sq m))) a c =
      ∑ j : Fin m, ∑ l : Fin n, ∑ k : Fin n, star (Q k a) * A (k, j) (l, j) * Q l c := by
    simp only [TrB, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kronecker_apply,
      Matrix.one_apply, apply_ite star, star_zero, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]; simp
  have hR : (Qᴴ * TrB A * Q) a c =
      ∑ l : Fin n, ∑ k : Fin n, ∑ j : Fin m, star (Q k a) * A (k, j) (l, j) * Q l c := by
    simp only [TrB, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]

private lemma aOpt_zero_le_cConst {d : ℝ} : aOpt 0 d ≤ cConst := by
  unfold aOpt cConst
  have hFb : Fb 0 (xOpt 0 d) ≤ 2 := by
    unfold Fb; nlinarith [sq_nonneg (2 * xOpt 0 d - 1)]
  linarith [Real.sqrt_le_sqrt hFb]

private lemma tr_rank2_form {n m : ℕ} (A : State n m) (a b : Fin n × Fin m → ℂ) :
    (A * (vecMulVec a (star a) + vecMulVec b (star b))).trace.re =
      (star a ⬝ᵥ A *ᵥ a).re + (star b ⬝ᵥ A *ᵥ b).re := by
  rw [mul_add, trace_add, mul_vecMulVec, mul_vecMulVec, trace_vecMulVec, trace_vecMulVec,
    dotProduct_comm (A *ᵥ a), dotProduct_comm (A *ᵥ b), Complex.add_re]

/-- `2 × 2` unitary rotation of `(u, v)` to orthogonalize row `0` while preserving
`K = |u⟩⟨u| + |v⟩⟨v|` and all neutral rows. -/
private lemma orth_rotate_pair {n m : ℕ} (hn : 2 ≤ n)
    {u v : Fin n × Fin m → ℂ}
    (hu : (star u ⬝ᵥ u).re = 1) (hv : (star v ⬝ᵥ v).re = 1) (huv : star u ⬝ᵥ v = 0)
    (Mi : Fin n → ℝ)
    (hneu_orth : ∀ i : Fin n, 2 ≤ i.val → star (fun j => u (i, j)) ⬝ᵥ (fun j => v (i, j)) = 0)
    (hneu_u : ∀ i : Fin n, 2 ≤ i.val → (star (fun j => u (i, j)) ⬝ᵥ (fun j => u (i, j))).re = Mi i)
    (hneu_v : ∀ i : Fin n, 2 ≤ i.val → (star (fun j => v (i, j)) ⬝ᵥ (fun j => v (i, j))).re = Mi i) :
    ∃ u' v' : Fin n × Fin m → ℂ,
      (star u' ⬝ᵥ u').re = 1 ∧ (star v' ⬝ᵥ v').re = 1 ∧ star u' ⬝ᵥ v' = 0 ∧
      vecMulVec u' (star u') + vecMulVec v' (star v') = vecMulVec u (star u) + vecMulVec v (star v) ∧
      (∀ i : Fin n, star (fun j => u' (i, j)) ⬝ᵥ (fun j => v' (i, j)) = 0) ∧
      (∀ i : Fin n, 2 ≤ i.val →
        (star (fun j => u' (i, j)) ⬝ᵥ (fun j => u' (i, j))).re = Mi i ∧
        (star (fun j => v' (i, j)) ⬝ᵥ (fun j => v' (i, j))).re = Mi i) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let r0u : Fin m → ℂ := fun j => u (i0, j)
  let r0v : Fin m → ℂ := fun j => v (i0, j)
  let G : Sq 2 := !![star r0u ⬝ᵥ r0u, star r0u ⬝ᵥ r0v; star r0v ⬝ᵥ r0u, star r0v ⬝ᵥ r0v]
  have hGh : G.IsHermitian := by
    ext a c; rw [conjTranspose_apply]
    fin_cases a <;> fin_cases c
    · simp only [G, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      exact (dot_conj_symm_gen r0u r0u).symm
    · simp only [G, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      exact (dot_conj_symm_gen r0v r0u).symm
    · simp only [G, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      exact (dot_conj_symm_gen r0u r0v).symm
    · simp only [G, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      exact (dot_conj_symm_gen r0v r0v).symm
  obtain ⟨U, lam, hUhU, hdiag⟩ := exists_cdiag_of_isHermitian hGh
  have hUUh : U * Uᴴ = 1 := mul_conjTranspose_eq_one hUhU
  have hU00 : star (U 0 0) * U 0 0 + star (U 1 0) * U 1 0 = 1 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two] using congrFun (congrFun hUhU 0) 0
  have hU11 : star (U 0 1) * U 0 1 + star (U 1 1) * U 1 1 = 1 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two] using congrFun (congrFun hUhU 1) 1
  have hU01 : star (U 0 0) * U 0 1 + star (U 1 0) * U 1 1 = 0 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two] using congrFun (congrFun hUhU 0) 1
  have hUr00 : U 0 0 * star (U 0 0) + U 0 1 * star (U 0 1) = 1 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two] using congrFun (congrFun hUUh 0) 0
  have hUr11 : U 1 0 * star (U 1 0) + U 1 1 * star (U 1 1) = 1 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two] using congrFun (congrFun hUUh 1) 1
  have hUr01 : U 0 0 * star (U 1 0) + U 0 1 * star (U 1 1) = 0 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two] using congrFun (congrFun hUUh 0) 1
  have hUr10 : U 1 0 * star (U 0 0) + U 1 1 * star (U 0 1) = 0 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two] using congrFun (congrFun hUUh 1) 0
  let u' : Fin n × Fin m → ℂ := U 0 0 • u + U 1 0 • v
  let v' : Fin n × Fin m → ℂ := U 0 1 • u + U 1 1 • v
  have huu : star u ⬝ᵥ u = 1 := by rw [dot_self_eq_re, hu, Complex.ofReal_one]
  have hvv : star v ⬝ᵥ v = 1 := by rw [dot_self_eq_re, hv, Complex.ofReal_one]
  have hvu : star v ⬝ᵥ u = 0 := by rw [dot_conj_symm_gen, huv, star_zero]
  have hu'u' : star u' ⬝ᵥ u' = 1 := by
    simp only [u', star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, huu, hvv, huv, hvu, mul_one, mul_zero, add_zero, zero_add]
    linear_combination hU00
  have hv'v' : star v' ⬝ᵥ v' = 1 := by
    simp only [v', star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, huu, hvv, huv, hvu, mul_one, mul_zero, add_zero, zero_add]
    linear_combination hU11
  have hu'v' : star u' ⬝ᵥ v' = 0 := by
    simp only [u', v', star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, huu, hvv, huv, hvu, mul_one, mul_zero, add_zero, zero_add]
    linear_combination hU01
  have hKeq : vecMulVec u' (star u') + vecMulVec v' (star v') =
      vecMulVec u (star u) + vecMulVec v (star v) := by
    ext p q
    simp only [Matrix.add_apply, vecMulVec_apply, Pi.star_apply, u', v', Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, star_add, star_mul]
    linear_combination (u p * star (u q)) * hUr00 + (v p * star (v q)) * hUr11 +
      (u p * star (v q)) * hUr01 + (v p * star (u q)) * hUr10
  have hrow0 : star (fun j => u' (i0, j)) ⬝ᵥ (fun j => v' (i0, j)) = 0 := by
    have hdiag_conj : (Uᴴ * G * U) 0 1 = 0 := by
      have h1 : Uᴴ * G * U = diagonal (fun k => (lam k : ℂ)) := by
        rw [hdiag, cdiag]
        calc Uᴴ * (U * diagonal (fun k => (lam k : ℂ)) * Uᴴ) * U
            = (Uᴴ * U) * diagonal (fun k => (lam k : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
          _ = diagonal (fun k => (lam k : ℂ)) := by rw [hUhU, Matrix.one_mul, Matrix.mul_one]
      rw [h1]; simp
    have hlhs : star (fun j => u' (i0, j)) ⬝ᵥ (fun j => v' (i0, j)) = (Uᴴ * G * U) 0 1 := by
      have hvec_u : (fun j => u' (i0, j)) = U 0 0 • r0u + U 1 0 • r0v := rfl
      have hvec_v : (fun j => v' (i0, j)) = U 0 1 • r0u + U 1 1 • r0v := rfl
      rw [hvec_u, hvec_v]
      simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, G,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    rw [hlhs, hdiag_conj]
  have hneu_row (i : Fin n) (hi : 2 ≤ i.val) :
      star (fun j => u' (i, j)) ⬝ᵥ (fun j => v' (i, j)) = 0 ∧
      (star (fun j => u' (i, j)) ⬝ᵥ (fun j => u' (i, j))).re = Mi i ∧
      (star (fun j => v' (i, j)) ⬝ᵥ (fun j => v' (i, j))).re = Mi i := by
    let ru : Fin m → ℂ := fun j => u (i, j)
    let rv : Fin m → ℂ := fun j => v (i, j)
    have hruu : star ru ⬝ᵥ ru = (Mi i : ℂ) := by rw [dot_self_eq_re, hneu_u i hi]
    have hrvv : star rv ⬝ᵥ rv = (Mi i : ℂ) := by rw [dot_self_eq_re, hneu_v i hi]
    have hruv : star ru ⬝ᵥ rv = 0 := hneu_orth i hi
    have hrvu : star rv ⬝ᵥ ru = 0 := by rw [dot_conj_symm_gen, hruv, star_zero]
    have hu'i : (fun j => u' (i, j)) = U 0 0 • ru + U 1 0 • rv := rfl
    have hv'i : (fun j => v' (i, j)) = U 0 1 • ru + U 1 1 • rv := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hu'i, hv'i]
      simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, hruu, hrvv, hruv, hrvu, mul_zero, add_zero, zero_add]
      linear_combination (Mi i : ℂ) * hU01
    · rw [hu'i]
      have h1 : star (U 0 0 • ru + U 1 0 • rv) ⬝ᵥ (U 0 0 • ru + U 1 0 • rv) = (Mi i : ℂ) := by
        simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, hruu, hrvv, hruv, hrvu, mul_zero, add_zero, zero_add]
        linear_combination (Mi i : ℂ) * hU00
      rw [h1, Complex.ofReal_re]
    · rw [hv'i]
      have h1 : star (U 0 1 • ru + U 1 1 • rv) ⬝ᵥ (U 0 1 • ru + U 1 1 • rv) = (Mi i : ℂ) := by
        simp only [star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, hruu, hrvv, hruv, hrvu, mul_zero, add_zero, zero_add]
        linear_combination (Mi i : ℂ) * hU11
      rw [h1, Complex.ofReal_re]
  have hrow_all (i : Fin n) : star (fun j => u' (i, j)) ⬝ᵥ (fun j => v' (i, j)) = 0 := by
    by_cases h2 : 2 ≤ i.val
    · exact (hneu_row i h2).1
    · have h01 : i = i0 ∨ i = i1 := by
        have : i.val = 0 ∨ i.val = 1 := by omega
        rcases this with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases h01 with rfl | rfl
      · exact hrow0
      · have htot : ∑ a : Fin n, star (fun j => u' (a, j)) ⬝ᵥ (fun j => v' (a, j)) = 0 := by
          simpa only [dotProduct, Fintype.sum_prod_type, Pi.star_apply] using hu'v'
        have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
        have hsum : ∑ a : Fin n, star (fun j => u' (a, j)) ⬝ᵥ (fun j => v' (a, j)) =
            star (fun j => u' (i0, j)) ⬝ᵥ (fun j => v' (i0, j)) +
            star (fun j => u' (i1, j)) ⬝ᵥ (fun j => v' (i1, j)) := by
          rw [Finset.sum_eq_add i0 i1 hi01]
          · rintro a _ ⟨ha0, ha1⟩
            apply (hneu_row a ?_).1
            have : a.val ≠ 0 := fun h => ha0 (Fin.ext h)
            have : a.val ≠ 1 := fun h => ha1 (Fin.ext h)
            omega
          · intro h; exact absurd (mem_univ _) h
          · intro h; exact absurd (mem_univ _) h
        rw [hsum, hrow0, zero_add] at htot
        exact htot
  exact ⟨u', v', by rw [hu'u', Complex.one_re], by rw [hv'v', Complex.one_re], hu'v', hKeq,
    hrow_all, fun i hi => ⟨(hneu_row i hi).2.1, (hneu_row i hi).2.2⟩⟩

/-- Compact maximization producing a unit-trace BP `W`, orthonormal eigenvectors `u, v` with
`W u = r u`, `W v = s v`, `R = r + s > cConst`, and stationarity `R • TrB W = r • ρ_u + s • ρ_v`. -/
private lemma exists_max_bp_top2 {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    {W0 : State N M} (hW0 : IsProductPositive W0) (hW0tr : W0.trace.re = 1)
    {u0 v0 : Fin N × Fin M → ℂ}
    (hu0 : (star u0 ⬝ᵥ u0).re = 1) (hv0 : (star v0 ⬝ᵥ v0).re = 1) (huv0 : star u0 ⬝ᵥ v0 = 0)
    (hgt : cConst < (star u0 ⬝ᵥ W0 *ᵥ u0).re + (star v0 ⬝ᵥ W0 *ᵥ v0).re) :
    ∃ (W : State N M) (u v : Fin N × Fin M → ℂ) (r s : ℝ),
      IsProductPositive W ∧ W.trace.re = 1 ∧
      (star u ⬝ᵥ u).re = 1 ∧ (star v ⬝ᵥ v).re = 1 ∧ star u ⬝ᵥ v = 0 ∧
      cConst < r + s ∧
      (W * (vecMulVec u (star u) + vecMulVec v (star v))).trace.re = r + s ∧
      ((r + s : ℝ) : ℂ) • TrB W = (r : ℂ) • TrB (vecMulVec u (star u)) + (s : ℂ) • TrB (vecMulVec v (star v)) := by
  let Sphere : Set (Fin N × Fin M → ℂ) := {u | (star u ⬝ᵥ u).re = 1}
  have hSphere_cp : IsCompact Sphere := by
    let B : Set (Fin N × Fin M → ℂ) := Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1
    have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
    have hcont : Continuous (fun u : Fin N × Fin M → ℂ => (star u ⬝ᵥ u).re) := by
      have h1 : (fun u : Fin N × Fin M → ℂ => (star u ⬝ᵥ u).re) = fun u => ∑ p, ‖u p‖ ^ 2 := by
        funext u; exact norm_sq_eq_dot_re u
      rw [h1]; exact continuous_finsetSum _ fun p _ => ((continuous_apply p).norm).pow 2
    refine hB.of_isClosed_subset (isClosed_eq hcont continuous_const) fun u hu p _ => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖u p‖ ^ 2 ≤ ∑ q : Fin N × Fin M, ‖u q‖ ^ 2 :=
      Finset.single_le_sum (fun q _ => sq_nonneg ‖u q‖) (mem_univ p)
    have h2 : ∑ q : Fin N × Fin M, ‖u q‖ ^ 2 = 1 := by rw [← norm_sq_eq_dot_re]; exact hu
    nlinarith [norm_nonneg (u p)]
  let Base : Set (State N M × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ)) :=
    {W : State N M | IsProductPositive W ∧ W.trace.re = 1} ×ˢ (Sphere ×ˢ Sphere)
  let Dom : Set (State N M × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ)) :=
    Base ∩ {x | star x.2.1 ⬝ᵥ x.2.2 = 0}
  have hBase_cp : IsCompact Base := compact_bp.prod (hSphere_cp.prod hSphere_cp)
  have hDom_cp : IsCompact Dom := by
    have hcont_dot : Continuous (fun x : State N M × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) =>
        star x.2.1 ⬝ᵥ x.2.2) := by
      simp only [dotProduct, Pi.star_apply]
      exact continuous_finsetSum _ fun p _ =>
        ((continuous_apply p).comp (continuous_fst.comp continuous_snd)).star.mul
          ((continuous_apply p).comp (continuous_snd.comp continuous_snd))
    exact hBase_cp.of_isClosed_subset (hBase_cp.isClosed.inter (isClosed_eq hcont_dot continuous_const))
      Set.inter_subset_left
  let obj : State N M × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) → ℝ :=
    fun x => (star x.2.1 ⬝ᵥ x.1 *ᵥ x.2.1).re + (star x.2.2 ⬝ᵥ x.1 *ᵥ x.2.2).re
  have hobj_cont : Continuous obj := by
    have h1 : Continuous (fun x : State N M × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) =>
        star x.2.1 ⬝ᵥ x.1 *ᵥ x.2.1) := by
      simp only [dotProduct, mulVec, Pi.star_apply]
      refine continuous_finsetSum _ fun p _ =>
        ((continuous_apply p).comp (continuous_fst.comp continuous_snd)).star.mul ?_
      exact continuous_finsetSum _ fun q _ =>
        (continuous_fst.matrix_elem p q).mul
          ((continuous_apply q).comp (continuous_fst.comp continuous_snd))
    have h2 : Continuous (fun x : State N M × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) =>
        star x.2.2 ⬝ᵥ x.1 *ᵥ x.2.2) := by
      simp only [dotProduct, mulVec, Pi.star_apply]
      refine continuous_finsetSum _ fun p _ =>
        ((continuous_apply p).comp (continuous_snd.comp continuous_snd)).star.mul ?_
      exact continuous_finsetSum _ fun q _ =>
        (continuous_fst.matrix_elem p q).mul
          ((continuous_apply q).comp (continuous_snd.comp continuous_snd))
    exact (Complex.continuous_re.comp h1).add (Complex.continuous_re.comp h2)
  have h0_mem : (W0, u0, v0) ∈ Dom := ⟨⟨⟨hW0, hW0tr⟩, hu0, hv0⟩, huv0⟩
  obtain ⟨⟨W, u_m, v_m⟩, hmax_mem, hmax_is⟩ := hDom_cp.exists_isMaxOn ⟨(W0, u0, v0), h0_mem⟩ hobj_cont.continuousOn
  have hWbp : IsProductPositive W := hmax_mem.1.1.1
  have hWtr : W.trace.re = 1 := hmax_mem.1.1.2
  have hcard : 2 ≤ Fintype.card (Fin N × Fin M) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith
  obtain ⟨u, v, r, s, hu, hv, huv, hWu, hWv, htop2⟩ := top2_eigenvectors_max hcard hWbp.1
  let K : State N M := vecMulVec u (star u) + vecMulVec v (star v)
  have hobj_uv : obj (W, u, v) = r + s := by
    dsimp only [obj]
    rw [hWu, hWv, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dot_self_eq_re u, dot_self_eq_re v, hu, hv, Complex.ofReal_one, mul_one, mul_one,
      Complex.ofReal_re, Complex.ofReal_re]
  have hR_ge : obj (W, u_m, v_m) ≤ r + s := htop2 u_m v_m hmax_mem.1.2.1 hmax_mem.1.2.2 hmax_mem.2
  have hR_gt : cConst < r + s := by
    have h0 : obj (W0, u0, v0) ≤ obj (W, u_m, v_m) := hmax_is h0_mem
    dsimp only [obj] at h0; linarith
  have hWK_re : (W * K).trace.re = r + s := by rw [tr_rank2_form]; exact hobj_uv
  have hmax_V (V : State N M) (hV : IsProductPositive V) : (V * K).trace.re ≤ (W * K).trace.re * V.trace.re := by
    rw [hWK_re]
    rcases Budget.normalized hV with rfl | ⟨V1, hV1, hV1tr, htr_pos, hVeq⟩
    · simp
    · have hle : obj (V1, u, v) ≤ r + s := (hmax_is ⟨⟨⟨hV1, hV1tr⟩, hu, hv⟩, huv⟩).trans hR_ge
      have heq : (V * K).trace.re = V.trace.re * obj (V1, u, v) := by
        conv_lhs => rw [hVeq, Matrix.smul_mul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
        rw [tr_rank2_form]
      rw [heq]; nlinarith
  have hKh : K.IsHermitian :=
    (posSemidef_vecMulVec_self_star u).isHermitian.add (posSemidef_vecMulVec_self_star v).isHermitian
  have hstat := stationary_TrB hWbp hKh hWtr hmax_V
  have hWK_eq : W * K = (r : ℂ) • vecMulVec u (star u) + (s : ℂ) • vecMulVec v (star v) := by
    dsimp only [K]; rw [mul_add, mul_vecMulVec, mul_vecMulVec, hWu, hWv, smul_vecMulVec, smul_vecMulVec]
  have hTrB_lin : TrB (W * K) = (r : ℂ) • TrB (vecMulVec u (star u)) + (s : ℂ) • TrB (vecMulVec v (star v)) := by
    rw [hWK_eq]; ext a c; simp [TrB, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hWK_re, hTrB_lin] at hstat
  exact ⟨W, u, v, r, s, hWbp, hWtr, hu, hv, huv, hR_gt, hWK_re, hstat⟩

/-- Block embedding of `Q2 ∈ U(2)` into `U(N)` acting on rows `{0, 1}` and fixing rows `i ≥ 2`. -/
private noncomputable def embedQ2 {N : ℕ} (Q2 : Sq 2) : Sq N :=
  fun a c =>
    if ha : a.val < 2 then
      if hc : c.val < 2 then Q2 ⟨a.val, ha⟩ ⟨c.val, hc⟩ else 0
    else if a = c then 1 else 0

private lemma embedQ2_unitary {N : ℕ} (hN : 2 ≤ N) {Q2 : Sq 2} (hQ2u : Q2 ∈ unitaryGroup (Fin 2) ℂ) :
    embedQ2 (N := N) Q2 ∈ unitaryGroup (Fin N) ℂ := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hQ2_hmul : Q2ᴴ * Q2 = 1 := mem_unitaryGroup_iff'.mp hQ2u
  rw [mem_unitaryGroup_iff']; change (embedQ2 (N := N) Q2)ᴴ * embedQ2 (N := N) Q2 = 1
  ext a c; rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [conjTranspose_apply]
  by_cases ha : a.val < 2 <;> by_cases hc : c.val < 2
  · have hsum : ∑ k : Fin N, star (embedQ2 Q2 k a) * embedQ2 Q2 k c =
        ∑ k : Fin 2, Q2ᴴ ⟨a.val, ha⟩ k * Q2 k ⟨c.val, hc⟩ := by
      have hsp : ∑ k : Fin N, star (embedQ2 Q2 k a) * embedQ2 Q2 k c =
          star (embedQ2 Q2 i0 a) * embedQ2 Q2 i0 c + star (embedQ2 Q2 i1 a) * embedQ2 Q2 i1 c := by
        rw [Finset.sum_eq_add i0 i1 hi01]
        · rintro k _ ⟨hk0, hk1⟩
          have hk2 : ¬ k.val < 2 := by
            have : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
            have : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
            omega
          have hka : k ≠ a := fun h => hk2 (h ▸ ha)
          simp [embedQ2, hk2, hka]
        · intro h; exact absurd (mem_univ _) h
        · intro h; exact absurd (mem_univ _) h
      rw [hsp, Fin.sum_univ_two]
      simp [embedQ2, conjTranspose_apply, ha, hc, i0, i1]
    rw [hsum]
    have h2 := congrFun (congrFun hQ2_hmul ⟨a.val, ha⟩) ⟨c.val, hc⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at h2
    rw [h2]
    by_cases heq : a = c
    · subst heq; simp
    · have hne : (⟨a.val, ha⟩ : Fin 2) ≠ ⟨c.val, hc⟩ := fun h =>
        heq (Fin.ext (congrArg (fun x : Fin 2 => x.val) h))
      simp [heq, hne]
  · have hne : a ≠ c := fun h => hc (h ▸ ha)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.val < 2
    · simp [embedQ2, hk, hc]
    · have hka : k ≠ a := fun h => hk (h ▸ ha)
      simp [embedQ2, hk, hka]
  · have hne : a ≠ c := fun h => ha (h.symm ▸ hc)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.val < 2
    · simp [embedQ2, hk, ha]
    · have hkc : k ≠ c := fun h => hk (h ▸ hc)
      simp [embedQ2, hk, hkc]
  · have h1 (k : Fin N) : star (embedQ2 Q2 k a) * embedQ2 Q2 k c = if k = a ∧ k = c then 1 else 0 := by
      by_cases hk : k.val < 2
      · have hka : k ≠ a := fun h => ha (h ▸ hk)
        simp [embedQ2, hk, ha, hka]
      · by_cases hka : k = a <;> by_cases hkc : k = c <;> simp [embedQ2, hk, ha, hc, hka, hkc]
    simp_rw [h1]
    by_cases heq : a = c
    · subst heq; simp
    · simp only [heq, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have : ¬ (k = a ∧ k = c) := fun ⟨h1, h2⟩ => heq (h1.symm.trans h2)
      simp [this]

private lemma embedQ2_vec_neu {N M : ℕ} (Q2 : Sq 2) (x : Fin N × Fin M → ℂ)
    (i : Fin N) (hi : 2 ≤ i.val) (j : Fin M) :
    ((embedQ2 (N := N) Q2 ⊗ₖ (1 : Sq M))ᴴ *ᵥ x) (i, j) = x (i, j) := by
  rw [mulVec_kron_one_conj]
  have h1 (k : Fin N) : star (embedQ2 Q2 k i) * x (k, j) = if k = i then x (i, j) else 0 := by
    have hi2 : ¬ i.val < 2 := by omega
    by_cases hk : k.val < 2
    · have hki : k ≠ i := fun h => by omega
      simp [embedQ2, hk, hi2, hki]
    · by_cases hki : k = i
      · subst hki; simp [embedQ2, hk]
      · simp [embedQ2, hk, hki]
  simp_rw [h1]; simp

private lemma embedQ2_vec_top {N M : ℕ} (hN : 2 ≤ N) (Q2 : Sq 2) (x : Fin N × Fin M → ℂ)
    (a : Fin 2) (j : Fin M) :
    ((embedQ2 (N := N) Q2 ⊗ₖ (1 : Sq M))ᴴ *ᵥ x) (⟨a.val, by omega⟩, j) =
      ∑ c : Fin 2, star (Q2 c a) * x (⟨c.val, by omega⟩, j) := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  rw [mulVec_kron_one_conj]
  have hsp : ∑ k : Fin N, star (embedQ2 Q2 k ⟨a.val, by omega⟩) * x (k, j) =
      star (embedQ2 Q2 i0 ⟨a.val, by omega⟩) * x (i0, j) +
      star (embedQ2 Q2 i1 ⟨a.val, by omega⟩) * x (i1, j) := by
    rw [Finset.sum_eq_add i0 i1 hi01]
    · rintro k _ ⟨hk0, hk1⟩
      have hk2 : ¬ k.val < 2 := by
        have : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
        have : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
        omega
      have hka : k ≠ (⟨a.val, by omega⟩ : Fin N) := fun h => hk2 (h ▸ a.isLt)
      simp [embedQ2, hk2, hka]
    · intro h; exact absurd (mem_univ _) h
    · intro h; exact absurd (mem_univ _) h
  rw [hsp, Fin.sum_univ_two]
  simp [embedQ2, i0, i1, a.isLt]

private lemma embedQ2_top_piece {N M : ℕ} (hN : 2 ≤ N) (Q2 : Sq 2) (W1 : State N M)
    (a c : Fin 2) :
    let i2 (r : Fin 2) : Fin N := ⟨r.val, by omega⟩
    let Y0 : State 2 M := fun p q => W1 (i2 p.1, p.2) (i2 q.1, q.2)
    piece ((embedQ2 (N := N) Q2 ⊗ₖ (1 : Sq M))ᴴ * W1 * (embedQ2 (N := N) Q2 ⊗ₖ (1 : Sq M)))
      (i2 a) (i2 c) = piece ((Q2 ⊗ₖ (1 : Sq M))ᴴ * Y0 * (Q2 ⊗ₖ (1 : Sq M))) a c := by
  intro i2 Y0
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hsp (f : Fin N → ℂ) (hf : ∀ k, k ≠ i0 → k ≠ i1 → f k = 0) : ∑ k : Fin N, f k = f i0 + f i1 := by
    rw [Finset.sum_eq_add i0 i1 hi01]
    · rintro k _ ⟨h1, h2⟩; exact hf k h1 h2
    · intro h; exact absurd (mem_univ _) h
    · intro h; exact absurd (mem_univ _) h
  have hQ0 (k : Fin N) (b : Fin 2) (hk0 : k ≠ i0) (hk1 : k ≠ i1) : embedQ2 Q2 k (i2 b) = 0 := by
    have hk2 : ¬ k.val < 2 := by
      have : k.val ≠ 0 := fun h => hk0 (Fin.ext h)
      have : k.val ≠ 1 := fun h => hk1 (Fin.ext h)
      omega
    have hkb : k ≠ i2 b := fun h => hk2 (h ▸ b.isLt)
    simp [embedQ2, hk2, hkb]
  ext j l
  simp only [piece, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kronecker_apply,
    Matrix.one_apply, apply_ite star, star_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  rw [hsp _ fun k hk0 hk1 => by rw [hQ0 k c hk0 hk1, mul_zero]]
  rw [hsp _ fun k hk0 hk1 => by rw [hQ0 k a hk0 hk1, star_zero, zero_mul],
    hsp _ fun k hk0 hk1 => by rw [hQ0 k a hk0 hk1, star_zero, zero_mul]]
  fin_cases a <;> fin_cases c <;>
  · simp only [Fin.sum_univ_two, embedQ2, Y0, i2, i0, i1, ↓reduceDIte,
      show (0 : ℕ) < 2 by decide, show (1 : ℕ) < 2 by decide]
    rfl

private lemma embedQ2_neu_blk {N M : ℕ} (Q2 : Sq 2) (W1 : State N M) (i : Fin N) (hi : 2 ≤ i.val) :
    blockTr ((embedQ2 (N := N) Q2 ⊗ₖ (1 : Sq M))ᴴ * W1 * (embedQ2 (N := N) Q2 ⊗ₖ (1 : Sq M))) i =
      blockTr W1 i := by
  have h := congrFun (congrFun (TrB_conj_first W1 (embedQ2 (N := N) Q2)) i) i
  have hcol (k : Fin N) : embedQ2 (N := N) Q2 k i = if k = i then 1 else 0 := by
    have hi2 : ¬ i.val < 2 := by omega
    by_cases hk : k.val < 2
    · have hki : k ≠ i := fun h => by omega
      simp [embedQ2, hk, hi2, hki]
    · simp [embedQ2, hk]
  have h1 : ((embedQ2 (N := N) Q2)ᴴ * TrB W1 * embedQ2 (N := N) Q2) i i = TrB W1 i i := by
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, conjTranspose_apply, hcol]; simp
  rw [← TrB_diag_re, h, h1, TrB_diag_re]

/-- Interior contradiction (`0 < M_mass < 1`) given the rotated `W2, u3, v3` and `Y, K'` with `Holes146Cert`. -/
private lemma interior_contradiction_top2 {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    {W2 : State N M} (hW2_bp : IsProductPositive W2)
    {u3 v3 : Fin N × Fin M → ℂ}
    (hu3 : (star u3 ⬝ᵥ u3).re = 1) (hv3 : (star v3 ⬝ᵥ v3).re = 1)
    {Mi : Fin N → ℝ} (hMi_nn : ∀ i, 0 ≤ Mi i)
    {R M_mass α d m_val S_val : ℝ}
    (hR_gt : cConst < R) (hM_pos : 0 < M_mass) (hα_pos : 0 < α) (hMα : M_mass + α = 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hm0 : 0 ≤ m_val) (hm1 : m_val ≤ 1)
    (hS_bound : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S_val - b * ((2 * m_val - 1) * d) ≤ aOpt b d)
    (hM_def : M_mass = ∑ i ∈ Finset.univ.filter (fun i : Fin N => 2 ≤ i.val), Mi i)
    (hW2_neu : ∀ i : Fin N, 2 ≤ i.val → blockTr W2 i = Mi i)
    (hW2_blk0 : blockTr W2 ⟨0, by omega⟩ = α * m_val)
    (hW2_blk1 : blockTr W2 ⟨1, by omega⟩ = α * (1 - m_val))
    (hrow3_orth : ∀ i : Fin N, star (fun j => u3 (i, j)) ⬝ᵥ (fun j => v3 (i, j)) = 0)
    (hrow3_neu : ∀ i : Fin N, 2 ≤ i.val →
      (star (fun j => u3 (i, j)) ⬝ᵥ (fun j => u3 (i, j))).re = Mi i ∧
      (star (fun j => v3 (i, j)) ⬝ᵥ (fun j => v3 (i, j))).re = Mi i)
    (hrow3_i0_sum : (star (fun j => u3 (⟨0, by omega⟩, j)) ⬝ᵥ (fun j => u3 (⟨0, by omega⟩, j))).re +
      (star (fun j => v3 (⟨0, by omega⟩, j)) ⬝ᵥ (fun j => v3 (⟨0, by omega⟩, j))).re = α * (1 + d))
    (hR_eq : R = (W2 * (vecMulVec u3 (star u3) + vecMulVec v3 (star v3))).trace.re)
    (htop_blk :
      let i0 : Fin N := ⟨0, by omega⟩
      let i1 : Fin N := ⟨1, by omega⟩
      let blk (a c : Fin N) : ℝ :=
        (star (fun j => u3 (a, j)) ⬝ᵥ piece W2 a c *ᵥ (fun j => u3 (c, j))).re +
        (star (fun j => v3 (a, j)) ⬝ᵥ piece W2 a c *ᵥ (fun j => v3 (c, j))).re
      blk i0 i0 + blk i0 i1 + blk i1 i0 + blk i1 i1 = α ^ 2 * S_val) : False := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => 2 ≤ i.val)
  have hdisj : Disjoint ({i0, i1} : Finset (Fin N)) S := by
    rw [Finset.disjoint_left]; intro i hi hiS
    have h2 := (Finset.mem_filter.mp hiS).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [i0, i1] at h2
  have hunion : ({i0, i1} : Finset (Fin N)) ∪ S = Finset.univ := by
    ext i; simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      mem_univ, true_and, iff_true]
    by_cases h2 : 2 ≤ i.val
    · exact Or.inr h2
    · left
      have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
  have hsplitR (f : Fin N → ℝ) : ∑ i : Fin N, f i = f i0 + f i1 + ∑ i ∈ S, f i := by
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair hi01]
  let rowU3 (i : Fin N) : Fin M → ℂ := fun j => u3 (i, j)
  let rowV3 (i : Fin N) : Fin M → ℂ := fun j => v3 (i, j)
  have hrow3_u_top : (star (rowU3 i0) ⬝ᵥ rowU3 i0).re + (star (rowU3 i1) ⬝ᵥ rowU3 i1).re = α := by
    have hsum : ∑ i : Fin N, (star (rowU3 i) ⬝ᵥ rowU3 i).re = 1 := by
      simpa only [rowU3, dotProduct, Fintype.sum_prod_type, Pi.star_apply, Complex.re_sum] using hu3
    have hsumS : ∑ i ∈ S, (star (rowU3 i) ⬝ᵥ rowU3 i).re = M_mass := by
      rw [hM_def]; exact Finset.sum_congr rfl fun i hi => (hrow3_neu i (Finset.mem_filter.mp hi).2).1
    have hsp := hsplitR (fun i => (star (rowU3 i) ⬝ᵥ rowU3 i).re)
    linarith
  have hrow3_v_top : (star (rowV3 i0) ⬝ᵥ rowV3 i0).re + (star (rowV3 i1) ⬝ᵥ rowV3 i1).re = α := by
    have hsum : ∑ i : Fin N, (star (rowV3 i) ⬝ᵥ rowV3 i).re = 1 := by
      simpa only [rowV3, dotProduct, Fintype.sum_prod_type, Pi.star_apply, Complex.re_sum] using hv3
    have hsumS : ∑ i ∈ S, (star (rowV3 i) ⬝ᵥ rowV3 i).re = M_mass := by
      rw [hM_def]; exact Finset.sum_congr rfl fun i hi => (hrow3_neu i (Finset.mem_filter.mp hi).2).2
    have hsp := hsplitR (fun i => (star (rowV3 i) ⬝ᵥ rowV3 i).re)
    linarith
  have hvn_u3_i0 : vn (rowU3 i0) ≤ Real.sqrt α := by
    rw [← Real.sqrt_sq (vn_nonneg _), vn_sq]
    exact Real.sqrt_le_sqrt (by linarith [hrow3_u_top, norm_sq_re_nonneg (rowU3 i1)])
  have hvn_v3_i0 : vn (rowV3 i0) ≤ Real.sqrt α := by
    rw [← Real.sqrt_sq (vn_nonneg _), vn_sq]
    exact Real.sqrt_le_sqrt (by linarith [hrow3_v_top, norm_sq_re_nonneg (rowV3 i1)])
  have hvn_u3_i1 : vn (rowU3 i1) ≤ Real.sqrt (α * (1 - d)) := by
    rw [← Real.sqrt_sq (vn_nonneg _), vn_sq]
    have hv0_le : (star (rowV3 i0) ⬝ᵥ rowV3 i0).re ≤ α := by linarith [hrow3_v_top, norm_sq_re_nonneg (rowV3 i1)]
    exact Real.sqrt_le_sqrt (by nlinarith [hrow3_i0_sum, hrow3_u_top, hv0_le])
  have hvn_v3_i1 : vn (rowV3 i1) ≤ Real.sqrt (α * (1 - d)) := by
    rw [← Real.sqrt_sq (vn_nonneg _), vn_sq]
    have hu0_le : (star (rowU3 i0) ⬝ᵥ rowU3 i0).re ≤ α := by linarith [hrow3_u_top, norm_sq_re_nonneg (rowU3 i1)]
    exact Real.sqrt_le_sqrt (by nlinarith [hrow3_i0_sum, hrow3_v_top, hu0_le])
  let blk (a c : Fin N) : ℝ :=
    (star (rowU3 a) ⬝ᵥ piece W2 a c *ᵥ rowU3 c).re +
    (star (rowV3 a) ⬝ᵥ piece W2 a c *ᵥ rowV3 c).re
  have hR_blk : R = ∑ a : Fin N, ∑ c : Fin N, blk a c := by
    rw [hR_eq, tr_rank2_form]
    simp only [blk, dotProduct, mulVec, Fintype.sum_prod_type, rowU3, rowV3, piece, Pi.star_apply,
      Complex.re_sum, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1 <;>
      (refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm])
  have hvn_neu3 (k : Fin N) (hk : k ∈ S) : vn (rowU3 k) = Real.sqrt (Mi k) ∧ vn (rowV3 k) = Real.sqrt (Mi k) := by
    have hk2 := (Finset.mem_filter.mp hk).2
    constructor
    · have h1 : vn (rowU3 k) ^ 2 = Mi k := by rw [vn_sq]; exact (hrow3_neu k hk2).1
      have h2 := congrArg Real.sqrt h1; rwa [Real.sqrt_sq (vn_nonneg _)] at h2
    · have h1 : vn (rowV3 k) ^ 2 = Mi k := by rw [vn_sq]; exact (hrow3_neu k hk2).2
      have h2 := congrArg Real.sqrt h1; rwa [Real.sqrt_sq (vn_nonneg _)] at h2
  have hNN_le : ∑ a ∈ S, ∑ c ∈ S, blk a c ≤ M_mass ^ 2 := by
    have hpair (a c : Fin N) (ha : a ∈ S) (hc : c ∈ S) : blk a c ≤ Mi a * Mi c := by
      have h := orth_coupling_bound (by omega : 0 < M) hW2_bp a c (hrow3_orth a) (hrow3_orth c) 1 1
      rw [hW2_neu a (Finset.mem_filter.mp ha).2, hW2_neu c (Finset.mem_filter.mp hc).2,
        (hvn_neu3 a ha).1, (hvn_neu3 a ha).2, (hvn_neu3 c hc).1, (hvn_neu3 c hc).2,
        one_mul, one_mul, abs_one, one_mul, max_self, ← Real.sqrt_mul (hMi_nn a),
        Real.mul_self_sqrt (mul_nonneg (hMi_nn a) (hMi_nn c))] at h
      exact h
    calc ∑ a ∈ S, ∑ c ∈ S, blk a c
        ≤ ∑ a ∈ S, ∑ c ∈ S, Mi a * Mi c :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun c hc => hpair a c ha hc
      _ = M_mass ^ 2 := by
          rw [hM_def, sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  have hcross_i0 (i : Fin N) (hi : i ∈ S) :
      blk i i0 ≤ Mi i * α * Real.sqrt m_val ∧ blk i0 i ≤ Mi i * α * Real.sqrt m_val := by
    have hmax_le : max (vn (rowU3 i) * vn (rowU3 i0)) (vn (rowV3 i) * vn (rowV3 i0)) ≤
        Real.sqrt (Mi i) * Real.sqrt α := by
      rw [(hvn_neu3 i hi).1, (hvn_neu3 i hi).2]
      exact max_le (mul_le_mul_of_nonneg_left hvn_u3_i0 (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left hvn_v3_i0 (Real.sqrt_nonneg _))
    have hmax_le' : max (vn (rowU3 i0) * vn (rowU3 i)) (vn (rowV3 i0) * vn (rowV3 i)) ≤
        Real.sqrt (Mi i) * Real.sqrt α := by
      rw [(hvn_neu3 i hi).1, (hvn_neu3 i hi).2]
      exact max_le (by linarith [mul_le_mul_of_nonneg_right hvn_u3_i0 (Real.sqrt_nonneg (Mi i))])
        (by linarith [mul_le_mul_of_nonneg_right hvn_v3_i0 (Real.sqrt_nonneg (Mi i))])
    have hprod : Real.sqrt (Mi i * (α * m_val)) * (Real.sqrt (Mi i) * Real.sqrt α) =
        Mi i * α * Real.sqrt m_val := by
      rw [Real.sqrt_mul (hMi_nn i), Real.sqrt_mul hα_pos.le]
      calc Real.sqrt (Mi i) * (Real.sqrt α * Real.sqrt m_val) * (Real.sqrt (Mi i) * Real.sqrt α)
          = (Real.sqrt (Mi i) * Real.sqrt (Mi i)) * (Real.sqrt α * Real.sqrt α) * Real.sqrt m_val := by ring
        _ = Mi i * α * Real.sqrt m_val := by rw [Real.mul_self_sqrt (hMi_nn i), Real.mul_self_sqrt hα_pos.le]
    constructor
    · have h := orth_coupling_bound (by omega : 0 < M) hW2_bp i i0 (hrow3_orth i) (hrow3_orth i0) 1 1
      rw [hW2_neu i (Finset.mem_filter.mp hi).2, hW2_blk0, one_mul, one_mul, abs_one, one_mul, one_mul] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hmax_le (Real.sqrt_nonneg _)).trans hprod.le)
    · have h := orth_coupling_bound (by omega : 0 < M) hW2_bp i0 i (hrow3_orth i0) (hrow3_orth i) 1 1
      rw [hW2_neu i (Finset.mem_filter.mp hi).2, hW2_blk0, mul_comm (α * m_val), one_mul, one_mul,
        abs_one, one_mul, one_mul] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hmax_le' (Real.sqrt_nonneg _)).trans hprod.le)
  have hcross_i1 (i : Fin N) (hi : i ∈ S) :
      blk i i1 ≤ Mi i * α * Real.sqrt ((1 - m_val) * (1 - d)) ∧
      blk i1 i ≤ Mi i * α * Real.sqrt ((1 - m_val) * (1 - d)) := by
    have hmax_le : max (vn (rowU3 i) * vn (rowU3 i1)) (vn (rowV3 i) * vn (rowV3 i1)) ≤
        Real.sqrt (Mi i) * Real.sqrt (α * (1 - d)) := by
      rw [(hvn_neu3 i hi).1, (hvn_neu3 i hi).2]
      exact max_le (mul_le_mul_of_nonneg_left hvn_u3_i1 (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_left hvn_v3_i1 (Real.sqrt_nonneg _))
    have hmax_le' : max (vn (rowU3 i1) * vn (rowU3 i)) (vn (rowV3 i1) * vn (rowV3 i)) ≤
        Real.sqrt (Mi i) * Real.sqrt (α * (1 - d)) := by
      rw [(hvn_neu3 i hi).1, (hvn_neu3 i hi).2]
      exact max_le (by linarith [mul_le_mul_of_nonneg_right hvn_u3_i1 (Real.sqrt_nonneg (Mi i))])
        (by linarith [mul_le_mul_of_nonneg_right hvn_v3_i1 (Real.sqrt_nonneg (Mi i))])
    have hprod : Real.sqrt (Mi i * (α * (1 - m_val))) * (Real.sqrt (Mi i) * Real.sqrt (α * (1 - d))) =
        Mi i * α * Real.sqrt ((1 - m_val) * (1 - d)) := by
      rw [Real.sqrt_mul (hMi_nn i), Real.sqrt_mul hα_pos.le, Real.sqrt_mul hα_pos.le,
        Real.sqrt_mul (sub_nonneg.mpr hm1)]
      calc Real.sqrt (Mi i) * (Real.sqrt α * Real.sqrt (1 - m_val)) *
            (Real.sqrt (Mi i) * (Real.sqrt α * Real.sqrt (1 - d)))
          = (Real.sqrt (Mi i) * Real.sqrt (Mi i)) * (Real.sqrt α * Real.sqrt α) *
            (Real.sqrt (1 - m_val) * Real.sqrt (1 - d)) := by ring
        _ = Mi i * α * (Real.sqrt (1 - m_val) * Real.sqrt (1 - d)) := by
            rw [Real.mul_self_sqrt (hMi_nn i), Real.mul_self_sqrt hα_pos.le]
    constructor
    · have h := orth_coupling_bound (by omega : 0 < M) hW2_bp i i1 (hrow3_orth i) (hrow3_orth i1) 1 1
      rw [hW2_neu i (Finset.mem_filter.mp hi).2, hW2_blk1, one_mul, one_mul, abs_one, one_mul, one_mul] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hmax_le (Real.sqrt_nonneg _)).trans hprod.le)
    · have h := orth_coupling_bound (by omega : 0 < M) hW2_bp i1 i (hrow3_orth i1) (hrow3_orth i) 1 1
      rw [hW2_neu i (Finset.mem_filter.mp hi).2, hW2_blk1, mul_comm (α * (1 - m_val)),
        one_mul, one_mul, abs_one, one_mul, one_mul] at h
      exact h.trans ((mul_le_mul_of_nonneg_left hmax_le' (Real.sqrt_nonneg _)).trans hprod.le)
  have hR_upper : R ≤ M_mass ^ 2 + 2 * M_mass * α * Lval d m_val + α ^ 2 * S_val := by
    have hdecomp : R = (blk i0 i0 + blk i0 i1 + blk i1 i0 + blk i1 i1) +
        (∑ i ∈ S, (blk i i0 + blk i0 i + blk i i1 + blk i1 i)) +
        ∑ a ∈ S, ∑ c ∈ S, blk a c := by
      rw [hR_blk, hsplitR]; simp_rw [hsplitR]; simp only [Finset.sum_add_distrib]; ring
    have hcross_sum : ∑ i ∈ S, (blk i i0 + blk i0 i + blk i i1 + blk i1 i) ≤
        2 * M_mass * α * Lval d m_val := by
      calc ∑ i ∈ S, (blk i i0 + blk i0 i + blk i i1 + blk i1 i)
          ≤ ∑ i ∈ S, Mi i * (2 * α * Lval d m_val) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have h0 := hcross_i0 i hi; have h1 := hcross_i1 i hi
            unfold Lval; linarith [h0.1, h0.2, h1.1, h1.2]
        _ = 2 * M_mass * α * Lval d m_val := by rw [← Finset.sum_mul, ← hM_def]; ring
    dsimp only at htop_blk
    linarith [hdecomp, htop_blk, hcross_sum, hNN_le]
  have hc_gt1 : (1 : ℝ) < cConst := by
    unfold cConst
    have : (1 : ℝ) < Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hS_le_c : S_val ≤ cConst := by
    have h0 := hS_bound 0 le_rfl (by norm_num)
    linarith [aOpt_zero_le_cConst (d := d)]
  have hquad : M_mass ^ 2 * (cConst - 1) + α ^ 2 * (cConst - S_val) <
      2 * M_mass * α * (Lval d m_val - cConst) := by
    have hR_id : R = R * M_mass ^ 2 + 2 * R * M_mass * α + R * α ^ 2 := by
      calc R = R * (M_mass + α) ^ 2 := by rw [hMα, one_pow, mul_one]
        _ = R * M_mass ^ 2 + 2 * R * M_mass * α + R * α ^ 2 := by ring
    have hstrict : M_mass ^ 2 * (R - cConst) + 2 * M_mass * α * (R - cConst) + α ^ 2 * (R - cConst) > 0 := by
      nlinarith [sq_pos_of_pos hM_pos, sq_pos_of_pos hα_pos, mul_pos hM_pos hα_pos]
    linarith [hR_upper, hR_id, hstrict]
  have hLc : cConst < Lval d m_val := by
    have hlhs_pos : 0 < M_mass ^ 2 * (cConst - 1) + α ^ 2 * (cConst - S_val) := by
      have h1 : 0 < M_mass ^ 2 * (cConst - 1) := mul_pos (sq_pos_of_pos hM_pos) (by linarith)
      have h2 : 0 ≤ α ^ 2 * (cConst - S_val) := mul_nonneg (sq_nonneg α) (by linarith)
      linarith
    have hpos2 : 0 < 2 * M_mass * α := by positivity
    nlinarith only [hlhs_pos.trans hquad, hpos2]
  have hcert := holes146_contradiction hd0 hd1 hm0 hm1 hS_bound hLc
  have hsq_id : (M_mass * (cConst - 1) - α * (Lval d m_val - cConst)) ^ 2 +
      α ^ 2 * ((cConst - 1) * (cConst - S_val) - (Lval d m_val - cConst) ^ 2) =
      (cConst - 1) * (M_mass ^ 2 * (cConst - 1) + α ^ 2 * (cConst - S_val) -
        2 * M_mass * α * (Lval d m_val - cConst)) := by ring
  have hneg : (cConst - 1) * (M_mass ^ 2 * (cConst - 1) + α ^ 2 * (cConst - S_val) -
      2 * M_mass * α * (Lval d m_val - cConst)) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hnn : 0 ≤ (M_mass * (cConst - 1) - α * (Lval d m_val - cConst)) ^ 2 +
      α ^ 2 * ((cConst - 1) * (cConst - S_val) - (Lval d m_val - cConst) ^ 2) :=
    add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg α) (by linarith))
  linarith

/-- **Flagship Theorem 2 (`PROOF_v148` + `PROOF_v146`):**
For all `2 ≤ N`, `2 ≤ M`, every unit-trace product-positive operator `W` on `ℂ^N ⊗ ℂ^M`, and
every rank-2 orthogonal projector `P`, we have `Re Tr(W P) ≤ (1 + √2) / 2`. -/
theorem bp_two_largest_eig_sum_all_dims_proof
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (W0 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hW0 : IsProductPositive W0) (hW0tr : W0.trace.re = 1)
    (P0 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hPherm : P0.IsHermitian) (hPidem : P0 * P0 = P0) (hPtr : P0.trace = 2) :
    (W0 * P0).trace.re ≤ (1 + Real.sqrt 2) / 2 := by
  by_contra! hgt
  change cConst < (W0 * P0).trace.re at hgt
  obtain ⟨u0, v0, hu0, hv0, huv0, hP0_eq⟩ := rank2_proj_decomp hPherm hPidem hPtr
  rw [hP0_eq, tr_rank2_form] at hgt
  obtain ⟨W, u, v, r, s, hWbp, hWtr, hu, hv, huv, hR_gt, hWK_re, hstat⟩ :=
    exists_max_bp_top2 hN hM hW0 hW0tr hu0 hv0 huv0 hgt
  let K : State N M := vecMulVec u (star u) + vecMulVec v (star v)
  let R : ℝ := r + s
  have hc_gt1 : (1 : ℝ) < cConst := by
    unfold cConst
    have : (1 : ℝ) < Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hR_pos : 0 < R := by linarith
  -- Neutralize rows `i ≥ 2` on factor 1 via `exists_neutral_unitary`.
  let C : Sq N := fun k l => ∑ j : Fin M, v (k, j) * star (u (l, j))
  let H1 : Sq N := fun k l => ∑ j : Fin M, (u (k, j) * star (u (l, j)) - v (k, j) * star (v (l, j)))
  let H2 : Sq N := ((1 / 2 : ℝ) : ℂ) • (C + Cᴴ)
  let H3 : Sq N := (-(Complex.I / 2)) • (C - Cᴴ)
  have hH1 : H1.IsHermitian := by
    ext a c; rw [conjTranspose_apply]; simp only [H1, star_sum, star_sub, star_mul, star_star]
  have hH2 : H2.IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm,
      Complex.star_def, Complex.conj_ofReal]
  have hH3 : H3.IsHermitian := by
    ext a c; rw [conjTranspose_apply]
    simp only [H3, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul,
      star_mul, star_neg, star_div₀, star_sub, star_star]
    rw [Complex.star_def, Complex.conj_I, map_ofNat]; ring
  have hC_tr : C.trace = 0 := by
    have : C.trace = star u ⬝ᵥ v := by
      simp only [C, Matrix.trace, Matrix.diag, dotProduct, Fintype.sum_prod_type, Pi.star_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [this, huv]
  have hH1_tr : H1.trace.re = 0 := by
    have h1 : H1.trace = star u ⬝ᵥ u - star v ⬝ᵥ v := by
      simp only [H1, Matrix.trace, Matrix.diag, Finset.sum_sub_distrib, dotProduct,
        Fintype.sum_prod_type, Pi.star_apply]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h1, Complex.sub_re, hu, hv, sub_self]
  have hH2_tr : H2.trace.re = 0 := by
    have hCh : Cᴴ.trace = 0 := by rw [trace_conjTranspose, hC_tr, star_zero]
    simp [H2, trace_add, hC_tr, hCh]
  have hH3_tr : H3.trace.re = 0 := by
    have hCh : Cᴴ.trace = 0 := by rw [trace_conjTranspose, hC_tr, star_zero]
    simp [H3, trace_sub, hC_tr, hCh]
  obtain ⟨Q, hQu, hQ1, hQ2, hQ3⟩ := exists_neutral_unitary N hN H1 H2 H3 hH1 hH2 hH3 hH1_tr hH2_tr hH3_tr
  let QI : State N M := Q ⊗ₖ (1 : Sq M)
  have hQI_mul : QI * QIᴴ = 1 := by
    dsimp only [QI]
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      show Q * Qᴴ = 1 from mem_unitaryGroup_iff.mp hQu, one_kronecker_one]
  let W1 : State N M := QIᴴ * W * QI
  let u1 : Fin N × Fin M → ℂ := QIᴴ *ᵥ u
  let v1 : Fin N × Fin M → ℂ := QIᴴ *ᵥ v
  let K1 : State N M := vecMulVec u1 (star u1) + vecMulVec v1 (star v1)
  have hW1_bp : IsProductPositive W1 := (bp_conj_first hWbp hQu).1
  have hW1_tr : W1.trace.re = 1 := by rw [(bp_conj_first hWbp hQu).2]; exact hWtr
  have hdot_rot1 (a b : Fin N × Fin M → ℂ) : star (QIᴴ *ᵥ a) ⬝ᵥ (QIᴴ *ᵥ b) = star a ⬝ᵥ b := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, hQI_mul, one_mulVec]
  have hu1 : (star u1 ⬝ᵥ u1).re = 1 := by rw [hdot_rot1]; exact hu
  have hv1 : (star v1 ⬝ᵥ v1).re = 1 := by rw [hdot_rot1]; exact hv
  have huv1 : star u1 ⬝ᵥ v1 = 0 := by rw [hdot_rot1]; exact huv
  have hvv1 (x : Fin N × Fin M → ℂ) : vecMulVec (QIᴴ *ᵥ x) (star (QIᴴ *ᵥ x)) = QIᴴ * vecMulVec x (star x) * QI := by
    ext p q
    simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Pi.star_apply,
      conjTranspose_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hK1_conj : K1 = QIᴴ * K * QI := by
    dsimp only [K1, K, u1, v1]; rw [Matrix.mul_add, Matrix.add_mul, hvv1 u, hvv1 v]
  have hW1K1_re : (W1 * K1).trace.re = R := by
    rw [hK1_conj]
    have h1 : W1 * (QIᴴ * K * QI) = QIᴴ * (W * K) * QI := by
      dsimp only [W1]
      calc QIᴴ * W * QI * (QIᴴ * K * QI)
          = QIᴴ * W * (QI * QIᴴ) * K * QI := by simp only [Matrix.mul_assoc]
        _ = QIᴴ * (W * K) * QI := by rw [hQI_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_cycle, hQI_mul, Matrix.one_mul]; exact hWK_re
  let rowU1 (i : Fin N) : Fin M → ℂ := fun j => u1 (i, j)
  let rowV1 (i : Fin N) : Fin M → ℂ := fun j => v1 (i, j)
  let Mi (i : Fin N) : ℝ := (star (rowU1 i) ⬝ᵥ rowU1 i).re
  have hMi_nn (i : Fin N) : 0 ≤ Mi i := norm_sq_re_nonneg (rowU1 i)
  have hrow1_orth (i : Fin N) : star (rowU1 i) ⬝ᵥ rowV1 i = 0 := by
    have hC_rot : (Qᴴ * C * Q) i i = star (rowU1 i) ⬝ᵥ rowV1 i := by
      rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
      simp only [conjTranspose_apply, C, rowU1, rowV1, u1, v1, QI, mulVec_kron_one_conj,
        dotProduct, Pi.star_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hre : ((Qᴴ * C * Q) i i).re = 0 := by
      have h := hQ2 i
      have heq : Qᴴ * H2 * Q = ((1 / 2 : ℝ) : ℂ) • (Qᴴ * C * Q + (Qᴴ * C * Q)ᴴ) := by
        dsimp only [H2]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
          conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      rw [heq] at h
      simp only [Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, smul_eq_mul,
        Complex.re_ofReal_mul, Complex.add_re, Complex.star_def, Complex.conj_re] at h; linarith
    have him : ((Qᴴ * C * Q) i i).im = 0 := by
      have h := hQ3 i
      have heq : Qᴴ * H3 * Q = (-(Complex.I / 2)) • (Qᴴ * C * Q - (Qᴴ * C * Q)ᴴ) := by
        dsimp only [H3]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      rw [heq] at h
      simp only [Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul,
        neg_mul, Complex.neg_re, div_mul_eq_mul_div, Complex.div_ofNat_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, zero_sub, Complex.sub_im, Complex.star_def,
        Complex.conj_im] at h; linarith
    rw [← hC_rot]; exact Complex.ext hre him
  have hrow1_norm_eq (i : Fin N) (hi : 2 ≤ i.val) : (star (rowV1 i) ⬝ᵥ rowV1 i).re = Mi i := by
    have h1 := hQ1 i hi
    have hH1_rot : (Qᴴ * H1 * Q) i i = star (rowU1 i) ⬝ᵥ rowU1 i - star (rowV1 i) ⬝ᵥ rowV1 i := by
      rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
      simp only [conjTranspose_apply, H1, rowU1, rowV1, u1, v1, QI, mulVec_kron_one_conj,
        dotProduct, Pi.star_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum,
        mul_sub, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_comm]; conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      · rw [Finset.sum_comm]; conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hre := congrArg Complex.re hH1_rot
    rw [Complex.sub_re] at hre
    dsimp only [Mi]; linarith
  have hblk_eq_Mi (i : Fin N) (hi : 2 ≤ i.val) : blockTr W1 i = Mi i := by
    have hstat1 : (R : ℂ) • TrB W1 = (r : ℂ) • TrB (vecMulVec u1 (star u1)) +
        (s : ℂ) • TrB (vecMulVec v1 (star v1)) := by
      calc (R : ℂ) • TrB W1 = Qᴴ * ((R : ℂ) • TrB W) * Q := by
              rw [TrB_conj_first W Q, Matrix.mul_smul, Matrix.smul_mul]
        _ = Qᴴ * ((r : ℂ) • TrB (vecMulVec u (star u)) + (s : ℂ) • TrB (vecMulVec v (star v))) * Q := by
              dsimp only [R]; rw [hstat]
        _ = (r : ℂ) • (Qᴴ * TrB (vecMulVec u (star u)) * Q) +
            (s : ℂ) • (Qᴴ * TrB (vecMulVec v (star v)) * Q) := by
              rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = (r : ℂ) • TrB (vecMulVec u1 (star u1)) + (s : ℂ) • TrB (vecMulVec v1 (star v1)) := by
              dsimp only [u1, v1]; rw [hvv1 u, hvv1 v, TrB_conj_first, TrB_conj_first]
    have h := congrArg Complex.re (congrFun (congrFun hstat1 i) i)
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re] at h
    have htu : (TrB (vecMulVec u1 (star u1)) i i).re = Mi i := by
      simp only [TrB, vecMulVec_apply, Pi.star_apply, Mi, rowU1, dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => congrArg Complex.re (mul_comm _ _)
    have htv : (TrB (vecMulVec v1 (star v1)) i i).re = Mi i := by
      rw [← hrow1_norm_eq i hi]
      simp only [TrB, vecMulVec_apply, Pi.star_apply, rowV1, dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => congrArg Complex.re (mul_comm _ _)
    rw [TrB_diag_re, htu, htv] at h
    have : R * (blockTr W1 i - Mi i) = 0 := by dsimp only [R] at h ⊢; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hR_pos.ne')
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => 2 ≤ i.val)
  let M_mass : ℝ := ∑ i ∈ S, Mi i
  have hM_nn : 0 ≤ M_mass := Finset.sum_nonneg fun i _ => hMi_nn i
  have hsum_Mi_all : ∑ i : Fin N, Mi i = 1 := by
    simpa only [Mi, rowU1, dotProduct, Fintype.sum_prod_type, Pi.star_apply, Complex.re_sum] using hu1
  have hdisj : Disjoint ({i0, i1} : Finset (Fin N)) S := by
    rw [Finset.disjoint_left]; intro i hi hiS
    have h2 := (Finset.mem_filter.mp hiS).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [i0, i1] at h2
  have hunion : ({i0, i1} : Finset (Fin N)) ∪ S = Finset.univ := by
    ext i; simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      mem_univ, true_and, iff_true]
    by_cases h2 : 2 ≤ i.val
    · exact Or.inr h2
    · left
      have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
  have hsplitR (f : Fin N → ℝ) : ∑ i : Fin N, f i = f i0 + f i1 + ∑ i ∈ S, f i := by
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair hi01]
  have hM_le1 : M_mass ≤ 1 := by have := hsplitR Mi; linarith [hMi_nn i0, hMi_nn i1]
  -- Subcase A: `M_mass = 1` → `R ≤ 1 < cConst`, contradiction!
  by_cases hM1 : M_mass = 1
  · have htop_u0 : Mi i0 = 0 ∧ Mi i1 = 0 := by
      have := hsplitR Mi; constructor <;> linarith [hMi_nn i0, hMi_nn i1]
    have htop_v0 : (star (rowV1 i0) ⬝ᵥ rowV1 i0).re = 0 ∧ (star (rowV1 i1) ⬝ᵥ rowV1 i1).re = 0 := by
      have hsum_v : ∑ i : Fin N, (star (rowV1 i) ⬝ᵥ rowV1 i).re = 1 := by
        simpa only [rowV1, dotProduct, Fintype.sum_prod_type, Pi.star_apply, Complex.re_sum] using hv1
      have hsum_vS : ∑ i ∈ S, (star (rowV1 i) ⬝ᵥ rowV1 i).re = 1 := by
        rw [Finset.sum_congr rfl fun i hi => hrow1_norm_eq i (Finset.mem_filter.mp hi).2]; exact hM1
      have hsp := hsplitR (fun i => (star (rowV1 i) ⬝ᵥ rowV1 i).re)
      constructor <;> linarith [norm_sq_re_nonneg (rowV1 i0), norm_sq_re_nonneg (rowV1 i1)]
    have hzero_vec (x : Fin M → ℂ) (hx : (star x ⬝ᵥ x).re = 0) : x = 0 := by
      rw [norm_sq_eq_dot_re] at hx; funext j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖x k‖).mp hx j (mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
    have hu_i0 : rowU1 i0 = 0 := hzero_vec _ htop_u0.1
    have hu_i1 : rowU1 i1 = 0 := hzero_vec _ htop_u0.2
    have hv_i0 : rowV1 i0 = 0 := hzero_vec _ htop_v0.1
    have hv_i1 : rowV1 i1 = 0 := hzero_vec _ htop_v0.2
    have hR_sum : R = ∑ i ∈ S, ∑ j ∈ S,
        ((star (rowU1 i) ⬝ᵥ piece W1 i j *ᵥ rowU1 j).re +
         (star (rowV1 i) ⬝ᵥ piece W1 i j *ᵥ rowV1 j).re) := by
      have h1 : (W1 * K1).trace.re = ∑ i : Fin N, ∑ j : Fin N,
          ((star (rowU1 i) ⬝ᵥ piece W1 i j *ᵥ rowU1 j).re +
           (star (rowV1 i) ⬝ᵥ piece W1 i j *ᵥ rowV1 j).re) := by
        rw [tr_rank2_form]
        simp only [dotProduct, mulVec, Fintype.sum_prod_type, rowU1, rowV1, piece, Pi.star_apply,
          Complex.re_sum, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1 <;> (refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm])
      rw [← hW1K1_re, h1, hsplitR]
      have hz_row (i : Fin N) (hu' : rowU1 i = 0) (hv' : rowV1 i = 0) :
          ∑ j : Fin N, ((star (rowU1 i) ⬝ᵥ piece W1 i j *ᵥ rowU1 j).re +
            (star (rowV1 i) ⬝ᵥ piece W1 i j *ᵥ rowV1 j).re) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [hu', hv']
      rw [hz_row i0 hu_i0 hv_i0, hz_row i1 hu_i1 hv_i1, zero_add, zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsplitR]; simp [hu_i0, hu_i1, hv_i0, hv_i1]
    have hpair_le (i j : Fin N) (hi : i ∈ S) (hj : j ∈ S) :
        (star (rowU1 i) ⬝ᵥ piece W1 i j *ᵥ rowU1 j).re +
        (star (rowV1 i) ⬝ᵥ piece W1 i j *ᵥ rowV1 j).re ≤ Mi i * Mi j := by
      have h := orth_coupling_bound (by omega : 0 < M) hW1_bp i j (hrow1_orth i) (hrow1_orth j) 1 1
      have hvn_u (k : Fin N) : vn (rowU1 k) = Real.sqrt (Mi k) := by
        have h2 := congrArg Real.sqrt (vn_sq (rowU1 k)); rwa [Real.sqrt_sq (vn_nonneg _)] at h2
      have hvn_v (k : Fin N) (hk : k ∈ S) : vn (rowV1 k) = Real.sqrt (Mi k) := by
        have h1 : vn (rowV1 k) ^ 2 = Mi k := by rw [vn_sq, hrow1_norm_eq k (Finset.mem_filter.mp hk).2]
        have h2 := congrArg Real.sqrt h1; rwa [Real.sqrt_sq (vn_nonneg _)] at h2
      rw [hblk_eq_Mi i (Finset.mem_filter.mp hi).2, hblk_eq_Mi j (Finset.mem_filter.mp hj).2,
        hvn_u i, hvn_u j, hvn_v i hi, hvn_v j hj, one_mul, one_mul, abs_one,
        one_mul, max_self, ← Real.sqrt_mul (hMi_nn i),
        Real.mul_self_sqrt (mul_nonneg (hMi_nn i) (hMi_nn j))] at h
      exact h
    have hR_le1 : R ≤ 1 := by
      rw [hR_sum]
      calc _ ≤ ∑ i ∈ S, ∑ j ∈ S, Mi i * Mi j :=
              Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpair_le i j hi hj
        _ = M_mass * M_mass := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = 1 := by rw [hM1, mul_one]
    linarith
  -- Subcase B: `α := 1 - M_mass > 0`. Compress to `2 × M` and apply `TwoLargestFold.bp_interp_2xm`.
  let α : ℝ := 1 - M_mass
  have hα_pos : 0 < α := sub_pos.mpr (lt_of_le_of_ne hM_le1 hM1)
  let i2 (a : Fin 2) : Fin N := ⟨a.val, by omega⟩
  have hi2_0 : i2 0 = i0 := Fin.ext rfl
  have hi2_1 : i2 1 = i1 := Fin.ext rfl
  have htr_W1_top : blockTr W1 i0 + blockTr W1 i1 = α := by
    have hsum_blk : ∑ i : Fin N, blockTr W1 i = 1 := by
      simpa only [blockTr, piece, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Complex.re_sum] using hW1_tr
    have hsum_S : ∑ i ∈ S, blockTr W1 i = M_mass :=
      Finset.sum_congr rfl fun i hi => hblk_eq_Mi i (Finset.mem_filter.mp hi).2
    have hsp := hsplitR (blockTr W1); dsimp only [α]; linarith
  let Y0 : State 2 M := fun p q => W1 (i2 p.1, p.2) (i2 q.1, q.2)
  have hY0_bp : IsProductPositive Y0 := by
    refine ⟨?_, fun a b => ?_⟩
    · ext ⟨p, j⟩ ⟨q, l⟩; rw [conjTranspose_apply]
      simpa [Y0, conjTranspose_apply] using congrFun (congrFun hW1_bp.1.eq (i2 p, j)) (i2 q, l)
    · let a' : Fin N → ℂ := fun i => if i = i0 then a 0 else if i = i1 then a 1 else 0
      have hsum_i (f : Fin N → ℂ) (hf : ∀ i, i ≠ i0 → i ≠ i1 → f i = 0) : ∑ i : Fin N, f i = f i0 + f i1 := by
        rw [Finset.sum_eq_add i0 i1 hi01]
        · rintro i _ ⟨h1, h2⟩; exact hf i h1 h2
        · intro h; exact absurd (mem_univ _) h
        · intro h; exact absurd (mem_univ _) h
      have heq : star (GurvitsBarnum.kroneckerVec a b) ⬝ᵥ Y0 *ᵥ GurvitsBarnum.kroneckerVec a b =
          star (GurvitsBarnum.kroneckerVec a' b) ⬝ᵥ W1 *ᵥ GurvitsBarnum.kroneckerVec a' b := by
        simp only [dotProduct, mulVec, Fintype.sum_prod_type, GurvitsBarnum.kroneckerVec, Pi.star_apply]
        rw [Fin.sum_univ_two, hsum_i _ fun i h1 h2 => by simp [a', h1, h2]]
        simp only [a', ↓reduceIte, hi01.symm]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_; congr 1
          rw [Fin.sum_univ_two, hsum_i _ fun k h1 h2 => by simp [h1, h2]]
          simp [hi01.symm, Y0, i2, i0, i1]
        · refine Finset.sum_congr rfl fun j _ => ?_; congr 1
          rw [Fin.sum_univ_two, hsum_i _ fun k h1 h2 => by simp [h1, h2]]
          simp [hi01.symm, Y0, i2, i0, i1]
      change 0 ≤ (star (GurvitsBarnum.kroneckerVec a b) ⬝ᵥ Y0 *ᵥ GurvitsBarnum.kroneckerVec a b).re
      rw [heq]; exact hW1_bp.2 a' b
  have hY0_tr : Y0.trace.re = α := by
    have : Y0.trace.re = blockTr W1 i0 + blockTr W1 i1 := by
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, Y0, i2,
        blockTr, piece, Complex.re_sum, Complex.add_re]; rfl
    rw [this, htr_W1_top]
  let Y_raw : State 2 M := ((α⁻¹ : ℝ) : ℂ) • Y0
  have hYraw_bp : IsProductPositive Y_raw := by
    refine ⟨?_, fun a b => ?_⟩
    · rw [IsHermitian, conjTranspose_smul, hY0_bp.1.eq, Complex.star_def, Complex.conj_ofReal]
    · change 0 ≤ (star (GurvitsBarnum.kroneckerVec a b) ⬝ᵥ Y_raw *ᵥ GurvitsBarnum.kroneckerVec a b).re
      dsimp only [Y_raw]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
      exact mul_nonneg (inv_nonneg.mpr hα_pos.le) (hY0_bp.2 a b)
  have hYraw_tr : Y_raw.trace.re = 1 := by
    simp only [Y_raw, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, hY0_tr, inv_mul_cancel₀ hα_pos.ne']
  let u_hat : Fin 2 × Fin M → ℂ := fun p => (((Real.sqrt α)⁻¹ : ℝ) : ℂ) * u1 (i2 p.1, p.2)
  let v_hat : Fin 2 × Fin M → ℂ := fun p => (((Real.sqrt α)⁻¹ : ℝ) : ℂ) * v1 (i2 p.1, p.2)
  have hsqrt_inv : ((Real.sqrt α)⁻¹ : ℝ) * (Real.sqrt α)⁻¹ = α⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hα_pos.le]
  have hscale_prod (z1 z2 : ℂ) :
      star ((((Real.sqrt α)⁻¹ : ℝ) : ℂ) * z1) * ((((Real.sqrt α)⁻¹ : ℝ) : ℂ) * z2) =
      ((α⁻¹ : ℝ) : ℂ) * (star z1 * z2) := by
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    have : (((Real.sqrt α)⁻¹ : ℝ) : ℂ) * (((Real.sqrt α)⁻¹ : ℝ) : ℂ) = ((α⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hsqrt_inv]
    linear_combination ((starRingEnd ℂ) z1 * z2) * this
  have huhat : (star u_hat ⬝ᵥ u_hat).re = 1 := by
    have hsum_top : Mi i0 + Mi i1 = α := by have := hsplitR Mi; dsimp only [α]; linarith
    have h1 : (star u_hat ⬝ᵥ u_hat).re = α⁻¹ * (Mi i0 + Mi i1) := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, u_hat, Mi, rowU1, Pi.star_apply,
        hscale_prod, Complex.re_sum, Complex.add_re, Complex.re_ofReal_mul, ← Finset.mul_sum, hi2_0, hi2_1]
    rw [h1, hsum_top, inv_mul_cancel₀ hα_pos.ne']
  have hvhat : (star v_hat ⬝ᵥ v_hat).re = 1 := by
    have hsum_v : ∑ i : Fin N, (star (rowV1 i) ⬝ᵥ rowV1 i).re = 1 := by
      simpa only [rowV1, dotProduct, Fintype.sum_prod_type, Pi.star_apply, Complex.re_sum] using hv1
    have hsum_vS : ∑ i ∈ S, (star (rowV1 i) ⬝ᵥ rowV1 i).re = M_mass :=
      Finset.sum_congr rfl fun i hi => hrow1_norm_eq i (Finset.mem_filter.mp hi).2
    have hsum_top : (star (rowV1 i0) ⬝ᵥ rowV1 i0).re + (star (rowV1 i1) ⬝ᵥ rowV1 i1).re = α := by
      have := hsplitR (fun i => (star (rowV1 i) ⬝ᵥ rowV1 i).re); dsimp only [α]; linarith
    have h1 : (star v_hat ⬝ᵥ v_hat).re =
        α⁻¹ * ((star (rowV1 i0) ⬝ᵥ rowV1 i0).re + (star (rowV1 i1) ⬝ᵥ rowV1 i1).re) := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, v_hat, rowV1, Pi.star_apply,
        hscale_prod, Complex.re_sum, Complex.add_re, Complex.re_ofReal_mul, ← Finset.mul_sum, hi2_0, hi2_1]
    rw [h1, hsum_top, inv_mul_cancel₀ hα_pos.ne']
  have huvhat : star u_hat ⬝ᵥ v_hat = 0 := by
    have h1 : star u_hat ⬝ᵥ v_hat = ((α⁻¹ : ℝ) : ℂ) * (star (rowU1 i0) ⬝ᵥ rowV1 i0 + star (rowU1 i1) ⬝ᵥ rowV1 i1) := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, u_hat, v_hat, rowU1, rowV1,
        Pi.star_apply, hscale_prod, ← Finset.mul_sum, hi2_0, hi2_1]
    rw [h1, hrow1_orth i0, hrow1_orth i1, add_zero, mul_zero]
  let K_hat : State 2 M := vecMulVec u_hat (star u_hat) + vecMulVec v_hat (star v_hat)
  have hTrB_Khat_psd : (TrB K_hat).PosSemidef := by
    have h1 : TrB K_hat = ∑ j : Fin M,
        (vecMulVec (fun a => u_hat (a, j)) (star fun a => u_hat (a, j)) +
         vecMulVec (fun a => v_hat (a, j)) (star fun a => v_hat (a, j))) := by
      ext a c; simp [TrB, K_hat, Matrix.sum_apply, vecMulVec_apply]
    rw [h1]
    exact Matrix.posSemidef_sum Finset.univ fun j _ =>
      (posSemidef_vecMulVec_self_star _).add (posSemidef_vecMulVec_self_star _)
  have hTrB_Khat_tr : (TrB K_hat).trace.re = 2 := by
    have h1 : (TrB K_hat).trace = K_hat.trace := by simp [TrB, Matrix.trace, Fintype.sum_prod_type]
    rw [h1]; dsimp only [K_hat]
    rw [trace_add, trace_vecMulVec, trace_vecMulVec, dotProduct_comm u_hat, dotProduct_comm v_hat,
      Complex.add_re, huhat, hvhat]; norm_num
  obtain ⟨Q2, d, hQ2u, hd0, hd1, hQ2_00, hQ2_01⟩ := diag_2x2_ordered hTrB_Khat_psd hTrB_Khat_tr
  let Q2I : State 2 M := Q2 ⊗ₖ (1 : Sq M)
  have hQ2I_mul : Q2I * Q2Iᴴ = 1 := by
    dsimp only [Q2I]
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      show Q2 * Q2ᴴ = 1 from mem_unitaryGroup_iff.mp hQ2u, one_kronecker_one]
  let Y : State 2 M := Q2Iᴴ * Y_raw * Q2I
  let u' : Fin 2 × Fin M → ℂ := Q2Iᴴ *ᵥ u_hat
  let v' : Fin 2 × Fin M → ℂ := Q2Iᴴ *ᵥ v_hat
  let K' : State 2 M := vecMulVec u' (star u') + vecMulVec v' (star v')
  have hY_bp : IsProductPositive Y := (bp_conj_first hYraw_bp hQ2u).1
  have hY_tr : Y.trace.re = 1 := by rw [(bp_conj_first hYraw_bp hQ2u).2]; exact hYraw_tr
  have hdot_rot2 (a b : Fin 2 × Fin M → ℂ) : star (Q2Iᴴ *ᵥ a) ⬝ᵥ (Q2Iᴴ *ᵥ b) = star a ⬝ᵥ b := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, hQ2I_mul, one_mulVec]
  have hu' : (star u' ⬝ᵥ u').re = 1 := by rw [hdot_rot2]; exact huhat
  have hv' : (star v' ⬝ᵥ v').re = 1 := by rw [hdot_rot2]; exact hvhat
  have huv' : star u' ⬝ᵥ v' = 0 := by rw [hdot_rot2]; exact huvhat
  have hK'_conj : K' = Q2Iᴴ * K_hat * Q2I := by
    have hvv (x : Fin 2 × Fin M → ℂ) : vecMulVec (Q2Iᴴ *ᵥ x) (star (Q2Iᴴ *ᵥ x)) = Q2Iᴴ * vecMulVec x (star x) * Q2I := by
      ext p q
      simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Pi.star_apply,
        conjTranspose_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    dsimp only [K', K_hat, u', v']; rw [Matrix.mul_add, Matrix.add_mul, hvv u_hat, hvv v_hat]
  have hTrB_K' : TrB K' = Q2ᴴ * TrB K_hat * Q2 := by rw [hK'_conj, TrB_conj_first]
  have hK'00 : (TrB K' 0 0).re = 1 + d := by rw [hTrB_K']; exact hQ2_00
  have hK'01 : TrB K' 0 1 = 0 := by rw [hTrB_K']; exact hQ2_01
  let m_val : ℝ := blockTr Y 0
  let S_val : ℝ := (Y * K').trace.re
  have hm0 : 0 ≤ m_val := blockTr_pos hY_bp 0
  have hm_sum : m_val + blockTr Y 1 = 1 := by
    simpa only [m_val, blockTr, piece, Matrix.trace, Matrix.diag, Fintype.sum_prod_type,
      Fin.sum_univ_two, Complex.re_sum, Complex.add_re] using hY_tr
  have hm1 : m_val ≤ 1 := by linarith [blockTr_pos hY_bp 1]
  have hS_bound : ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → S_val - b * ((2 * m_val - 1) * d) ≤ aOpt b d := by
    intro b hb0 hb1
    have h := bp_interp_2xm hM hd0 hd1 hb0 hb1 hu' hv' huv' hK'00 hK'01 hY_bp
    dsimp only at h
    have hrhs : (Y * ((((aOpt b d : ℝ) : ℂ) • (1 : Sq 2) + ((b * d : ℝ) : ℂ) • diagonal ![1, -1]) ⊗ₖ
        (1 : Sq M))).trace.re = aOpt b d + b * ((2 * m_val - 1) * d) := by
      rw [Matrix.trace_mul_comm, trace_kron_one_mul]
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul,
        smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
      have ht1 : (TrB Y).trace.re = 1 := by
        simpa only [TrB, Matrix.trace, Matrix.diag, Fintype.sum_prod_type] using hY_tr
      have ht2 : (diagonal ![(1 : ℂ), -1] * TrB Y).trace.re = 2 * m_val - 1 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply,
          ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
          Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add,
          neg_mul, Complex.add_re, Complex.neg_re, TrB_diag_re]
        dsimp only [m_val]; linarith [hm_sum]
      rw [ht1, ht2]; ring
    dsimp only [S_val]; linarith
  -- Embed `Q2` into `U(N)` on rows `{0, 1}`!
  let Qblk : Sq N := embedQ2 (N := N) Q2
  have hQblk_u : Qblk ∈ unitaryGroup (Fin N) ℂ := embedQ2_unitary hN hQ2u
  let QBI : State N M := Qblk ⊗ₖ (1 : Sq M)
  have hQBI_mul : QBI * QBIᴴ = 1 := by
    dsimp only [QBI]
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      show Qblk * Qblkᴴ = 1 from mem_unitaryGroup_iff.mp hQblk_u, one_kronecker_one]
  let W2 : State N M := QBIᴴ * W1 * QBI
  let u2 : Fin N × Fin M → ℂ := QBIᴴ *ᵥ u1
  let v2 : Fin N × Fin M → ℂ := QBIᴴ *ᵥ v1
  let K2 : State N M := vecMulVec u2 (star u2) + vecMulVec v2 (star v2)
  have hW2_bp : IsProductPositive W2 := (bp_conj_first hW1_bp hQblk_u).1
  have hdot_rotB (a b : Fin N × Fin M → ℂ) : star (QBIᴴ *ᵥ a) ⬝ᵥ (QBIᴴ *ᵥ b) = star a ⬝ᵥ b := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, hQBI_mul, one_mulVec]
  have hu2 : (star u2 ⬝ᵥ u2).re = 1 := by rw [hdot_rotB]; exact hu1
  have hv2 : (star v2 ⬝ᵥ v2).re = 1 := by rw [hdot_rotB]; exact hv1
  have huv2 : star u2 ⬝ᵥ v2 = 0 := by rw [hdot_rotB]; exact huv1
  have hK2_conj : K2 = QBIᴴ * K1 * QBI := by
    have hvv (x : Fin N × Fin M → ℂ) : vecMulVec (QBIᴴ *ᵥ x) (star (QBIᴴ *ᵥ x)) = QBIᴴ * vecMulVec x (star x) * QBI := by
      ext p q
      simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Pi.star_apply,
        conjTranspose_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    dsimp only [K2, K1, u2, v2]; rw [Matrix.mul_add, Matrix.add_mul, hvv u1, hvv v1]
  have hW2K2_re : (W2 * K2).trace.re = R := by
    rw [hK2_conj]
    have h1 : W2 * (QBIᴴ * K1 * QBI) = QBIᴴ * (W1 * K1) * QBI := by
      dsimp only [W2]
      calc QBIᴴ * W1 * QBI * (QBIᴴ * K1 * QBI)
          = QBIᴴ * W1 * (QBI * QBIᴴ) * K1 * QBI := by simp only [Matrix.mul_assoc]
        _ = QBIᴴ * (W1 * K1) * QBI := by rw [hQBI_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_cycle, hQBI_mul, Matrix.one_mul, hW1K1_re]
  have hu2_top (a : Fin 2) (j : Fin M) : u2 (i2 a, j) = ((Real.sqrt α : ℝ) : ℂ) * u' (a, j) := by
    dsimp only [u2, u', QBI, Qblk, Q2I]
    rw [embedQ2_vec_top hN Q2 u1 a j, mulVec_kron_one_conj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [u_hat]
    have hmul : ((Real.sqrt α : ℝ) : ℂ) * (((Real.sqrt α)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hα_pos).ne', Complex.ofReal_one]
    linear_combination (star (Q2 c a) * u1 (i2 c, j)) * hmul.symm
  have hv2_top (a : Fin 2) (j : Fin M) : v2 (i2 a, j) = ((Real.sqrt α : ℝ) : ℂ) * v' (a, j) := by
    dsimp only [v2, v', QBI, Qblk, Q2I]
    rw [embedQ2_vec_top hN Q2 v1 a j, mulVec_kron_one_conj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [v_hat]
    have hmul : ((Real.sqrt α : ℝ) : ℂ) * (((Real.sqrt α)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hα_pos).ne', Complex.ofReal_one]
    linear_combination (star (Q2 c a) * v1 (i2 c, j)) * hmul.symm
  have hW2_top_piece (a c : Fin 2) : piece W2 (i2 a) (i2 c) = (α : ℂ) • piece Y a c := by
    have h1 := embedQ2_top_piece hN Q2 W1 a c
    dsimp only at h1
    change piece W2 (i2 a) (i2 c) = piece (Q2Iᴴ * Y0 * Q2I) a c at h1
    rw [h1]
    have hY_eq : Y = ((α⁻¹ : ℝ) : ℂ) • (Q2Iᴴ * Y0 * Q2I) := by
      dsimp only [Y, Y_raw]; rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hY_eq]; ext j l
    simp only [piece, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hα_pos.ne', Complex.ofReal_one, one_mul]
  have hW2_neu (i : Fin N) (hi : 2 ≤ i.val) : blockTr W2 i = Mi i := by
    rw [show blockTr W2 i = blockTr W1 i from embedQ2_neu_blk Q2 W1 i hi, hblk_eq_Mi i hi]
  have hW2_blk0 : blockTr W2 i0 = α * m_val := by
    have h := congrArg (fun X => X.trace.re) (hW2_top_piece 0 0)
    rw [hi2_0] at h
    simpa only [blockTr, m_val, trace_smul, smul_eq_mul, Complex.re_ofReal_mul] using h
  have hW2_blk1 : blockTr W2 i1 = α * (1 - m_val) := by
    have h := congrArg (fun X => X.trace.re) (hW2_top_piece 1 1)
    rw [hi2_1] at h
    have h1 : blockTr Y 1 = 1 - m_val := by linarith [hm_sum]
    have h2 : blockTr W2 i1 = α * blockTr Y 1 := by
      simpa only [blockTr, trace_smul, smul_eq_mul, Complex.re_ofReal_mul] using h
    rw [h2, h1]
  -- If `M_mass = 0`, `R = S_val ≤ cConst`, contradiction!
  by_cases hM0 : M_mass = 0
  · have hα1 : α = 1 := by dsimp only [α]; linarith
    have hS_le_c : S_val ≤ cConst := by
      have h0 := hS_bound 0 le_rfl (by norm_num)
      linarith [aOpt_zero_le_cConst (d := d)]
    have hMj0 (i : Fin N) (hi : i ∈ S) : Mi i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hMi_nn k).mp hM0 i hi
    have hzero_vec (x : Fin M → ℂ) (hx : (star x ⬝ᵥ x).re = 0) : x = 0 := by
      rw [norm_sq_eq_dot_re] at hx; funext j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖x k‖).mp hx j (mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
    have hu2_neu0 (i : Fin N) (hi : 2 ≤ i.val) (j : Fin M) : u2 (i, j) = 0 ∧ v2 (i, j) = 0 := by
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨mem_univ i, hi⟩
      have h1 : u2 (i, j) = rowU1 i j := embedQ2_vec_neu Q2 u1 i hi j
      have h2 : v2 (i, j) = rowV1 i j := embedQ2_vec_neu Q2 v1 i hi j
      have hru : rowU1 i = 0 := hzero_vec _ (hMj0 i hiS)
      have hrv : rowV1 i = 0 := hzero_vec _ (by rw [hrow1_norm_eq i hi]; exact hMj0 i hiS)
      rw [h1, h2, hru, hrv]; exact ⟨rfl, rfl⟩
    have hRS : R = S_val := by
      rw [← hW2K2_re]
      have hsum_top : (W2 * K2).trace.re = ∑ a : Fin 2, ∑ c : Fin 2,
          ((star (fun j => u2 (i2 a, j)) ⬝ᵥ piece W2 (i2 a) (i2 c) *ᵥ (fun j => u2 (i2 c, j))).re +
           (star (fun j => v2 (i2 a, j)) ⬝ᵥ piece W2 (i2 a) (i2 c) *ᵥ (fun j => v2 (i2 c, j))).re) := by
        dsimp only [K2]; rw [tr_rank2_form]
        simp only [dotProduct, mulVec, Fintype.sum_prod_type, piece, Pi.star_apply,
          Complex.re_sum, Finset.mul_sum, Finset.sum_add_distrib]
        have hkill (f : Fin N → ℝ) (hf : ∀ i : Fin N, 2 ≤ i.val → f i = 0) :
            ∑ i : Fin N, f i = ∑ a : Fin 2, f (i2 a) := by
          rw [hsplitR, Fin.sum_univ_two, Finset.sum_eq_zero fun i hi => hf i (Finset.mem_filter.mp hi).2, add_zero]; rfl
        congr 1
        · rw [hkill _ fun i hi => by simp [fun j => (hu2_neu0 i hi j).1]]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm, hkill _ fun k hk => by simp [fun l => (hu2_neu0 k hk l).1]]
        · rw [hkill _ fun i hi => by simp [fun j => (hu2_neu0 i hi j).2]]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm, hkill _ fun k hk => by simp [fun l => (hu2_neu0 k hk l).2]]
      have hS_exp : S_val = ∑ a : Fin 2, ∑ c : Fin 2,
          ((star (fun j => u' (a, j)) ⬝ᵥ piece Y a c *ᵥ (fun j => u' (c, j))).re +
           (star (fun j => v' (a, j)) ⬝ᵥ piece Y a c *ᵥ (fun j => v' (c, j))).re) := by
        dsimp only [S_val, K']; rw [tr_rank2_form]
        simp only [dotProduct, mulVec, Fintype.sum_prod_type, piece, Pi.star_apply,
          Complex.re_sum, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1 <;> (refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm])
      rw [hsum_top, hS_exp]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      have hu2_eq (r : Fin 2) : (fun j => u2 (i2 r, j)) = fun j => u' (r, j) := by
        funext j; rw [hu2_top, hα1, Real.sqrt_one, Complex.ofReal_one, one_mul]
      have hv2_eq (r : Fin 2) : (fun j => v2 (i2 r, j)) = fun j => v' (r, j) := by
        funext j; rw [hv2_top, hα1, Real.sqrt_one, Complex.ofReal_one, one_mul]
      rw [hW2_top_piece, hα1, Complex.ofReal_one, one_smul, hu2_eq a, hu2_eq c, hv2_eq a, hv2_eq c]
    linarith
  -- Interior case `0 < M_mass < 1`: rotate `(u2, v2)` to `(u3, v3)` and invoke `interior_contradiction_top2`!
  have hM_pos : 0 < M_mass := lt_of_le_of_ne hM_nn (Ne.symm hM0)
  have hneu2_orth (i : Fin N) (hi : 2 ≤ i.val) :
      star (fun j => u2 (i, j)) ⬝ᵥ (fun j => v2 (i, j)) = 0 := by
    rw [show (fun j => u2 (i, j)) = rowU1 i from funext fun j => embedQ2_vec_neu Q2 u1 i hi j,
      show (fun j => v2 (i, j)) = rowV1 i from funext fun j => embedQ2_vec_neu Q2 v1 i hi j]
    exact hrow1_orth i
  have hneu2_u (i : Fin N) (hi : 2 ≤ i.val) :
      (star (fun j => u2 (i, j)) ⬝ᵥ (fun j => u2 (i, j))).re = Mi i := by
    rw [show (fun j => u2 (i, j)) = rowU1 i from funext fun j => embedQ2_vec_neu Q2 u1 i hi j]
  have hneu2_v (i : Fin N) (hi : 2 ≤ i.val) :
      (star (fun j => v2 (i, j)) ⬝ᵥ (fun j => v2 (i, j))).re = Mi i := by
    rw [show (fun j => v2 (i, j)) = rowV1 i from funext fun j => embedQ2_vec_neu Q2 v1 i hi j]
    exact hrow1_norm_eq i hi
  obtain ⟨u3, v3, hu3, hv3, _huv3, hK3_eq, hrow3_orth, hrow3_neu⟩ :=
    orth_rotate_pair hN hu2 hv2 huv2 Mi hneu2_orth hneu2_u hneu2_v
  have hrow3_i0_sum : (star (fun j => u3 (i0, j)) ⬝ᵥ (fun j => u3 (i0, j))).re +
      (star (fun j => v3 (i0, j)) ⬝ᵥ (fun j => v3 (i0, j))).re = α * (1 + d) := by
    have h1 : (TrB K2 i0 i0).re = α * (1 + d) := by
      have h2 : TrB K2 i0 i0 = (α : ℂ) * TrB K' 0 0 := by
        simp only [TrB, K2, K', Matrix.add_apply, vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hu_eq : u2 (i0, j) = ((Real.sqrt α : ℝ) : ℂ) * u' (0, j) := hu2_top 0 j
        have hv_eq : v2 (i0, j) = ((Real.sqrt α : ℝ) : ℂ) * v' (0, j) := hv2_top 0 j
        rw [hu_eq, hv_eq]
        have hs : ((Real.sqrt α : ℝ) : ℂ) * star ((Real.sqrt α : ℝ) : ℂ) = (α : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hα_pos.le]
        simp only [star_mul]
        linear_combination (u' (0, j) * star (u' (0, j)) + v' (0, j) * star (v' (0, j))) * hs
      rw [h2, Complex.re_ofReal_mul, hK'00]
    have h2 : (TrB K2 i0 i0).re = (star (fun j => u3 (i0, j)) ⬝ᵥ (fun j => u3 (i0, j))).re +
        (star (fun j => v3 (i0, j)) ⬝ᵥ (fun j => v3 (i0, j))).re := by
      dsimp only [K2]; rw [← hK3_eq]
      simp only [TrB, Matrix.add_apply, vecMulVec_apply, Pi.star_apply, Complex.re_sum,
        Complex.add_re, Finset.sum_add_distrib, dotProduct]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ => congrArg Complex.re (mul_comm _ _)
    linarith
  have htop_blk :
      let blk (a c : Fin N) : ℝ :=
        (star (fun j => u3 (a, j)) ⬝ᵥ piece W2 a c *ᵥ (fun j => u3 (c, j))).re +
        (star (fun j => v3 (a, j)) ⬝ᵥ piece W2 a c *ᵥ (fun j => v3 (c, j))).re
      blk i0 i0 + blk i0 i1 + blk i1 i0 + blk i1 i1 = α ^ 2 * S_val := by
    intro blk
    have hterm (a c : Fin N) : blk a c = (piece W2 a c * piece K2 c a).trace.re := by
      dsimp only [K2]; rw [← hK3_eq]
      have htr_v (x : Fin N × Fin M → ℂ) :
          (piece W2 a c * piece (vecMulVec x (star x)) c a).trace =
            star (fun j => x (a, j)) ⬝ᵥ piece W2 a c *ᵥ (fun j => x (c, j)) := by
        have hp : piece (vecMulVec x (star x)) c a =
            vecMulVec (fun j => x (c, j)) (star fun j => x (a, j)) := by ext j l; rfl
        rw [hp, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
      have hpiece_add : piece (vecMulVec u3 (star u3) + vecMulVec v3 (star v3)) c a =
          piece (vecMulVec u3 (star u3)) c a + piece (vecMulVec v3 (star v3)) c a := by ext j l; rfl
      rw [hpiece_add, mul_add, trace_add, htr_v u3, htr_v v3, Complex.add_re]
    have h1 : blk i0 i0 + blk i0 i1 + blk i1 i0 + blk i1 i1 =
        ∑ a : Fin 2, ∑ c : Fin 2, (piece W2 (i2 a) (i2 c) * piece K2 (i2 c) (i2 a)).trace.re := by
      simp only [Fin.sum_univ_two, hterm, hi2_0, hi2_1]; ring
    have hK2_top (c a : Fin 2) : piece K2 (i2 c) (i2 a) = (α : ℂ) • piece K' c a := by
      ext j l
      simp only [piece, K2, K', Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, Pi.star_apply,
        smul_eq_mul, hu2_top, hv2_top, star_mul]
      have hs : ((Real.sqrt α : ℝ) : ℂ) * star ((Real.sqrt α : ℝ) : ℂ) = (α : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hα_pos.le]
      linear_combination (u' (c, j) * star (u' (a, l)) + v' (c, j) * star (v' (a, l))) * hs
    have hS_tr : S_val = ∑ a : Fin 2, ∑ c : Fin 2, (piece Y a c * piece K' c a).trace.re := by
      dsimp only [S_val]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, piece, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
    rw [h1, hS_tr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hW2_top_piece a c, hK2_top c a, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      trace_smul, smul_eq_mul, ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul]
  exact interior_contradiction_top2 hN hM hW2_bp hu3 hv3 hMi_nn hR_gt hM_pos hα_pos
    (by dsimp only [α]; ring) hd0 hd1 hm0 hm1 hS_bound rfl hW2_neu hW2_blk0 hW2_blk1
    hrow3_orth hrow3_neu hrow3_i0_sum (by rw [hK3_eq]; exact hW2K2_re.symm) htop_blk

end TwoLargestAllDims
end OpenQuantumProblem15
