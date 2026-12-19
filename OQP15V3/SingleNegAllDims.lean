module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.SingleNegHelpers

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix Finset

namespace OpenQuantumProblem15
namespace SingleNegAllDims

open PurityContact Blocks NeutralLines TwoLargestAllDims TwoDipAllDims SingleNegHelpers
  GurvitsBarnum.Contr

/-! ## Section 1: Auxiliary Helpers (Zero-Trace BP, Rank-2 Projector Decomposition, Reversal) -/

private lemma bp_diag_nonneg {n m : ℕ} {W : State n m} (hW : IsProductPositive W)
    (i : Fin n) (j : Fin m) : 0 ≤ (W (i, j) (i, j)).re := by
  let ei : Fin n → ℂ := Pi.single i (1 : ℂ)
  let ej : Fin m → ℂ := Pi.single j (1 : ℂ)
  have h := hW.2 ei ej
  have heq : (fun p : Fin n × Fin m => ei p.1 * ej p.2) = Pi.single (i, j) (1 : ℂ) := by
    funext ⟨a, b⟩; by_cases ha : a = i <;> by_cases hb : b = j <;> simp [ei, ej, ha, hb]
  rw [heq] at h; simpa [dotProduct, mulVec, Pi.single_apply] using h

private lemma bp_trace_re_nonneg {n m : ℕ} {W : State n m} (hW : IsProductPositive W) :
    0 ≤ W.trace.re := by
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Fintype.sum_prod_type]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => bp_diag_nonneg hW i j

private lemma bp_eq_zero_of_trace_re_eq_zero {n m : ℕ} {W : State n m} (hW : IsProductPositive W)
    (htr : W.trace.re = 0) : W = 0 := by
  have hF := bp_frobenius_sq_le_trace_sq W hW
  rw [htr, zero_pow two_ne_zero] at hF
  have hF2 : F2 W = (W * W).trace.re := by
    rw [← F2_trace, hW.1.eq]
  have h0 : F2 W = 0 := le_antisymm (by linarith only [hF, hF2])
    (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => sq_nonneg ‖W p q‖)
  ext p q
  have hp := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => sq_nonneg ‖W a b‖).mp h0 p (mem_univ p)
  have hpq := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg ‖W p b‖).mp hp q (mem_univ q)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hpq)

private lemma bp_smul_pos {n m : ℕ} {W : State n m} (hW : IsProductPositive W)
    {c : ℝ} (hc : 0 ≤ c) : IsProductPositive ((c : ℂ) • W) := by
  refine ⟨?_, fun a b => ?_⟩
  · rw [IsHermitian, conjTranspose_smul, hW.1.eq, Complex.star_def, Complex.conj_ofReal]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_nonneg hc (hW.2 a b)

/-- Every rank-2 orthogonal projector `P` decomposes as `|u⟩⟨u| + |v⟩⟨v|` for orthonormal `u, v`. -/
private lemma rank2_proj_decomp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hPh : P.IsHermitian) (hPid : P * P = P) (hPtr : P.trace = 2) :
    ∃ u v : ι → ℂ,
      (star u ⬝ᵥ u).re = 1 ∧ (star v ⬝ᵥ v).re = 1 ∧ star u ⬝ᵥ v = 0 ∧
      P = vecMulVec u (star u) + vecMulVec v (star v) := by
  obtain ⟨Q, d, hQhQ, hdiag⟩ := exists_cdiag_of_isHermitian hPh
  have hQconj : Qᴴ * P * Q = diagonal (fun i => (d i : ℂ)) := by
    rw [hdiag, cdiag]
    calc Qᴴ * (Q * diagonal (fun i => (d i : ℂ)) * Qᴴ) * Q
        = (Qᴴ * Q) * diagonal (fun i => (d i : ℂ)) * (Qᴴ * Q) := by simp only [Matrix.mul_assoc]
      _ = diagonal (fun i => (d i : ℂ)) := by rw [hQhQ, Matrix.one_mul, Matrix.mul_one]
  have hd01 (i : ι) : d i = 0 ∨ d i = 1 := by
    have hsq : diagonal (fun j => (d j : ℂ)) * diagonal (fun j => (d j : ℂ)) =
        diagonal (fun j => (d j : ℂ)) := by
      rw [← hQconj]
      calc (Qᴴ * P * Q) * (Qᴴ * P * Q) = Qᴴ * P * (Q * Qᴴ) * P * Q := by simp only [Matrix.mul_assoc]
        _ = Qᴴ * (P * P) * Q := by rw [mul_conjTranspose_eq_one_any hQhQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Qᴴ * P * Q := by rw [hPid]
    have hi := congrArg Complex.re (congrFun (congrFun hsq i) i)
    simp only [diagonal_mul_diagonal, diagonal_apply, ↓reduceIte, ← Complex.ofReal_mul, Complex.ofReal_re] at hi
    rcases mul_eq_zero.mp (show d i * (d i - 1) = 0 by linarith only [hi]) with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (by linarith only [h1])
  let S : Finset ι := Finset.univ.filter (fun i => d i = 1)
  have hScard : S.card = 2 := by
    have htr : ∑ i : ι, d i = 2 := by
      have h1 : (Qᴴ * P * Q).trace = P.trace := by
        rw [Matrix.trace_mul_cycle, mul_conjTranspose_eq_one_any hQhQ, Matrix.one_mul]
      rw [hQconj, hPtr] at h1
      have hre := congrArg Complex.re h1
      simpa [trace_diagonal, Complex.re_sum] using hre
    have hsum : ∑ i : ι, d i = (S.card : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => d i = 1)]
      have h1 : ∑ i ∈ S, d i = (S.card : ℝ) := by
        calc ∑ i ∈ S, d i = ∑ _ ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
          _ = (S.card : ℝ) := by simp
      have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ d i = 1), d i = 0 :=
        Finset.sum_eq_zero fun i hi => (hd01 i).resolve_right (Finset.mem_filter.mp hi).2
      dsimp only [S] at h1 ⊢; linarith only [h1, h2]
    exact_mod_cast (show (S.card : ℝ) = (2 : ℝ) by linarith only [htr, hsum])
  obtain ⟨k1, k2, h12, hS_eq⟩ := Finset.card_eq_two.mp hScard
  let u : ι → ℂ := fun p => Q p k1
  let v : ι → ℂ := fun p => Q p k2
  have hcol_dot (a c : ι) : star (fun p => Q p a) ⬝ᵥ (fun p => Q p c) = if a = c then 1 else 0 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, dotProduct, Matrix.one_apply] using
      congrFun (congrFun hQhQ a) c
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · rw [show star u ⬝ᵥ u = 1 by simpa [u] using hcol_dot k1 k1, Complex.one_re]
  · rw [show star v ⬝ᵥ v = 1 by simpa [v] using hcol_dot k2 k2, Complex.one_re]
  · simpa [u, v, h12] using hcol_dot k1 k2
  · rw [hdiag, cdiag]; ext a c
    rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
    have hval (i : ι) : d i = if i = k1 ∨ i = k2 then 1 else 0 := by
      by_cases hi : i ∈ S
      · have hmem : i = k1 ∨ i = k2 := by rw [hS_eq] at hi; simpa using hi
        simp only [hmem, ↓reduceIte]; exact (Finset.mem_filter.mp hi).2
      · have hnot : ¬ (i = k1 ∨ i = k2) := by rw [hS_eq] at hi; simpa using hi
        simp only [hnot, ↓reduceIte]
        exact (hd01 i).resolve_right (fun h1 => hi (Finset.mem_filter.mpr ⟨mem_univ i, h1⟩))
    have hsplit : ∑ i : ι, Q a i * (d i : ℂ) * Qᴴ i c =
        Q a k1 * (d k1 : ℂ) * Qᴴ k1 c + Q a k2 * (d k2 : ℂ) * Qᴴ k2 c := by
      rw [Finset.sum_eq_add k1 k2 h12]
      · rintro i _ ⟨hi1, hi2⟩; rw [hval i]; simp [hi1, hi2]
      · intro h; exact absurd (mem_univ k1) h
      · intro h; exact absurd (mem_univ k2) h
    rw [hsplit, hval k1, hval k2]
    simp [u, v, vecMulVec_apply, conjTranspose_apply, Matrix.add_apply]

/-- Rank-2 projector built from an orthonormal pair `u, v`. -/
private lemma rank2_proj_of_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u v : ι → ℂ} (hu : (star u ⬝ᵥ u).re = 1) (hv : (star v ⬝ᵥ v).re = 1) (huv : star u ⬝ᵥ v = 0) :
    let P : Matrix ι ι ℂ := vecMulVec u (star u) + vecMulVec v (star v)
    P.IsHermitian ∧ P * P = P ∧ P.trace = 2 := by
  intro P
  have huu : star u ⬝ᵥ u = 1 := by rw [dot_self_eq_re, hu, Complex.ofReal_one]
  have hvv : star v ⬝ᵥ v = 1 := by rw [dot_self_eq_re, hv, Complex.ofReal_one]
  have hvu : star v ⬝ᵥ u = 0 := by rw [dot_conj_symm_any, huv, star_zero]
  have hmul (a b c d : ι → ℂ) : vecMulVec a (star b) * vecMulVec c (star d) =
      (star b ⬝ᵥ c) • vecMulVec a (star d) := by
    ext p q; simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
      smul_eq_mul, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by ring
  refine ⟨(posSemidef_vecMulVec_self_star u).isHermitian.add (posSemidef_vecMulVec_self_star v).isHermitian,
    ?_, ?_⟩
  · dsimp only [P]
    rw [add_mul, mul_add, mul_add, hmul, hmul, hmul, hmul, huu, hvv, huv, hvu]; simp
  · dsimp only [P]
    rw [trace_add, trace_vecMulVec, trace_vecMulVec, dotProduct_comm u, dotProduct_comm v, huu, hvv]
    norm_num

/-- Boundary bound at `n_neg = 0` or `t = √2 - 1`: `(1 - t²) (Re ⟨u, W u⟩ + Re ⟨v, W v⟩) ≤ 1`. -/
private lemma single_neg_bdry_left {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    {W : State N M} (hW : IsProductPositive W) (hWtr : W.trace.re = 1)
    {u v : Fin N × Fin M → ℂ} (hu : (star u ⬝ᵥ u).re = 1) (hv : (star v ⬝ᵥ v).re = 1)
    (huv : star u ⬝ᵥ v = 0) {t : ℝ} (htlo : Real.sqrt 2 - 1 ≤ t) (hthi : t ≤ 1) :
    (1 - t ^ 2) * ((star u ⬝ᵥ W *ᵥ u).re + (star v ⬝ᵥ W *ᵥ v).re) ≤ 1 := by
  let P : State N M := vecMulVec u (star u) + vecMulVec v (star v)
  have hP := rank2_proj_of_orthonormal hu hv huv
  have hT2 := bp_two_largest_eig_sum_all_dims_proof N M hN hM W hW hWtr P hP.1 hP.2.1 hP.2.2
  have hWP : (W * P).trace.re = (star u ⬝ᵥ W *ᵥ u).re + (star v ⬝ᵥ W *ᵥ v).re := by
    dsimp only [P]
    rw [mul_add, trace_add, mul_vecMulVec, mul_vecMulVec, trace_vecMulVec, trace_vecMulVec,
      dotProduct_comm (W *ᵥ u), dotProduct_comm (W *ᵥ v), Complex.add_re]
  rw [hWP] at hT2
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have ha_nn : 0 ≤ 1 - t ^ 2 := by nlinarith only [htlo, hthi, hs2_ge]
  have ha_le : 1 - t ^ 2 ≤ 2 * (Real.sqrt 2 - 1) := by
    have hsq : (Real.sqrt 2 - 1) ^ 2 ≤ t ^ 2 := by nlinarith only [htlo, hs2_ge]
    nlinarith only [hsq, hs2]
  have hprod : 2 * (Real.sqrt 2 - 1) * ((1 + Real.sqrt 2) / 2) = 1 := by nlinarith only [hs2]
  have hstep1 := mul_le_mul_of_nonneg_left hT2 ha_nn
  have hstep2 := mul_le_mul_of_nonneg_right ha_le (show 0 ≤ (1 + Real.sqrt 2) / 2 by linarith only [hs2_ge])
  linarith only [hstep1, hstep2, hprod]

/-- Top-2 eigenvectors `U, V ⊥ Z` for any Hermitian `W` with `W *ᵥ Z = (-n_neg) • Z` (`n_neg > 0`)
and `W + n_neg |Z⟩⟨Z| ⪰ 0` when `Fintype.card ι ≥ 4`. -/
private lemma top2_eig_of_single_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 4 ≤ Fintype.card ι) {W : Matrix ι ι ℂ} (hWh : W.IsHermitian)
    {n_neg : ℝ} (hn : 0 < n_neg) {Z : ι → ℂ} (hZ : (star Z ⬝ᵥ Z).re = 1)
    (hWZ : W *ᵥ Z = (-(n_neg : ℂ)) • Z)
    (hR_psd : (W + (n_neg : ℂ) • vecMulVec Z (star Z)).PosSemidef) :
    ∃ (U V : ι → ℂ) (r s : ℝ),
      (star U ⬝ᵥ U).re = 1 ∧ (star V ⬝ᵥ V).re = 1 ∧ star U ⬝ᵥ V = 0 ∧
      star Z ⬝ᵥ U = 0 ∧ star Z ⬝ᵥ V = 0 ∧
      0 ≤ s ∧ s ≤ r ∧ W *ᵥ U = (r : ℂ) • U ∧ W *ᵥ V = (s : ℂ) • V ∧
      (W + (n_neg : ℂ) • vecMulVec Z (star Z) - (r : ℂ) • vecMulVec U (star U) -
        (s : ℂ) • vecMulVec V (star V)).PosSemidef ∧
      (∀ u v : ι → ℂ, (star u ⬝ᵥ u).re = 1 → (star v ⬝ᵥ v).re = 1 → star u ⬝ᵥ v = 0 →
        (star u ⬝ᵥ W *ᵥ u).re + (star v ⬝ᵥ W *ᵥ v).re ≤ r + s) := by
  let R : Matrix ι ι ℂ := W + (n_neg : ℂ) • vecMulVec Z (star Z)
  have hRZ : R *ᵥ Z = 0 := by
    dsimp only [R]; rw [Matrix.add_mulVec, Matrix.smul_mulVec, hWZ]
    have hPZ : vecMulVec Z (star Z) *ᵥ Z = Z := by
      funext p; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply]
      have h1 : ∑ k, Z p * star (Z k) * Z k = Z p * (star Z ⬝ᵥ Z) := by
        rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [Pi.star_apply]; ring
      rw [h1, dot_self_eq_re Z, hZ, Complex.ofReal_one, mul_one]
    rw [hPZ]; simp
  obtain ⟨Q, lam, hQhQ, hdiag⟩ := exists_cdiag_of_isHermitian hWh
  have hQQh : Q * Qᴴ = 1 := mul_conjTranspose_eq_one_any hQhQ
  have hcol_dot (a c : ι) : star (fun p => Q p a) ⬝ᵥ (fun p => Q p c) = if a = c then 1 else 0 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, dotProduct, Matrix.one_apply] using
      congrFun (congrFun hQhQ a) c
  have heig (k : ι) : W *ᵥ (fun p => Q p k) = (lam k : ℂ) • (fun p => Q p k) := by
    funext p
    have h1 : W * Q = Q * diagonal (fun i => (lam i : ℂ)) := by
      rw [hdiag, cdiag, Matrix.mul_assoc, Matrix.mul_assoc, hQhQ, Matrix.mul_one]
    have h2 := congrFun (congrFun h1 p) k
    rw [Matrix.mul_diagonal] at h2
    simpa [Matrix.mul_apply, mulVec, dotProduct, mul_comm] using h2
  -- Show there exists a unique `k0` with `lam k0 < 0`, and in fact `lam k0 = -n_neg`, `|q k0⟩⟨q k0| = |Z⟩⟨Z|`!
  have hform_W (p : ι → ℂ) : (star p ⬝ᵥ W *ᵥ p).re = ∑ k, lam k * ‖(Qᴴ *ᵥ p) k‖ ^ 2 := by
    rw [hdiag, cdiag]
    have h1 : star p ⬝ᵥ (Q * diagonal (fun i => (lam i : ℂ)) * Qᴴ) *ᵥ p =
        star (Qᴴ *ᵥ p) ⬝ᵥ diagonal (fun i => (lam i : ℂ)) *ᵥ (Qᴴ *ᵥ p) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        show star p ᵥ* Q = star (Qᴴ *ᵥ p) by rw [star_mulVec, conjTranspose_conjTranspose]]
    rw [h1]; simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show star ((Qᴴ *ᵥ p) k) * ((lam k : ℂ) * (Qᴴ *ᵥ p) k) =
      (lam k : ℂ) * (star ((Qᴴ *ᵥ p) k) * (Qᴴ *ᵥ p) k) by ring, Complex.re_ofReal_mul,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hdot_Q (a c : ι → ℂ) : star (Qᴴ *ᵥ a) ⬝ᵥ (Qᴴ *ᵥ c) = star a ⬝ᵥ c := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, hQQh, one_mulVec]
  -- Find `k0` with `(Qᴴ *ᵥ Z) k0 ≠ 0`!
  have hex_k0 : ∃ k0 : ι, (Qᴴ *ᵥ Z) k0 ≠ 0 := by
    by_contra! hall0
    have h0 : (star (Qᴴ *ᵥ Z) ⬝ᵥ (Qᴴ *ᵥ Z)).re = 0 := by
      rw [norm_sq_eq_dot_re]; exact Finset.sum_eq_zero fun k _ => by rw [hall0 k, norm_zero, zero_pow two_ne_zero]
    rw [hdot_Q, hZ] at h0; norm_num at h0
  obtain ⟨k0, hk0_nz⟩ := hex_k0
  have heig_Z (k : ι) : ((lam k + n_neg : ℝ) : ℂ) * (Qᴴ *ᵥ Z) k = 0 := by
    have h1 : star (fun p => Q p k) ⬝ᵥ W *ᵥ Z = (-(n_neg : ℂ)) * (Qᴴ *ᵥ Z) k := by
      rw [hWZ, dotProduct_smul, smul_eq_mul]; rfl
    have h2 : star (fun p => Q p k) ⬝ᵥ W *ᵥ Z = (lam k : ℂ) * (Qᴴ *ᵥ Z) k := by
      rw [dotProduct_mulVec, ← hWh.eq, ← star_mulVec, heig k, star_smul, smul_dotProduct, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal]; rfl
    push_cast; linear_combination h2.symm.trans h1
  have hlam_k0 : lam k0 = -n_neg := by
    have h0 := (mul_eq_zero.mp (heig_Z k0)).resolve_right hk0_nz
    have hre := congrArg Complex.re h0; rw [Complex.ofReal_re, Complex.zero_re] at hre; linarith only [hre]
  -- Every `k ≠ k0` has `lam k ≥ 0` (since `R = W + n_neg |Z⟩⟨Z| ⪰ 0` and `R *ᵥ Z = 0`)!
  have hother_nn (k : ι) (hk : k ≠ k0) : 0 ≤ lam k := by
    by_contra! hlt
    let q0 : ι → ℂ := fun p => Q p k0
    let q1 : ι → ℂ := fun p => Q p k
    let c0 := star Z ⬝ᵥ q0; let c1 := star Z ⬝ᵥ q1
    obtain ⟨α, β, hnz, horth⟩ : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ star Z ⬝ᵥ (α • q0 + β • q1) = 0 := by
      by_cases hc : c0 = 0 ∧ c1 = 0
      · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        change 1 * c0 + 0 * c1 = 0; rw [hc.1, hc.2]; ring
      · push Not at hc
        refine ⟨c1, -c0, by by_cases h0 : c0 = 0; exact Or.inl (hc h0); exact Or.inr (neg_ne_zero.mpr h0), ?_⟩
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        change c1 * c0 + -c0 * c1 = 0; ring
    let v := α • q0 + β • q1
    have hnn := (Complex.nonneg_iff.mp (hR_psd.dotProduct_mulVec_nonneg v)).1
    have hvZ : star v ⬝ᵥ vecMulVec Z (star Z) *ᵥ v = 0 := by
      have h1 : star v ⬝ᵥ vecMulVec Z (star Z) *ᵥ v = (star v ⬝ᵥ Z) * (star Z ⬝ᵥ v) := by
        simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply]
        calc ∑ a, star (v a) * ∑ b, Z a * star (Z b) * v b
            = ∑ a, ∑ b, (star (v a) * Z a) * (star (Z b) * v b) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          _ = (∑ a, star (v a) * Z a) * (∑ b, star (Z b) * v b) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      rw [h1, horth, mul_zero]
    have hvW : (star v ⬝ᵥ W *ᵥ v).re = ‖α‖ ^ 2 * lam k0 + ‖β‖ ^ 2 * lam k := by
      have hq00 : star q0 ⬝ᵥ q0 = 1 := by simpa [q0] using hcol_dot k0 k0
      have hq11 : star q1 ⬝ᵥ q1 = 1 := by simpa [q1] using hcol_dot k k
      have hq01 : star q0 ⬝ᵥ q1 = 0 := by simpa [q0, q1, hk.symm] using hcol_dot k0 k
      have hq10 : star q1 ⬝ᵥ q0 = 0 := by simpa [q0, q1, hk] using hcol_dot k k0
      have heig0 : W *ᵥ q0 = (lam k0 : ℂ) • q0 := heig k0
      have heig1 : W *ᵥ q1 = (lam k : ℂ) • q1 := heig k
      have h1 : star v ⬝ᵥ W *ᵥ v = (star α * α) * (lam k0 : ℂ) + (star β * β) * (lam k : ℂ) := by
        change star (α • q0 + β • q1) ⬝ᵥ W *ᵥ (α • q0 + β • q1) = _
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, heig0, heig1,
          star_add, star_smul, star_smul, add_dotProduct, dotProduct_add, dotProduct_add]
        simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hq00, hq11, hq01, hq10]; ring
      have hre := congrArg Complex.re h1
      simp only [Complex.add_re, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, Complex.ofReal_re] at hre
      exact hre
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, hvZ, smul_zero,
      add_zero, hvW] at hnn
    rcases hnz with hα | hβ
    · nlinarith only [hnn, mul_neg_of_pos_of_neg (sq_pos_of_pos (norm_pos_iff.mpr hα)) (by linarith only [hlam_k0, hn]),
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖β‖) hlt.le]
    · nlinarith only [hnn, mul_neg_of_pos_of_neg (sq_pos_of_pos (norm_pos_iff.mpr hβ)) hlt,
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖α‖) (by linarith only [hlam_k0, hn] : lam k0 ≤ 0)]
  -- Hence for every `k ≠ k0`, `lam k + n_neg > 0`, so `(Qᴴ *ᵥ Z) k = 0` (`star Z ⬝ᵥ col_k = 0`) and `|Z⟩⟨Z| = |col_k0⟩⟨col_k0|`!
  have hZ_orth (k : ι) (hk : k ≠ k0) : star Z ⬝ᵥ (fun p => Q p k) = 0 := by
    have hpos : 0 < lam k + n_neg := by linarith only [hother_nn k hk, hn]
    have h0 : (Qᴴ *ᵥ Z) k = 0 := (mul_eq_zero.mp (heig_Z k)).resolve_left (by exact_mod_cast hpos.ne')
    have hdot : star (fun p => Q p k) ⬝ᵥ Z = 0 := h0
    rw [dot_conj_symm_any (fun p => Q p k) Z, hdot, star_zero]
  have hPZ_eq : vecMulVec Z (star Z) = vecMulVec (fun p => Q p k0) (star fun p => Q p k0) := by
    have hZ_eq : Z = ((Qᴴ *ᵥ Z) k0) • (fun p => Q p k0) := by
      have h1 : Z = Q *ᵥ (Qᴴ *ᵥ Z) := by rw [mulVec_mulVec, hQQh, one_mulVec]
      funext p; conv_lhs => rw [h1]
      rw [mulVec, dotProduct, Finset.sum_eq_single k0 (fun k _ hk => by
        have h0 : (Qᴴ *ᵥ Z) k = 0 := by
          have := hZ_orth k hk
          rw [dot_conj_symm_any (fun p => Q p k) Z] at this
          exact star_eq_zero.mp this
        rw [h0, mul_zero]) (fun h => absurd (mem_univ k0) h)]
      simp [mul_comm]
    have hnorm1 : star ((Qᴴ *ᵥ Z) k0) * (Qᴴ *ᵥ Z) k0 = 1 := by
      have hsum : ∑ k : ι, ‖(Qᴴ *ᵥ Z) k‖ ^ 2 = 1 := by rw [← norm_sq_eq_dot_re, hdot_Q, hZ]
      rw [Finset.sum_eq_single k0 (fun k _ hk => by
        have h0 : (Qᴴ *ᵥ Z) k = 0 := by
          have := hZ_orth k hk; rw [dot_conj_symm_any (fun p => Q p k) Z] at this; exact star_eq_zero.mp this
        rw [h0, norm_zero, zero_pow two_ne_zero]) (fun h => absurd (mem_univ k0) h)] at hsum
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hsum, Complex.ofReal_one]
    ext a c
    conv_lhs => rw [hZ_eq]
    simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul]
    calc ((Qᴴ *ᵥ Z) k0 * Q a k0) * (star (Q c k0) * star ((Qᴴ *ᵥ Z) k0))
        = (star ((Qᴴ *ᵥ Z) k0) * (Qᴴ *ᵥ Z) k0) * (Q a k0 * star (Q c k0)) := by ring
      _ = Q a k0 * star (Q c k0) := by rw [hnorm1, one_mul]
  -- Pick top-2 eigenvalues `k1, k2` in `univ.erase k0` (nonempty since `card ≥ 4`)!
  have hne1 : (Finset.univ.erase k0 : Finset ι).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (mem_univ k0), Finset.card_univ]; omega
  obtain ⟨k1, hk1_mem, hk1_max⟩ := Finset.exists_max_image (Finset.univ.erase k0) lam hne1
  have hne2 : ((Finset.univ.erase k0).erase k1 : Finset ι).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hk1_mem, Finset.card_erase_of_mem (mem_univ k0),
      Finset.card_univ]; omega
  obtain ⟨k2, hk2_mem, hk2_max⟩ := Finset.exists_max_image ((Finset.univ.erase k0).erase k1) lam hne2
  have hk1_ne0 : k1 ≠ k0 := (Finset.mem_erase.mp hk1_mem).1
  have hk2_ne1 : k2 ≠ k1 := (Finset.mem_erase.mp hk2_mem).1
  have hk2_ne0 : k2 ≠ k0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk2_mem)).1
  let U : ι → ℂ := fun p => Q p k1
  let V : ι → ℂ := fun p => Q p k2
  let r : ℝ := lam k1
  let s : ℝ := lam k2
  have hs0 : 0 ≤ s := hother_nn k2 hk2_ne0
  have hsr : s ≤ r := hk1_max k2 (Finset.mem_of_mem_erase hk2_mem)
  refine ⟨U, V, r, s, ?_, ?_, ?_, hZ_orth k1 hk1_ne0, hZ_orth k2 hk2_ne0, hs0, hsr, heig k1, heig k2, ?_, ?_⟩
  · rw [show star U ⬝ᵥ U = 1 by simpa [U] using hcol_dot k1 k1, Complex.one_re]
  · rw [show star V ⬝ᵥ V = 1 by simpa [V] using hcol_dot k2 k2, Complex.one_re]
  · simpa [U, V, hk2_ne1.symm] using hcol_dot k1 k2
  · -- Prove `Q_mat := W + n_neg |Z⟩⟨Z| - r |U⟩⟨U| - s |V⟩⟨V| ⪰ 0` via diagonalization in basis `Q`!
    have hPcol (k : ι) : vecMulVec (fun p => Q p k) (star fun p => Q p k) =
        Q * diagonal (fun i : ι => if i = k then (1 : ℂ) else 0) * Qᴴ := by
      ext a c; rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
      simp [vecMulVec_apply, conjTranspose_apply]
    have hPcol_s (c : ℂ) (k : ι) : c • vecMulVec (fun p => Q p k) (star fun p => Q p k) =
        Q * (c • diagonal (fun i : ι => if i = k then (1 : ℂ) else 0)) * Qᴴ := by
      rw [hPcol k, ← Matrix.smul_mul, ← Matrix.mul_smul]
    have hQeq : W + (n_neg : ℂ) • vecMulVec Z (star Z) - (r : ℂ) • vecMulVec U (star U) -
        (s : ℂ) • vecMulVec V (star V) =
        Q * diagonal (fun i : ι => ((if i = k0 ∨ i = k1 ∨ i = k2 then (0 : ℝ) else lam i) : ℂ)) * Qᴴ := by
      rw [hPZ_eq, hdiag, cdiag, hPcol_s (n_neg : ℂ) k0, hPcol_s (r : ℂ) k1, hPcol_s (s : ℂ) k2,
        ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.sub_mul, ← Matrix.mul_sub,
        ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext a c
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
      by_cases hac : a = c
      · subst hac
        by_cases h0 : a = k0
        · subst h0; simp [hk1_ne0.symm, hk2_ne0.symm, hlam_k0]
        · by_cases h1 : a = k1
          · subst h1; simp [h0, hk2_ne1.symm, r]
          · by_cases h2 : a = k2
            · subst h2; simp [h0, h1, s]
            · simp [h0, h1, h2]
      · simp [hac]
    rw [hQeq]
    refine (posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same Q
    by_cases hi : i = k0 ∨ i = k1 ∨ i = k2
    · simp [hi]
    · simp only [hi, ↓reduceIte]; push Not at hi; exact_mod_cast hother_nn i hi.1
  · -- Ky Fan top-2 bound: `∀ u ⊥ v` unit, `Re ⟨u, W u⟩ + Re ⟨v, W v⟩ ≤ r + s`!
    intro u v hu hv huv
    rw [hform_W u, hform_W v]
    let x := Qᴴ *ᵥ u; let y := Qᴴ *ᵥ v
    have hx_n : (star x ⬝ᵥ x).re = 1 := by rw [hdot_Q]; exact hu
    have hy_n : (star y ⬝ᵥ y).re = 1 := by rw [hdot_Q]; exact hv
    have hxy : star x ⬝ᵥ y = 0 := by rw [hdot_Q]; exact huv
    let p (k : ι) : ℝ := ‖x k‖ ^ 2 + ‖y k‖ ^ 2
    have hp_sum : ∑ k : ι, p k = 2 := by
      dsimp only [p]; rw [Finset.sum_add_distrib, ← norm_sq_eq_dot_re, ← norm_sq_eq_dot_re, hx_n, hy_n]; norm_num
    have hp_le1 (k : ι) : p k ≤ 1 := by
      let ek : ι → ℂ := Pi.single k 1
      let rem : ι → ℂ := ek - (star x ⬝ᵥ ek) • x - (star y ⬝ᵥ ek) • y
      have hrem_nn : 0 ≤ (star rem ⬝ᵥ rem).re := norm_sq_re_nonneg rem
      have hxx : star x ⬝ᵥ x = 1 := by rw [dot_self_eq_re, hx_n, Complex.ofReal_one]
      have hyy : star y ⬝ᵥ y = 1 := by rw [dot_self_eq_re, hy_n, Complex.ofReal_one]
      have hyx : star y ⬝ᵥ x = 0 := by rw [dot_conj_symm_any, hxy, star_zero]
      have hee : star ek ⬝ᵥ ek = 1 := by simp [ek, dotProduct, Pi.single_apply]
      have hxe : star x ⬝ᵥ ek = star (x k) := by simp [ek, dotProduct, Pi.single_apply]
      have hye : star y ⬝ᵥ ek = star (y k) := by simp [ek, dotProduct, Pi.single_apply]
      have hrem_eq : star rem ⬝ᵥ rem = 1 - star (x k) * x k - star (y k) * y k := by
        have hex := dot_conj_symm_any x ek; have hey := dot_conj_symm_any y ek
        simp only [rem, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, hxx, hyy, hxy, hyx, hee, hex, hey, hxe, hye, star_star]; ring
      have hre := congrArg Complex.re hrem_eq
      simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re] at hre
      dsimp only [p]; linarith only [hrem_nn, hre]
    have hrew : ∑ k, lam k * ‖x k‖ ^ 2 + ∑ k, lam k * ‖y k‖ ^ 2 = ∑ k, lam k * p k := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by dsimp only [p]; ring
    rw [hrew]
    let Rset := (Finset.univ.erase k1).erase k2
    have hsp (f : ι → ℝ) : ∑ k, f k = f k1 + f k2 + ∑ k ∈ Rset, f k := by
      have h1 := Finset.add_sum_erase Finset.univ f (mem_univ k1)
      have h2 := Finset.add_sum_erase (Finset.univ.erase k1) f (Finset.mem_erase.mpr ⟨hk2_ne1, mem_univ k2⟩)
      linarith only [h1, h2]
    have hrem_le : ∑ k ∈ Rset, (lam k - s) * p k ≤ 0 := by
      refine Finset.sum_nonpos fun k hk => ?_
      have hk2' : k ≠ k2 := (Finset.mem_erase.mp hk).1
      have hk1' : k ≠ k1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hk)).1
      have hle_s : lam k ≤ s := by
        by_cases h0 : k = k0
        · subst h0; linarith only [hlam_k0, hn, hs0]
        · exact hk2_max k (Finset.mem_erase.mpr ⟨hk1', Finset.mem_erase.mpr ⟨h0, mem_univ k⟩⟩)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hle_s]) (by dsimp only [p]; positivity)
    have ht1 : (r - s) * (p k1 - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith only [hsr]) (by linarith only [hp_le1 k1])
    have hsub : ∑ k ∈ Rset, (lam k - s) * p k = (∑ k ∈ Rset, lam k * p k) - s * ∑ k ∈ Rset, p k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
    have hid : (∑ k, lam k * p k) - (r + s) = (r - s) * (p k1 - 1) + ∑ k ∈ Rset, (lam k - s) * p k := by
      linear_combination hsp (fun k => lam k * p k) + s * (hp_sum - hsp p) - hsub
    linarith only [hid, ht1, hrem_le]

/-! ## Section 2: Compact Maximization & Two-Sided Congruence Stationarity (`PROOF_v149 §1`) -/

private def SingleNegDom (N M : ℕ) :
    Set (ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ)) :=
  {x | (Real.sqrt 2 - 1 ≤ x.1 ∧ x.1 ≤ 1) ∧
    (IsProductPositive x.2.1 ∧ x.2.1.trace.re = 1) ∧
    (0 ≤ x.2.2.1 ∧ x.2.2.1 ≤ 1 / 2) ∧
    (star x.2.2.2.1 ⬝ᵥ x.2.2.2.1).re = 1 ∧
    (star x.2.2.2.2.1 ⬝ᵥ x.2.2.2.2.1).re = 1 ∧
    (star x.2.2.2.2.2 ⬝ᵥ x.2.2.2.2.2).re = 1 ∧
    star x.2.2.2.2.1 ⬝ᵥ x.2.2.2.2.2 = 0 ∧
    (x.2.1 + (x.2.2.1 : ℂ) • vecMulVec x.2.2.2.1 (star x.2.2.2.1)).PosSemidef ∧
    x.2.1 *ᵥ x.2.2.2.1 = (-(x.2.2.1 : ℂ)) • x.2.2.2.1}

private lemma singleNegDom_isCompact (N M : ℕ) : IsCompact (SingleNegDom N M) := by
  let Sphere : Set (Fin N × Fin M → ℂ) := {u | (star u ⬝ᵥ u).re = 1}
  have hSphere_cp : IsCompact Sphere := by
    let B : Set (Fin N × Fin M → ℂ) := Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1
    have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
    have hcont : Continuous (fun u : Fin N × Fin M → ℂ => (star u ⬝ᵥ u).re) := by
      have h1 : (fun u : Fin N × Fin M → ℂ => (star u ⬝ᵥ u).re) = fun u => ∑ p, ‖u p‖ ^ 2 := by
        funext u; exact norm_sq_eq_dot_re u
      rw [h1]; exact continuous_finsetSum _ fun p _ => ((continuous_apply p).norm).pow 2
    refine hB.of_isClosed_subset (isClosed_eq hcont continuous_const) fun u hu p _ => ?_
    change (star u ⬝ᵥ u).re = 1 at hu
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := Finset.single_le_sum (fun q _ => sq_nonneg ‖u q‖) (mem_univ p)
    rw [← norm_sq_eq_dot_re] at h1; nlinarith only [h1, hu, norm_nonneg (u p)]
  let BP1 : Set (State N M) := {W | IsProductPositive W ∧ W.trace.re = 1}
  have hBP1_cp : IsCompact BP1 := by
    let B : Set (State N M) := Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1
    have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    have hcl_H : IsClosed {W : State N M | W.IsHermitian} := by
      have h1 : {W : State N M | W.IsHermitian} = ⋂ p, ⋂ q, {W : State N M | star (W q p) = W p q} := by
        ext W; simp only [Set.mem_ofPred_eq, Set.mem_iInter, IsHermitian, ← Matrix.ext_iff,
          Matrix.conjTranspose_apply]
      rw [h1]; refine isClosed_iInter fun p => isClosed_iInter fun q => isClosed_eq ?_ ?_
      · exact continuous_star.comp ((continuous_apply p).comp (continuous_apply q))
      · exact (continuous_apply q).comp (continuous_apply p)
    have hcl_P : IsClosed {W : State N M | ∀ (a : Fin N → ℂ) (b : Fin M → ℂ),
        0 ≤ (star (fun p : Fin N × Fin M => a p.1 * b p.2) ⬝ᵥ W *ᵥ (fun p => a p.1 * b p.2)).re} := by
      have h1 : {W : State N M | ∀ (a : Fin N → ℂ) (b : Fin M → ℂ),
          0 ≤ (star (fun p : Fin N × Fin M => a p.1 * b p.2) ⬝ᵥ W *ᵥ (fun p => a p.1 * b p.2)).re} =
          ⋂ (a : Fin N → ℂ), ⋂ (b : Fin M → ℂ), {W : State N M | 0 ≤ (star (fun p : Fin N × Fin M => a p.1 * b p.2) ⬝ᵥ
            W *ᵥ (fun p => a p.1 * b p.2)).re} := by ext W; simp
      rw [h1]; refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le continuous_const ?_
      change Continuous (fun W : State N M =>
        (∑ p : Fin N × Fin M, star (a p.1 * b p.2) * ∑ q : Fin N × Fin M, W p q * (a q.1 * b q.2)).re)
      refine Complex.continuous_re.comp (continuous_finsetSum _ fun p _ => continuous_const.mul ?_)
      exact continuous_finsetSum _ fun q _ =>
        Continuous.mul (f := fun W : State N M => W p q) ((continuous_apply q).comp (continuous_apply p)) continuous_const
    have hcl_tr : IsClosed {W : State N M | W.trace.re = 1} :=
      isClosed_eq (Complex.continuous_re.comp (continuous_finsetSum _ fun p _ =>
        (continuous_apply p).comp (continuous_apply p))) continuous_const
    refine hB.of_isClosed_subset ((hcl_H.inter hcl_P).inter hcl_tr) fun W hW p _ q _ => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hF := bp_frobenius_sq_le_trace_sq W hW.1
    rw [hW.2, one_pow] at hF
    have hF2 : F2 W = (W * W).trace.re := by rw [← F2_trace, hW.1.1.eq]
    have h1 : ‖W p q‖ ^ 2 ≤ F2 W :=
      (Finset.single_le_sum (fun b _ => sq_nonneg ‖W p b‖) (mem_univ q)).trans
        (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg ‖W a b‖) (mem_univ p))
    nlinarith only [hF, hF2, h1, norm_nonneg (W p q)]
  let Base := Set.Icc (Real.sqrt 2 - 1) 1 ×ˢ (BP1 ×ˢ (Set.Icc (0 : ℝ) (1 / 2) ×ˢ
    (Sphere ×ˢ (Sphere ×ˢ Sphere))))
  have hBase_cp : IsCompact Base :=
    isCompact_Icc.prod (hBP1_cp.prod (isCompact_Icc.prod (hSphere_cp.prod (hSphere_cp.prod hSphere_cp))))
  have hcont_W : Continuous (fun x : ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) => x.2.1) := continuous_fst.comp continuous_snd
  have hcont_n : Continuous (fun x : ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) => x.2.2.1) := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hcont_Z : Continuous (fun x : ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) => x.2.2.2.1) := continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hcont_u : Continuous (fun x : ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) => x.2.2.2.2.1) := continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hcont_v : Continuous (fun x : ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) => x.2.2.2.2.2) := continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hcl_orth : IsClosed {x : ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) |
      star x.2.2.2.2.1 ⬝ᵥ x.2.2.2.2.2 = 0} :=
    isClosed_eq (continuous_finsetSum _ fun p _ =>
      (continuous_star.comp ((continuous_apply p).comp hcont_u)).mul ((continuous_apply p).comp hcont_v)) continuous_const
  have hcont_R (p q : Fin N × Fin M) :
      Continuous (fun x : ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) =>
        (x.2.1 + (x.2.2.1 : ℂ) • vecMulVec x.2.2.2.1 (star x.2.2.2.1)) p q) := by
    have h1 : (fun x : ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) =>
        (x.2.1 + (x.2.2.1 : ℂ) • vecMulVec x.2.2.2.1 (star x.2.2.2.1)) p q) =
        fun x => x.2.1 p q + (x.2.2.1 : ℂ) * (x.2.2.2.1 p * star (x.2.2.2.1 q)) := by
      funext x; simp [vecMulVec_apply]
    rw [h1]
    exact ((continuous_apply q).comp ((continuous_apply p).comp hcont_W)).add
      ((Complex.continuous_ofReal.comp hcont_n).mul
        (((continuous_apply p).comp hcont_Z).mul (continuous_star.comp ((continuous_apply q).comp hcont_Z))))
  have hcl_psd : IsClosed {x : ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) |
      (x.2.1 + (x.2.2.1 : ℂ) • vecMulVec x.2.2.2.1 (star x.2.2.2.1)).PosSemidef} := by
    have h1 : {x : ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) |
        (x.2.1 + (x.2.2.1 : ℂ) • vecMulVec x.2.2.2.1 (star x.2.2.2.1)).PosSemidef} =
        (⋂ p, ⋂ q, {x | star ((x.2.1 + (x.2.2.1 : ℂ) • vecMulVec x.2.2.2.1 (star x.2.2.2.1)) q p) =
          (x.2.1 + (x.2.2.1 : ℂ) • vecMulVec x.2.2.2.1 (star x.2.2.2.1)) p q}) ∩
        (⋂ w : Fin N × Fin M → ℂ, {x | 0 ≤ (star w ⬝ᵥ
            (x.2.1 + (x.2.2.1 : ℂ) • vecMulVec x.2.2.2.1 (star x.2.2.2.1)) *ᵥ w).re ∧
          (star w ⬝ᵥ (x.2.1 + (x.2.2.1 : ℂ) • vecMulVec x.2.2.2.1 (star x.2.2.2.1)) *ᵥ w).im = 0}) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        posSemidef_iff_dotProduct_mulVec, IsHermitian, ← Matrix.ext_iff, Matrix.conjTranspose_apply,
        Complex.nonneg_iff, eq_comm]
    rw [h1]
    refine (isClosed_iInter fun p => isClosed_iInter fun q =>
      isClosed_eq (continuous_star.comp (hcont_R q p)) (hcont_R p q)).inter
      (isClosed_iInter fun w => ?_)
    have hcw : Continuous (fun x : ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) =>
        star w ⬝ᵥ (x.2.1 + (x.2.2.1 : ℂ) • vecMulVec x.2.2.2.1 (star x.2.2.2.1)) *ᵥ w) :=
      continuous_finsetSum _ fun p _ => continuous_const.mul
        (continuous_finsetSum _ fun q _ => (hcont_R p q).mul continuous_const)
    exact (isClosed_le continuous_const (Complex.continuous_re.comp hcw)).inter
      (isClosed_eq (Complex.continuous_im.comp hcw) continuous_const)
  have hcl_eig : IsClosed {x : ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) |
      x.2.1 *ᵥ x.2.2.2.1 = (-(x.2.2.1 : ℂ)) • x.2.2.2.1} := by
    have h1 : {x : ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) |
        x.2.1 *ᵥ x.2.2.2.1 = (-(x.2.2.1 : ℂ)) • x.2.2.2.1} =
        ⋂ p, {x | (x.2.1 *ᵥ x.2.2.2.1) p = (-(x.2.2.1 : ℂ)) * x.2.2.2.1 p} := by
      ext x; simp [funext_iff]
    rw [h1]; refine isClosed_iInter fun p => isClosed_eq ?_ ?_
    · exact continuous_finsetSum _ fun q _ =>
        ((continuous_apply q).comp ((continuous_apply p).comp hcont_W)).mul ((continuous_apply q).comp hcont_Z)
    · exact (Complex.continuous_ofReal.comp hcont_n).neg.mul ((continuous_apply p).comp hcont_Z)
  have hDom_eq : SingleNegDom N M = Base ∩ (({x | star x.2.2.2.2.1 ⬝ᵥ x.2.2.2.2.2 = 0} ∩
      {x | (x.2.1 + (x.2.2.1 : ℂ) • vecMulVec x.2.2.2.1 (star x.2.2.2.1)).PosSemidef}) ∩
      {x | x.2.1 *ᵥ x.2.2.2.1 = (-(x.2.2.1 : ℂ)) • x.2.2.2.1}) := by
    ext x; simp only [SingleNegDom, Base, BP1, Sphere, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_prod, Set.mem_Icc]; tauto
  rw [hDom_eq]
  exact hBase_cp.of_isClosed_subset
    (hBase_cp.isClosed.inter ((hcl_orth.inter hcl_psd).inter hcl_eig)) fun x hx => hx.1

private lemma exists_max_single_neg {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    {W0 : State N M} (hW0 : IsProductPositive W0) (hW0tr : W0.trace.re = 1)
    {n0 : ℝ} (hn0 : 0 ≤ n0) {z0 : Fin N × Fin M → ℂ} (hz0 : (star z0 ⬝ᵥ z0).re = 1)
    (hW0shift : (W0 + (n0 : ℂ) • vecMulVec z0 (star z0)).PosSemidef)
    (hW0eig : n0 = 0 ∨ W0 *ᵥ z0 = (-(n0 : ℂ)) • z0)
    {u0 v0 : Fin N × Fin M → ℂ} (hu0 : (star u0 ⬝ᵥ u0).re = 1) (hv0 : (star v0 ⬝ᵥ v0).re = 1)
    (huv0 : star u0 ⬝ᵥ v0 = 0) {t0 : ℝ} (ht0lo : Real.sqrt 2 - 1 ≤ t0) (ht0hi : t0 ≤ 1)
    (hgt : 1 < (1 - t0 ^ 2) * ((star u0 ⬝ᵥ W0 *ᵥ u0).re + (star v0 ⬝ᵥ W0 *ᵥ v0).re) +
      (2 * t0 + t0 ^ 2 - 1) * n0) :
    ∃ (t n_neg r s : ℝ) (W : State N M) (Z U V : Fin N × Fin M → ℂ),
      Real.sqrt 2 - 1 < t ∧ t < 1 ∧ 0 < n_neg ∧ n_neg ≤ 1 / 2 ∧
      IsProductPositive W ∧ W.trace.re = 1 ∧
      (star Z ⬝ᵥ Z).re = 1 ∧ (star U ⬝ᵥ U).re = 1 ∧ (star V ⬝ᵥ V).re = 1 ∧
      star U ⬝ᵥ V = 0 ∧ star Z ⬝ᵥ U = 0 ∧ star Z ⬝ᵥ V = 0 ∧
      0 ≤ s ∧ s ≤ r ∧
      W *ᵥ Z = (-(n_neg : ℂ)) • Z ∧ W *ᵥ U = (r : ℂ) • U ∧ W *ᵥ V = (s : ℂ) • V ∧
      (W + (n_neg : ℂ) • vecMulVec Z (star Z)).PosSemidef ∧
      (W + (n_neg : ℂ) • vecMulVec Z (star Z) - (r : ℂ) • vecMulVec U (star U) -
        (s : ℂ) • vecMulVec V (star V)).PosSemidef ∧
      r + s = (1 + t) * n_neg / t ∧
      1 < (t + 1 / t) * n_neg ∧
      (let a : ℝ := 1 - t ^ 2
       let C : ℝ := t ^ 2 + 2 * t
       let F : ℝ := (t + 1 / t) * n_neg
       let D : State N M := ((t ^ 2 : ℝ) : ℂ) • (W + (n_neg : ℂ) • vecMulVec Z (star Z)) +
         (a : ℂ) • (W + (n_neg : ℂ) • vecMulVec Z (star Z) - (r : ℂ) • vecMulVec U (star U) -
           (s : ℂ) • vecMulVec V (star V))
       TrB D = ((C * n_neg : ℝ) : ℂ) • TrB (vecMulVec Z (star Z)) - ((F - 1 : ℝ) : ℂ) • TrB W ∧
       TrB (rev D) = ((C * n_neg : ℝ) : ℂ) • TrB (rev (vecMulVec Z (star Z))) -
         ((F - 1 : ℝ) : ℂ) • TrB (rev W)) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  -- Rule out `n0 = 0` immediately via T2!
  have hn0_pos : 0 < n0 := by
    rcases hn0.eq_or_lt with rfl | hpos
    · exfalso; linarith only [hgt, single_neg_bdry_left hN hM hW0 hW0tr hu0 hv0 huv0 ht0lo ht0hi]
    · exact hpos
  have hW0z0 : W0 *ᵥ z0 = (-(n0 : ℂ)) • z0 := hW0eig.resolve_left hn0_pos.ne'
  have hn0_half : n0 ≤ 1 / 2 := by
    have h := bp_neg_eig_le_half (by omega) (by omega) hW0 hW0tr hz0
    have hv : (star z0 ⬝ᵥ W0 *ᵥ z0).re = -n0 := by
      rw [hW0z0, dotProduct_smul, smul_eq_mul, dot_self_eq_re z0, hz0, Complex.ofReal_one,
        mul_one, Complex.neg_re, Complex.ofReal_re]
    linarith only [h, hv]
  have hDom_cp : IsCompact (SingleNegDom N M) := singleNegDom_isCompact N M
  let obj : ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) → ℝ :=
    fun x => (1 - x.1 ^ 2) * ((star x.2.2.2.2.1 ⬝ᵥ x.2.1 *ᵥ x.2.2.2.2.1).re +
      (star x.2.2.2.2.2 ⬝ᵥ x.2.1 *ᵥ x.2.2.2.2.2).re) + (2 * x.1 + x.1 ^ 2 - 1) * x.2.2.1
  have hobj_cont : Continuous obj := by
    have hcont_t : Continuous (fun x : ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) => x.1) := continuous_fst
    have hcont_W : Continuous (fun x : ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) => x.2.1) := continuous_fst.comp continuous_snd
    have hcont_n : Continuous (fun x : ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) => x.2.2.1) := continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hcont_u : Continuous (fun x : ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) => x.2.2.2.2.1) := continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have hcont_v : Continuous (fun x : ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) => x.2.2.2.2.2) := continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have hq (f : (ℝ × State N M × ℝ × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ)) → (Fin N × Fin M → ℂ)) (hf : Continuous f) :
        Continuous (fun x => (star (f x) ⬝ᵥ x.2.1 *ᵥ f x).re) :=
      Complex.continuous_re.comp (continuous_finsetSum _ fun p _ =>
        (continuous_star.comp ((continuous_apply p).comp hf)).mul
          (continuous_finsetSum _ fun q _ =>
            ((continuous_apply q).comp ((continuous_apply p).comp hcont_W)).mul ((continuous_apply q).comp hf)))
    exact ((continuous_const.sub (hcont_t.pow 2)).mul ((hq _ hcont_u).add (hq _ hcont_v))).add
      ((((continuous_const.mul hcont_t).add (hcont_t.pow 2)).sub continuous_const).mul hcont_n)
  have hx0_mem : (t0, W0, n0, z0, u0, v0) ∈ SingleNegDom N M :=
    ⟨⟨ht0lo, ht0hi⟩, ⟨hW0, hW0tr⟩, ⟨hn0, hn0_half⟩, hz0, hu0, hv0, huv0, hW0shift, hW0z0⟩
  obtain ⟨⟨t, W, n_neg, Z, um, vm⟩, hmax_mem, hmax_is⟩ :=
    hDom_cp.exists_isMaxOn ⟨_, hx0_mem⟩ hobj_cont.continuousOn
  have htlo : Real.sqrt 2 - 1 ≤ t := hmax_mem.1.1
  have hthi : t ≤ 1 := hmax_mem.1.2
  have hW : IsProductPositive W := hmax_mem.2.1.1
  have hWtr : W.trace.re = 1 := hmax_mem.2.1.2
  have hn_nn : 0 ≤ n_neg := hmax_mem.2.2.1.1
  have hn_half : n_neg ≤ 1 / 2 := hmax_mem.2.2.1.2
  have hZ : (star Z ⬝ᵥ Z).re = 1 := hmax_mem.2.2.2.1
  have hum : (star um ⬝ᵥ um).re = 1 := hmax_mem.2.2.2.2.1
  have hvm : (star vm ⬝ᵥ vm).re = 1 := hmax_mem.2.2.2.2.2.1
  have huvm : star um ⬝ᵥ vm = 0 := hmax_mem.2.2.2.2.2.2.1
  have hR_psd : (W + (n_neg : ℂ) • vecMulVec Z (star Z)).PosSemidef := hmax_mem.2.2.2.2.2.2.2.1
  have hWZ : W *ᵥ Z = (-(n_neg : ℂ)) • Z := hmax_mem.2.2.2.2.2.2.2.2
  have hF_gt1 : 1 < obj (t, W, n_neg, Z, um, vm) := lt_of_lt_of_le hgt (hmax_is hx0_mem)
  -- Interiority: `√2 - 1 < t < 1` and `0 < n_neg`!
  have ht_gt : Real.sqrt 2 - 1 < t := by
    rcases htlo.eq_or_lt with heq | hlt
    · exfalso
      have hb0 : 2 * t + t ^ 2 - 1 = 0 := by rw [← heq]; nlinarith only [hs2]
      have h1 := single_neg_bdry_left hN hM hW hWtr hum hvm huvm htlo hthi
      dsimp only [obj] at hF_gt1; rw [hb0, zero_mul, add_zero] at hF_gt1; linarith only [h1, hF_gt1]
    · exact hlt
  have ht_lt : t < 1 := by
    rcases hthi.eq_or_lt with rfl | hlt
    · exfalso; dsimp only [obj] at hF_gt1; nlinarith only [hF_gt1, hn_half]
    · exact hlt
  have ht_pos : 0 < t := by linarith only [ht_gt, hs2_ge]
  have hn_pos : 0 < n_neg := by
    rcases hn_nn.eq_or_lt with heq | hpos
    · exfalso; dsimp only [obj] at hF_gt1
      rw [← heq, mul_zero, add_zero] at hF_gt1
      linarith only [hF_gt1, single_neg_bdry_left hN hM hW hWtr hum hvm huvm htlo hthi]
    · exact hpos
  -- Replace `(um, vm)` by top-2 eigenvectors `(U, V)` of `W` orthogonal to `Z`!
  have hcard4 : 4 ≤ Fintype.card (Fin N × Fin M) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith only [hN, hM]
  obtain ⟨U, V, r, s, hU, hV, hUV, hZU, hZV, hs0, hsr, hWU, hWV, hQ_psd, htop2⟩ :=
    top2_eig_of_single_neg hcard4 hW.1 hn_pos hZ hWZ hR_psd
  have hUV_mem : (t, W, n_neg, Z, U, V) ∈ SingleNegDom N M :=
    ⟨⟨htlo, hthi⟩, ⟨hW, hWtr⟩, ⟨hn_nn, hn_half⟩, hZ, hU, hV, hUV, hR_psd, hWZ⟩
  have hU_val : (star U ⬝ᵥ W *ᵥ U).re = r := by
    rw [hWU, dotProduct_smul, smul_eq_mul, dot_self_eq_re U, hU, Complex.ofReal_one, mul_one, Complex.ofReal_re]
  have hV_val : (star V ⬝ᵥ W *ᵥ V).re = s := by
    rw [hWV, dotProduct_smul, smul_eq_mul, dot_self_eq_re V, hV, Complex.ofReal_one, mul_one, Complex.ofReal_re]
  have ha_pos : 0 < 1 - t ^ 2 := by nlinarith only [ht_pos, ht_lt]
  have hmax_UV : obj (t, W, n_neg, Z, U, V) = obj (t, W, n_neg, Z, um, vm) := by
    apply le_antisymm (hmax_is hUV_mem)
    dsimp only [obj]; rw [hU_val, hV_val]
    have := mul_le_mul_of_nonneg_left (htop2 um vm hum hvm huvm) ha_pos.le
    linarith only [this]
  -- `t`-stationarity: `r + s = (1 + t) * n_neg / t`, so `F_max = (t + 1 / t) * n_neg > 1`!
  have h_rs_eq : r + s = (1 + t) * n_neg / t := by
    let g (τ : ℝ) : ℝ := (1 - τ ^ 2) * (r + s) + (2 * τ + τ ^ 2 - 1) * n_neg
    have hg_le (τ : ℝ) (h1 : Real.sqrt 2 - 1 ≤ τ) (h2 : τ ≤ 1) : g τ ≤ g t := by
      have hmem : (τ, W, n_neg, Z, U, V) ∈ SingleNegDom N M :=
        ⟨⟨h1, h2⟩, ⟨hW, hWtr⟩, ⟨hn_nn, hn_half⟩, hZ, hU, hV, hUV, hR_psd, hWZ⟩
      have hle : obj (τ, W, n_neg, Z, U, V) ≤ obj (t, W, n_neg, Z, um, vm) := hmax_is hmem
      rw [← hmax_UV] at hle; dsimp only [obj] at hle; rw [hU_val, hV_val] at hle; exact hle
    let d_lin : ℝ := 2 * (1 + t) * n_neg - 2 * t * (r + s)
    have hdiff (ε : ℝ) : g (t + ε) - g t = ε * d_lin + ε ^ 2 * (n_neg - (r + s)) := by
      dsimp only [g, d_lin]; ring
    have hd_zero : d_lin = 0 := by
      let δ : ℝ := min (t - (Real.sqrt 2 - 1)) (1 - t)
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr ht_gt) (sub_pos.mpr ht_lt)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · let ε : ℝ := -(min (δ / 2) ((-d_lin) / (2 * (|n_neg - (r + s)| + 1))))
        have hε_neg : ε < 0 := neg_lt_zero.mpr (lt_min (by linarith only [hδ_pos])
          (div_pos (neg_pos.mpr hneg) (by positivity)))
        have hε_le_δ : -ε ≤ δ / 2 := by dsimp only [ε]; rw [neg_neg]; exact min_le_left _ _
        have hε_bd : -ε ≤ (-d_lin) / (2 * (|n_neg - (r + s)| + 1)) := by
          dsimp only [ε]; rw [neg_neg]; exact min_le_right _ _
        have hmem := hg_le (t + ε) (by linarith only [hε_le_δ, min_le_left (t - (Real.sqrt 2 - 1)) (1 - t), hδ_pos])
          (by linarith only [hε_neg, ht_lt])
        have h1 : ε ^ 2 * (n_neg - (r + s)) ≥ -((-ε) ^ 2 * (|n_neg - (r + s)| + 1)) := by
          have := neg_abs_le (n_neg - (r + s)); nlinarith only [this, sq_nonneg ε]
        have h2 : (-ε) * (|n_neg - (r + s)| + 1) ≤ (-d_lin) / 2 := by
          have := mul_le_mul_of_nonneg_right hε_bd (show 0 ≤ |n_neg - (r + s)| + 1 by positivity)
          have heq : (-d_lin) / (2 * (|n_neg - (r + s)| + 1)) * (|n_neg - (r + s)| + 1) = (-d_lin) / 2 := by
            field_simp [(show |n_neg - (r + s)| + 1 ≠ 0 by positivity)]
          linarith only [this, heq]
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ -ε by linarith only [hε_neg])
        nlinarith only [hmem, hdiff ε, h1, h3, hε_neg, hneg]
      · let ε : ℝ := min (δ / 2) (d_lin / (2 * (|n_neg - (r + s)| + 1)))
        have hε_pos : 0 < ε := lt_min (by linarith only [hδ_pos]) (by positivity)
        have hε_le_δ : ε ≤ δ / 2 := min_le_left _ _
        have hε_bd : ε ≤ d_lin / (2 * (|n_neg - (r + s)| + 1)) := min_le_right _ _
        have hmem := hg_le (t + ε) (by linarith only [hε_pos, ht_gt])
          (by linarith only [hε_le_δ, min_le_right (t - (Real.sqrt 2 - 1)) (1 - t), hδ_pos])
        have h1 : ε ^ 2 * (n_neg - (r + s)) ≥ -(ε ^ 2 * (|n_neg - (r + s)| + 1)) := by
          have := neg_abs_le (n_neg - (r + s)); nlinarith only [this, sq_nonneg ε]
        have h2 : ε * (|n_neg - (r + s)| + 1) ≤ d_lin / 2 := by
          have := mul_le_mul_of_nonneg_right hε_bd (show 0 ≤ |n_neg - (r + s)| + 1 by positivity)
          have heq : d_lin / (2 * (|n_neg - (r + s)| + 1)) * (|n_neg - (r + s)| + 1) = d_lin / 2 := by
            field_simp [(show |n_neg - (r + s)| + 1 ≠ 0 by positivity)]
          linarith only [this, heq]
        have h3 := mul_le_mul_of_nonneg_left h2 hε_pos.le
        nlinarith only [hmem, hdiff ε, h1, h3, hε_pos, hpos]
    dsimp only [d_lin] at hd_zero; field_simp [ht_pos.ne']; linarith only [hd_zero]
  have hF_eq : obj (t, W, n_neg, Z, U, V) = (t + 1 / t) * n_neg := by
    dsimp only [obj]; rw [hU_val, hV_val, h_rs_eq]; field_simp [ht_pos.ne']; ring
  have hF_gt : 1 < (t + 1 / t) * n_neg := by linarith only [hF_gt1, hmax_UV, hF_eq]
  -- Congruence stationarity on both `A` and `B` using `T = a (|U⟩⟨U| + |V⟩⟨V|) - b |Z⟩⟨Z|`!
  let a : ℝ := 1 - t ^ 2
  let b : ℝ := 2 * t + t ^ 2 - 1
  let C : ℝ := t ^ 2 + 2 * t
  let F : ℝ := (t + 1 / t) * n_neg
  let T : State N M := (a : ℂ) • (vecMulVec U (star U) + vecMulVec V (star V)) - (b : ℂ) • vecMulVec Z (star Z)
  have hb_pos : 0 < b := by
    have h1 : (Real.sqrt 2 - 1) ^ 2 < t ^ 2 := by nlinarith only [ht_gt, hs2_ge]
    dsimp only [b]; nlinarith only [h1, hs2, ht_gt]
  have hT_herm : T.IsHermitian := by
    dsimp only [T]
    have h1 := ((posSemidef_vecMulVec_self_star U).isHermitian.add (posSemidef_vecMulVec_self_star V).isHermitian)
    have h2 := (posSemidef_vecMulVec_self_star Z).isHermitian
    simp only [IsHermitian, conjTranspose_sub, conjTranspose_smul, h1.eq, h2.eq,
      Complex.star_def, Complex.conj_ofReal]
  have hWT_val : (W * T).trace.re = F := by
    dsimp only [T]
    rw [mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_add, trace_sub, trace_smul, trace_smul,
      trace_add, smul_eq_mul, smul_eq_mul, mul_vecMulVec, mul_vecMulVec, mul_vecMulVec,
      trace_vecMulVec, trace_vecMulVec, trace_vecMulVec, dotProduct_comm (W *ᵥ U),
      dotProduct_comm (W *ᵥ V), dotProduct_comm (W *ᵥ Z), Complex.sub_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.add_re, hU_val, hV_val]
    have hZ_val : (star Z ⬝ᵥ W *ᵥ Z).re = -n_neg := by
      rw [hWZ, dotProduct_smul, smul_eq_mul, dot_self_eq_re Z, hZ, Complex.ofReal_one, mul_one,
        Complex.neg_re, Complex.ofReal_re]
    rw [hZ_val]; dsimp only [a, b, F]; rw [h_rs_eq]; field_simp [ht_pos.ne']; ring
  -- Key lemma: for ANY BP `W1 : State N M` with `W1.trace.re = 1` and at most one neg eig, `(W1 * T).trace.re ≤ F`!
  have hW1_le (W1 : State N M) (hW1 : IsProductPositive W1) (hW1tr : W1.trace.re = 1)
      (hW1_one : ∃ (m1 : ℝ) (z1 : Fin N × Fin M → ℂ), 0 ≤ m1 ∧ (W1 + (m1 : ℂ) • vecMulVec z1 (star z1)).PosSemidef) :
      (W1 * T).trace.re ≤ F := by
    have hWT1 : (W1 * T).trace.re = a * ((star U ⬝ᵥ W1 *ᵥ U).re + (star V ⬝ᵥ W1 *ᵥ V).re) -
        b * (star Z ⬝ᵥ W1 *ᵥ Z).re := by
      dsimp only [T]
      rw [mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_add, trace_sub, trace_smul, trace_smul,
        trace_add, smul_eq_mul, smul_eq_mul, mul_vecMulVec, mul_vecMulVec, mul_vecMulVec,
        trace_vecMulVec, trace_vecMulVec, trace_vecMulVec, dotProduct_comm (W1 *ᵥ U),
        dotProduct_comm (W1 *ᵥ V), dotProduct_comm (W1 *ᵥ Z), Complex.sub_re, Complex.re_ofReal_mul,
        Complex.re_ofReal_mul, Complex.add_re]
    rw [hWT1]
    obtain ⟨m1, z1, hm1, hshift1⟩ := hW1_one
    rcases atMostOneNeg_eigenpair hW1.1 hm1 hshift1 with hW1_psd | ⟨m_e, Z_e, hm_pos, hZe_n, hW1Ze, hR1_psd, _⟩
    · have hZ_nn : 0 ≤ (star Z ⬝ᵥ W1 *ᵥ Z).re := (Complex.nonneg_iff.mp (hW1_psd.dotProduct_mulVec_nonneg Z)).1
      have h1 := single_neg_bdry_left hN hM hW1 hW1tr hU hV hUV htlo hthi
      dsimp only [a]; nlinarith only [h1, hF_gt, hZ_nn, hb_pos]
    · have hm_half : m_e ≤ 1 / 2 := by
        have h := bp_neg_eig_le_half (by omega) (by omega) hW1 hW1tr hZe_n
        have hv : (star Z_e ⬝ᵥ W1 *ᵥ Z_e).re = -m_e := by
          rw [hW1Ze, dotProduct_smul, smul_eq_mul, dot_self_eq_re Z_e, hZe_n, Complex.ofReal_one,
            mul_one, Complex.neg_re, Complex.ofReal_re]
        linarith only [h, hv]
      have hmem : (t, W1, m_e, Z_e, U, V) ∈ SingleNegDom N M :=
        ⟨⟨htlo, hthi⟩, ⟨hW1, hW1tr⟩, ⟨hm_pos.le, hm_half⟩, hZe_n, hU, hV, hUV, hR1_psd, hW1Ze⟩
      have hle : obj (t, W1, m_e, Z_e, U, V) ≤ obj (t, W, n_neg, Z, um, vm) := hmax_is hmem
      rw [← hmax_UV, hF_eq] at hle; dsimp only [obj] at hle
      have hZ_lb : -(star Z ⬝ᵥ W1 *ᵥ Z).re ≤ m_e := by
        have hnn := (Complex.nonneg_iff.mp (hR1_psd.dotProduct_mulVec_nonneg Z)).1
        have hv : (star Z ⬝ᵥ vecMulVec Z_e (star Z_e) *ᵥ Z).re = ‖star Z_e ⬝ᵥ Z‖ ^ 2 := by
          have h1 : star Z ⬝ᵥ vecMulVec Z_e (star Z_e) *ᵥ Z = star (star Z_e ⬝ᵥ Z) * (star Z_e ⬝ᵥ Z) := by
            rw [← dot_conj_symm_any Z_e Z]
            simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply]
            calc ∑ p, star (Z p) * ∑ q, Z_e p * star (Z_e q) * Z q
                = ∑ p, ∑ q, (star (Z p) * Z_e p) * (star (Z_e q) * Z q) := by
                    refine Finset.sum_congr rfl fun p _ => ?_
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
              _ = (∑ p, star (Z p) * Z_e p) * (∑ q, star (Z_e q) * Z q) := by
                    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
          rw [h1, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
          Complex.add_re, Complex.re_ofReal_mul, hv] at hnn
        have hcs := cauchy_schwarz_dot Z_e Z; rw [hZe_n, hZ, one_mul] at hcs
        nlinarith only [hnn, hcs, hm_pos]
      dsimp only [a, b, F]; nlinarith only [hle, hZ_lb, hb_pos]
  -- Algebraic identity: `D + W * T = W + C n_neg |Z⟩⟨Z|`!
  let R : State N M := W + (n_neg : ℂ) • vecMulVec Z (star Z)
  let Q_m : State N M := R - (r : ℂ) • vecMulVec U (star U) - (s : ℂ) • vecMulVec V (star V)
  let D : State N M := ((t ^ 2 : ℝ) : ℂ) • R + (a : ℂ) • Q_m
  have hD_plus_WT : D + W * T = W + ((C * n_neg : ℝ) : ℂ) • vecMulVec Z (star Z) := by
    have hWT_exp : W * T = ((a * r : ℝ) : ℂ) • vecMulVec U (star U) +
        ((a * s : ℝ) : ℂ) • vecMulVec V (star V) + ((b * n_neg : ℝ) : ℂ) • vecMulVec Z (star Z) := by
      dsimp only [T]
      rw [mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_add, mul_vecMulVec, mul_vecMulVec,
        mul_vecMulVec, hWU, hWV, hWZ, smul_vecMulVec, smul_vecMulVec, smul_vecMulVec]
      ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hWT_exp]; dsimp only [D, Q_m, R, a, b, C]
    ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  -- Apply `stationary_TrB_congr` on factor A!
  have hstatA : (F : ℂ) • TrB W = TrB (W * T) := by
    rw [← hWT_val]
    refine stationary_TrB_congr hW.1 hT_herm hWtr fun A => ?_
    let WA : State N M := (A ⊗ₖ (1 : Sq M))ᴴ * W * (A ⊗ₖ (1 : Sq M))
    have hWA_bp : IsProductPositive WA := Budget.local_bp hW A
    have htr_nn : 0 ≤ WA.trace.re := bp_trace_re_nonneg hWA_bp
    rcases htr_nn.eq_or_lt with h0 | hpos
    · change (WA * T).trace.re ≤ (W * T).trace.re * WA.trace.re
      rw [bp_eq_zero_of_trace_re_eq_zero hWA_bp h0.symm, Matrix.zero_mul, trace_zero, Complex.zero_re, mul_zero]
    · let W1 : State N M := ((WA.trace.re⁻¹ : ℝ) : ℂ) • WA
      have hW1_bp : IsProductPositive W1 := bp_smul_pos hWA_bp (inv_pos.mpr hpos).le
      have hW1_tr : W1.trace.re = 1 := by
        dsimp only [W1]; rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul, inv_mul_cancel₀ hpos.ne']
      have hW1_one : ∃ (m1 : ℝ) (z1 : Fin N × Fin M → ℂ), 0 ≤ m1 ∧
          (W1 + (m1 : ℂ) • vecMulVec z1 (star z1)).PosSemidef := by
        refine ⟨WA.trace.re⁻¹ * n_neg, (A ⊗ₖ (1 : Sq M))ᴴ *ᵥ Z, mul_nonneg (inv_pos.mpr hpos).le hn_nn, ?_⟩
        have heq : W1 + ((WA.trace.re⁻¹ * n_neg : ℝ) : ℂ) •
            vecMulVec ((A ⊗ₖ (1 : Sq M))ᴴ *ᵥ Z) (star ((A ⊗ₖ (1 : Sq M))ᴴ *ᵥ Z)) =
            ((WA.trace.re⁻¹ : ℝ) : ℂ) • ((A ⊗ₖ (1 : Sq M))ᴴ * R * (A ⊗ₖ (1 : Sq M))) := by
          have hvv : vecMulVec ((A ⊗ₖ (1 : Sq M))ᴴ *ᵥ Z) (star ((A ⊗ₖ (1 : Sq M))ᴴ *ᵥ Z)) =
              (A ⊗ₖ (1 : Sq M))ᴴ * vecMulVec Z (star Z) * (A ⊗ₖ (1 : Sq M)) := by
            ext p q; simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Pi.star_apply,
              conjTranspose_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
          rw [hvv]; dsimp only [W1, WA, R]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add,
            smul_smul, Complex.ofReal_mul]
        rw [heq]
        exact (hR_psd.conjTranspose_mul_mul_same _).smul (by exact_mod_cast (inv_pos.mpr hpos).le)
      have hle := hW1_le W1 hW1_bp hW1_tr hW1_one
      rw [hWT_val]
      dsimp only [W1] at hle
      rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm] at hmul; exact hmul
  -- Apply `stationary_TrB_congr` on factor B via `Blocks.rev`!
  have hstatB : (F : ℂ) • TrB (rev W) = TrB (rev (W * T)) := by
    have hrev_mul (X Y : State N M) : rev (X * Y) = rev X * rev Y := by
      ext p q; simp only [rev, Matrix.mul_apply]
      exact ((Equiv.prodComm (Fin M) (Fin N)).sum_comp fun r => X p.swap r * Y r q.swap).symm
    have hrev_tr (X : State N M) : (rev X).trace = X.trace := by
      simp only [rev, Matrix.trace, Matrix.diag]
      exact (Equiv.prodComm (Fin M) (Fin N)).sum_comp fun r => X r r
    have hrev_T_h : (rev T).IsHermitian := hT_herm.submatrix Prod.swap
    have hrev_W_tr : (rev W).trace.re = 1 := by rw [hrev_tr, hWtr]
    have hrev_WT : (rev W * rev T).trace.re = F := by rw [← hrev_mul, hrev_tr, hWT_val]
    rw [hrev_mul, ← hrev_WT]
    refine stationary_TrB_congr (rev_bp hW).1 hrev_T_h hrev_W_tr fun B => ?_
    let WB : State M N := (B ⊗ₖ (1 : Sq N))ᴴ * rev W * (B ⊗ₖ (1 : Sq N))
    have hWB_bp : IsProductPositive WB := Budget.local_bp (rev_bp hW) B
    have htr_nn : 0 ≤ WB.trace.re := bp_trace_re_nonneg hWB_bp
    rcases htr_nn.eq_or_lt with h0 | hpos
    · change (WB * rev T).trace.re ≤ (rev W * rev T).trace.re * WB.trace.re
      rw [bp_eq_zero_of_trace_re_eq_zero hWB_bp h0.symm, Matrix.zero_mul, trace_zero, Complex.zero_re, mul_zero]
    · let W1 : State N M := ((WB.trace.re⁻¹ : ℝ) : ℂ) • rev WB
      have hrev_rev' (X : State M N) : rev (rev X) = X := by ext ⟨a, c⟩ ⟨b, d⟩; rfl
      have hW1_bp : IsProductPositive W1 := bp_smul_pos (rev_bp hWB_bp) (inv_pos.mpr hpos).le
      have hW1_tr : W1.trace.re = 1 := by
        dsimp only [W1]; rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        have : (rev WB).trace = WB.trace := by
          simp only [rev, Matrix.trace, Matrix.diag]
          exact (Equiv.prodComm (Fin N) (Fin M)).sum_comp fun r => WB r r
        rw [this, inv_mul_cancel₀ hpos.ne']
      have hW1_one : ∃ (m1 : ℝ) (z1 : Fin N × Fin M → ℂ), 0 ≤ m1 ∧
          (W1 + (m1 : ℂ) • vecMulVec z1 (star z1)).PosSemidef := by
        let Zb : Fin N × Fin M → ℂ := fun p => ((B ⊗ₖ (1 : Sq N))ᴴ *ᵥ (fun q => Z q.swap)) p.swap
        refine ⟨WB.trace.re⁻¹ * n_neg, Zb, mul_nonneg (inv_pos.mpr hpos).le hn_nn, ?_⟩
        have hRrev : (rev R).PosSemidef := hR_psd.submatrix Prod.swap
        have hBRB : ((B ⊗ₖ (1 : Sq N))ᴴ * rev R * (B ⊗ₖ (1 : Sq N))).PosSemidef :=
          hRrev.conjTranspose_mul_mul_same _
        have hrev_BRB : (rev ((B ⊗ₖ (1 : Sq N))ᴴ * rev R * (B ⊗ₖ (1 : Sq N)))).PosSemidef :=
          hBRB.submatrix Prod.swap
        have heq : W1 + ((WB.trace.re⁻¹ * n_neg : ℝ) : ℂ) • vecMulVec Zb (star Zb) =
            ((WB.trace.re⁻¹ : ℝ) : ℂ) • rev ((B ⊗ₖ (1 : Sq N))ᴴ * rev R * (B ⊗ₖ (1 : Sq N))) := by
          have hvv : vecMulVec Zb (star Zb) =
              rev ((B ⊗ₖ (1 : Sq N))ᴴ * rev (vecMulVec Z (star Z)) * (B ⊗ₖ (1 : Sq N))) := by
            ext p q; simp only [rev, Zb, Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct,
              Pi.star_apply, conjTranspose_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
          have hrev_R : rev R = rev W + (n_neg : ℂ) • rev (vecMulVec Z (star Z)) := by
            ext p q; simp [R, rev]
          have hrev_add (X Y : State M N) : rev (X + Y) = rev X + rev Y := by ext p q; rfl
          have hrev_smul (c : ℂ) (X : State M N) : rev (c • X) = c • rev X := by ext p q; rfl
          rw [hvv, hrev_R, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            hrev_add, hrev_smul]; dsimp only [W1, WB]
          simp only [smul_add, smul_smul, Complex.ofReal_mul]
        rw [heq]; exact hrev_BRB.smul (by exact_mod_cast (inv_pos.mpr hpos).le)
      have hle := hW1_le W1 hW1_bp hW1_tr hW1_one
      rw [hrev_WT]
      have htr_eq : (W1 * T).trace.re = WB.trace.re⁻¹ * (WB * rev T).trace.re := by
        dsimp only [W1]; rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
        congr 2
        have h1 : (rev WB * T).trace = (rev (rev WB * T)).trace := (hrev_tr _).symm
        rw [h1, hrev_mul, hrev_rev']
      rw [htr_eq] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm] at hmul; exact hmul
  -- Combine `hD_plus_WT` with `hstatA` and `hstatB`!
  have hTrB_add {n' m' : ℕ} (X Y : State n' m') : TrB (X + Y) = TrB X + TrB Y := by
    ext i j; simp [TrB, Finset.sum_add_distrib]
  have hTrB_smul {n' m' : ℕ} (c : ℂ) (X : State n' m') : TrB (c • X) = c • TrB X := by
    ext i j; simp [TrB, Finset.mul_sum]
  have hDA : TrB D = ((C * n_neg : ℝ) : ℂ) • TrB (vecMulVec Z (star Z)) - ((F - 1 : ℝ) : ℂ) • TrB W := by
    have h1 := congrArg TrB hD_plus_WT
    rw [hTrB_add D (W * T), hTrB_add W _, hTrB_smul, ← hstatA] at h1
    ext i j; have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    push_cast at hij ⊢; linear_combination hij
  have hDB : TrB (rev D) = ((C * n_neg : ℝ) : ℂ) • TrB (rev (vecMulVec Z (star Z))) -
      ((F - 1 : ℝ) : ℂ) • TrB (rev W) := by
    have hrev_eq : rev D + rev (W * T) = rev W + ((C * n_neg : ℝ) : ℂ) • rev (vecMulVec Z (star Z)) := by
      ext p q; exact congrFun (congrFun hD_plus_WT p.swap) q.swap
    have h1 := congrArg TrB hrev_eq
    rw [hTrB_add, hTrB_add, hTrB_smul, ← hstatB] at h1
    ext i j; have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
    push_cast at hij ⊢; linear_combination hij
  exact ⟨t, n_neg, r, s, W, Z, U, V, ht_gt, ht_lt, hn_pos, hn_half, hW, hWtr, hZ, hU, hV,
    hUV, hZU, hZV, hs0, hsr, hWZ, hWU, hWV, hR_psd, hQ_psd, h_rs_eq, hF_gt, hDA, hDB⟩

/-! ## Section 3: Schmidt-Rank Induction Step (`k = 2` via `2 × 2` PPT, `k ≥ 3` via Schur + 4th-Root + `Single149Cert`) -/

/-- Helper: `TrB ((QA ⊗ QB)ᴴ * M * (QA ⊗ QB)) = QAᴴ * TrB M * QA` when `QB ∈ U(M)`. -/
private lemma TrB_conj_local {N M : ℕ} (QA : Sq N) {QB : Sq M} (hQB : QB * QBᴴ = 1) (A : State N M) :
    TrB ((QA ⊗ₖ QB)ᴴ * A * (QA ⊗ₖ QB)) = QAᴴ * TrB A * QA := by
  ext a c
  have h1 : TrB ((QA ⊗ₖ QB)ᴴ * A * (QA ⊗ₖ QB)) a c =
      ∑ r2 : Fin N, ∑ s2 : Fin M, ∑ r1 : Fin N, ∑ s1 : Fin M,
        star (QA r1 a) * A (r1, s1) (r2, s2) * QA r2 c * (∑ j : Fin M, QB s2 j * star (QB s1 j)) := by
    simp only [TrB, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply,
      star_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s1 _ => ?_
    exact Finset.sum_congr rfl fun j _ => by ring
  have hQB_sum (s1 s2 : Fin M) : (∑ j : Fin M, QB s2 j * star (QB s1 j)) = if s2 = s1 then 1 else 0 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun hQB s2) s1
  rw [h1]; simp only [hQB_sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  simp only [TrB, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r2 _ => ?_
  rw [Finset.sum_comm]

/-- Helper: `TrB (rev ((QA ⊗ QB)ᴴ * M * (QA ⊗ QB))) = QBᴴ * TrB (rev M) * QB` when `QA ∈ U(N)`. -/
private lemma TrB_rev_conj_local {N M : ℕ} {QA : Sq N} (hQA : QA * QAᴴ = 1) (QB : Sq M) (A : State N M) :
    TrB (rev ((QA ⊗ₖ QB)ᴴ * A * (QA ⊗ₖ QB))) = QBᴴ * TrB (rev A) * QB := by
  have hswap : rev ((QA ⊗ₖ QB)ᴴ * A * (QA ⊗ₖ QB)) = (QB ⊗ₖ QA)ᴴ * rev A * (QB ⊗ₖ QA) := by
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [rev, Prod.swap_prod_mk, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply,
      kroneckerMap_apply, star_mul, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun s2 _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun s1 _ => by ring
  rw [hswap, TrB_conj_local QB hQA (rev A)]

/-- Split a sum over `Fin (n+1) × Fin (m+1)` into corner `(ik, jk)`, deleted row, deleted col, and `L`. -/
private lemma sum_split_succAbove {n m : ℕ} (ik : Fin (n + 1)) (jk : Fin (m + 1))
    {α : Type} [AddCommMonoid α] (g : Fin (n + 1) × Fin (m + 1) → α) :
    ∑ p : Fin (n + 1) × Fin (m + 1), g p =
      g (ik, jk) + (∑ b_idx : Fin m, g (ik, jk.succAbove b_idx)) +
      (∑ a_idx : Fin n, g (ik.succAbove a_idx, jk)) +
      ∑ p : Fin n × Fin m, g (ik.succAbove p.1, jk.succAbove p.2) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_succAbove _ ik, Fin.sum_univ_succAbove _ jk]
  have h2 : ∑ a_idx : Fin n, ∑ j : Fin (m + 1), g (ik.succAbove a_idx, j) =
      (∑ a_idx : Fin n, g (ik.succAbove a_idx, jk)) +
      ∑ p : Fin n × Fin m, g (ik.succAbove p.1, jk.succAbove p.2) := by
    simp_rw [Fin.sum_univ_succAbove _ jk, Finset.sum_add_distrib, Fintype.sum_prod_type]
  rw [h2]; simp only [add_assoc]

/-- Case `k = 2` of the induction step (`PROOF_v149 §2`): compress to top-left `2 × 2` corner and
derive a contradiction via `ppt_2x2_X_cost_nonneg`. -/
private lemma single_neg_step_k2 {N M : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M)
    {t n_neg r s : ℝ} {W0 : State N M} {Z0 U0 V0 : Fin N × Fin M → ℂ}
    (htlo : Real.sqrt 2 - 1 < t) (hthi : t < 1) (ha_pos : 0 < 1 - t ^ 2)
    (hF_gt : 1 < (t + 1 / t) * n_neg)
    (hW0_bp : IsProductPositive W0) (hs0 : 0 ≤ s) (hsr : s ≤ r)
    (hR0_psd : (W0 + (n_neg : ℂ) • vecMulVec Z0 (star Z0)).PosSemidef)
    (hQ0_psd : (W0 + (n_neg : ℂ) • vecMulVec Z0 (star Z0) - (r : ℂ) • vecMulVec U0 (star U0) -
      (s : ℂ) • vecMulVec V0 (star V0)).PosSemidef)
    (hD0_psd : (((t ^ 2 : ℝ) : ℂ) • (W0 + (n_neg : ℂ) • vecMulVec Z0 (star Z0)) +
      ((1 - t ^ 2 : ℝ) : ℂ) • (W0 + (n_neg : ℂ) • vecMulVec Z0 (star Z0) -
        (r : ℂ) • vecMulVec U0 (star U0) - (s : ℂ) • vecMulVec V0 (star V0))).PosSemidef)
    (hR0_Z0 : (W0 + (n_neg : ℂ) • vecMulVec Z0 (star Z0)) *ᵥ Z0 = 0)
    (hD0_tr : ((((t ^ 2 : ℝ) : ℂ) • (W0 + (n_neg : ℂ) • vecMulVec Z0 (star Z0)) +
      ((1 - t ^ 2 : ℝ) : ℂ) • (W0 + (n_neg : ℂ) • vecMulVec Z0 (star Z0) -
        (r : ℂ) • vecMulVec U0 (star U0) - (s : ℂ) • vecMulVec V0 (star V0)))).trace.re =
      (t ^ 2 + 2 * t) * n_neg - ((t + 1 / t) * n_neg - 1))
    {v : Fin N → ℝ} (hv_nn : ∀ i, 0 ≤ v i) (hv_sum : ∑ i, v i = 1)
    (hk_iff : ∀ i : Fin N, 0 < v i ↔ i.val < 2)
    (hZ_sch : ∀ (i : Fin N) (j : Fin M), Z0 (i, j) = if i.val = j.val ∧ i.val < 2 then (Real.sqrt (v i) : ℂ) else 0) :
    False := by
  let a : ℝ := 1 - t ^ 2
  let b : ℝ := 2 * t + t ^ 2 - 1
  let C : ℝ := t ^ 2 + 2 * t
  let R0 : State N M := W0 + (n_neg : ℂ) • vecMulVec Z0 (star Z0)
  let Q0 : State N M := R0 - (r : ℂ) • vecMulVec U0 (star U0) - (s : ℂ) • vecMulVec V0 (star V0)
  let D0 : State N M := ((t ^ 2 : ℝ) : ℂ) • R0 + (a : ℂ) • Q0
  let emb2 : Fin 2 × Fin 2 → Fin N × Fin M := fun p => (⟨p.1.val, by omega⟩, ⟨p.2.val, by omega⟩)
  let W2 : State 2 2 := fun p q => W0 (emb2 p) (emb2 q)
  let R2 : State 2 2 := fun p q => R0 (emb2 p) (emb2 q)
  let Q2 : State 2 2 := fun p q => Q0 (emb2 p) (emb2 q)
  let D2 : State 2 2 := fun p q => D0 (emb2 p) (emb2 q)
  let Z2 : Fin 2 × Fin 2 → ℂ := fun p => Z0 (emb2 p)
  let U2 : Fin 2 × Fin 2 → ℂ := fun p => U0 (emb2 p)
  let V2 : Fin 2 × Fin 2 → ℂ := fun p => V0 (emb2 p)
  have hW2_bp : IsProductPositive W2 := by
    refine ⟨?_, fun x y => ?_⟩
    · ext p q; rw [conjTranspose_apply]; exact congrFun (congrFun hW0_bp.1.eq (emb2 p)) (emb2 q)
    · let xE : Fin N → ℂ := fun i => if h : i.val < 2 then x ⟨i.val, h⟩ else 0
      let yE : Fin M → ℂ := fun j => if h : j.val < 2 then y ⟨j.val, h⟩ else 0
      have hsum_N (f : Fin N → ℂ) (hf : ∀ i : Fin N, 2 ≤ i.val → f i = 0) :
          ∑ i : Fin N, f i = ∑ i : Fin 2, f ⟨i.val, by omega⟩ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N => i.val < 2)]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin N => ¬ i.val < 2), f i = 0 :=
          Finset.sum_eq_zero fun i hi => hf i (by have := (Finset.mem_filter.mp hi).2; omega)
        rw [h0, add_zero]
        refine (Finset.sum_bij (fun (i : Fin 2) _ => (⟨i.val, by omega⟩ : Fin N))
          (fun i _ => Finset.mem_filter.mpr ⟨mem_univ _, i.isLt⟩)
          (fun a _ c _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun b hb => ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)).symm
      have hsum_M (f : Fin M → ℂ) (hf : ∀ j : Fin M, 2 ≤ j.val → f j = 0) :
          ∑ j : Fin M, f j = ∑ j : Fin 2, f ⟨j.val, by omega⟩ := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin M => j.val < 2)]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin M => ¬ j.val < 2), f j = 0 :=
          Finset.sum_eq_zero fun j hj => hf j (by have := (Finset.mem_filter.mp hj).2; omega)
        rw [h0, add_zero]
        refine (Finset.sum_bij (fun (j : Fin 2) _ => (⟨j.val, by omega⟩ : Fin M))
          (fun j _ => Finset.mem_filter.mpr ⟨mem_univ _, j.isLt⟩)
          (fun a _ c _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun b hb => ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, mem_univ _, Fin.ext rfl⟩)
          (fun _ _ => rfl)).symm
      have hxE0 (i : Fin N) (hi : 2 ≤ i.val) : xE i = 0 := by simp only [xE, show ¬ i.val < 2 by omega, ↓reduceDIte]
      have hyE0 (j : Fin M) (hj : 2 ≤ j.val) : yE j = 0 := by simp only [yE, show ¬ j.val < 2 by omega, ↓reduceDIte]
      have hsum_eq : star (fun p : Fin 2 × Fin 2 => x p.1 * y p.2) ⬝ᵥ W2 *ᵥ (fun p => x p.1 * y p.2) =
          star (fun p : Fin N × Fin M => xE p.1 * yE p.2) ⬝ᵥ W0 *ᵥ (fun p => xE p.1 * yE p.2) := by
        simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply]
        symm
        rw [hsum_N _ (fun i hi => Finset.sum_eq_zero fun j _ => by rw [hxE0 i hi, zero_mul, star_zero, zero_mul])]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsum_M _ (fun j hj => by rw [hyE0 j hj, mul_zero, star_zero, zero_mul])]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        · simp only [xE, yE, i.isLt, j.isLt, ↓reduceDIte]
        · rw [hsum_N _ (fun i' hi' => Finset.sum_eq_zero fun j' _ => by rw [hxE0 i' hi', zero_mul, mul_zero])]
          refine Finset.sum_congr rfl fun i' _ => ?_
          rw [hsum_M _ (fun j' hj' => by rw [hyE0 j' hj', mul_zero, mul_zero])]
          refine Finset.sum_congr rfl fun j' _ => ?_
          simp only [xE, yE, i'.isLt, j'.isLt, ↓reduceDIte]; rfl
      rw [hsum_eq]; exact hW0_bp.2 xE yE
  have hZ2_n : (star Z2 ⬝ᵥ Z2).re = 1 := by
    have h1 : (star Z2 ⬝ᵥ Z2).re = v ⟨0, by omega⟩ + v ⟨1, by omega⟩ := by
      rw [norm_sq_eq_dot_re, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have h00 : Z2 (0, 0) = (Real.sqrt (v ⟨0, by omega⟩) : ℂ) := by
        simp only [Z2, emb2, Fin.val_zero]; rw [hZ_sch ⟨0, by omega⟩ ⟨0, by omega⟩]; simp
      have h01 : Z2 (0, 1) = 0 := by
        simp only [Z2, emb2, Fin.val_zero, Fin.val_one]; rw [hZ_sch ⟨0, by omega⟩ ⟨1, by omega⟩]; simp
      have h10 : Z2 (1, 0) = 0 := by
        simp only [Z2, emb2, Fin.val_zero, Fin.val_one]; rw [hZ_sch ⟨1, by omega⟩ ⟨0, by omega⟩]; simp
      have h11 : Z2 (1, 1) = (Real.sqrt (v ⟨1, by omega⟩) : ℂ) := by
        simp only [Z2, emb2, Fin.val_one]; rw [hZ_sch ⟨1, by omega⟩ ⟨1, by omega⟩]; simp
      rw [h00, h01, h10, h11]
      simp only [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hv_nn _), norm_zero, zero_pow two_ne_zero, add_zero, zero_add]
    have h2 : v ⟨0, by omega⟩ + v ⟨1, by omega⟩ = 1 := by
      have h01ne : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [← hv_sum, Finset.sum_eq_add (⟨0, by omega⟩ : Fin N) (⟨1, by omega⟩ : Fin N) h01ne]
      · rintro i _ ⟨hi0, hi1⟩
        have hge : 2 ≤ i.val := by
          have h1 : i.val ≠ 0 := fun e => hi0 (Fin.ext e)
          have h2 : i.val ≠ 1 := fun e => hi1 (Fin.ext e)
          omega
        exact le_antisymm (not_lt.mp fun hp => by have := (hk_iff i).mp hp; omega) (hv_nn i)
      · intro h; exact absurd (mem_univ _) h
      · intro h; exact absurd (mem_univ _) h
    linarith only [h1, h2]
  have hR2_psd : R2.PosSemidef := hR0_psd.submatrix emb2
  have hQ2_psd : Q2.PosSemidef := hQ0_psd.submatrix emb2
  have hR2_eq : R2 = Q2 + (r : ℂ) • vecMulVec U2 (star U2) + (s : ℂ) • vecMulVec V2 (star V2) := by
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    dsimp only [R2, Q2, U2, V2, Q0]
    simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]; ring
  have hR2_Z2 : (star Z2 ⬝ᵥ R2 *ᵥ Z2).re = 0 := by
    have hZ0_ext : ∀ p : Fin N × Fin M, ¬ (p.1.val < 2 ∧ p.2.val < 2) → Z0 p = 0 := by
      rintro ⟨i, j⟩ hnot
      rw [hZ_sch i j]
      have hfls : ¬ (i.val = j.val ∧ i.val < 2) := fun ⟨he, hlt⟩ => hnot ⟨hlt, he ▸ hlt⟩
      simp only [hfls, ↓reduceIte]
    have heq : star Z2 ⬝ᵥ R2 *ᵥ Z2 = star Z0 ⬝ᵥ R0 *ᵥ Z0 := by
      have hsum_all (f : Fin N × Fin M → ℂ) (hf : ∀ p, ¬ (p.1.val < 2 ∧ p.2.val < 2) → f p = 0) :
          ∑ p : Fin N × Fin M, f p = ∑ p : Fin 2 × Fin 2, f (emb2 p) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin N × Fin M => p.1.val < 2 ∧ p.2.val < 2)]
        have h0 : ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin M => ¬ (p.1.val < 2 ∧ p.2.val < 2)), f p = 0 :=
          Finset.sum_eq_zero fun p hp => hf p (Finset.mem_filter.mp hp).2
        rw [h0, add_zero]
        refine (Finset.sum_bij (fun (p : Fin 2 × Fin 2) _ => emb2 p)
          (fun p _ => Finset.mem_filter.mpr ⟨mem_univ _, p.1.isLt, p.2.isLt⟩)
          (fun a _ c _ h => Prod.ext (Fin.ext (by simpa [emb2] using congrArg (fun x => x.1.val) h))
            (Fin.ext (by simpa [emb2] using congrArg (fun x => x.2.val) h)))
          (fun b hb => ⟨(⟨b.1.val, (Finset.mem_filter.mp hb).2.1⟩, ⟨b.2.val, (Finset.mem_filter.mp hb).2.2⟩),
            mem_univ _, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩)
          (fun _ _ => rfl)).symm
      simp only [dotProduct, mulVec, Pi.star_apply]
      symm; rw [hsum_all _ (fun p hp => by rw [hZ0_ext p hp, star_zero, zero_mul])]
      refine Finset.sum_congr rfl fun p _ => ?_; congr 1
      exact hsum_all _ (fun q hq => by rw [hZ0_ext q hq, mul_zero])
    rw [heq, hR0_Z0, dotProduct_zero, Complex.zero_re]
  obtain ⟨P2, hP2h, hP2id, hP2tr, hP2Z, hky⟩ :=
    ky_fan_rank2_tail (by norm_num : 4 ≤ Fintype.card (Fin 2 × Fin 2)) hR2_psd hQ2_psd
      (le_trans hs0 hsr) hs0 hZ2_n hR2_eq
  let X2 : State 2 2 := (1 : State 2 2) - (a : ℂ) • P2 + (b : ℂ) • vecMulVec Z2 (star Z2)
  have hX2_nn : 0 ≤ (W2 * X2).trace.re :=
    ppt_2x2_X_cost_nonneg hW2_bp htlo.le hthi.le hZ2_n hP2h hP2id hP2tr hP2Z
  let Pi2 : State 2 2 := 1 - vecMulVec Z2 (star Z2)
  have hX2_split : X2 = ((t ^ 2 : ℝ) : ℂ) • (1 : State 2 2) + (a : ℂ) • (Pi2 - P2) +
      ((a + b : ℝ) : ℂ) • vecMulVec Z2 (star Z2) := by
    dsimp only [X2, Pi2, a, b]; ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  have hW2_eq : W2 = R2 - (n_neg : ℂ) • vecMulVec Z2 (star Z2) := by
    ext p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    dsimp only [W2, R2, Z2, R0]
    simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]; ring
  have hZZ : star Z2 ⬝ᵥ Z2 = 1 := by rw [dot_self_eq_re, hZ2_n, Complex.ofReal_one]
  have hPi2_Z : Pi2 *ᵥ Z2 = 0 := by
    funext p; dsimp only [Pi2]; rw [Matrix.sub_mulVec, one_mulVec, Pi.sub_apply]
    simp only [mulVec, dotProduct, Pi.zero_apply, vecMulVec_apply, Pi.star_apply]
    have h1 : ∑ q, Z2 p * star (Z2 q) * Z2 q = Z2 p * (star Z2 ⬝ᵥ Z2) := by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by simp only [Pi.star_apply]; ring
    rw [h1, hZZ, mul_one, sub_self]
  have hPi2_id : Pi2 * Pi2 = Pi2 := by
    have hPz2 : vecMulVec Z2 (star Z2) * vecMulVec Z2 (star Z2) = vecMulVec Z2 (star Z2) := by
      ext p q; simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
      have h1 : ∑ r, Z2 p * star (Z2 r) * (Z2 r * star (Z2 q)) = (Z2 p * star (Z2 q)) * (star Z2 ⬝ᵥ Z2) := by
        rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by simp only [Pi.star_apply]; ring
      rw [h1, hZZ, mul_one]
    dsimp only [Pi2]; simp [sub_mul, mul_sub, hPz2]
  have hPi2_P2 : Pi2 * P2 = P2 := by
    have h1 : P2 * vecMulVec Z2 (star Z2) = 0 := by ext p q; rw [mul_vecMulVec, hP2Z]; simp [vecMulVec_apply]
    have h2 : vecMulVec Z2 (star Z2) * P2 = 0 := by
      have := congrArg conjTranspose h1
      rwa [conjTranspose_mul, (posSemidef_vecMulVec_self_star Z2).isHermitian.eq, hP2h.eq, conjTranspose_zero] at this
    dsimp only [Pi2]; rw [sub_mul, Matrix.one_mul, h2, sub_zero]
  have hP2_Pi2 : P2 * Pi2 = P2 := by
    have := congrArg conjTranspose hPi2_P2
    rwa [conjTranspose_mul, hP2h.eq, (isHermitian_one.sub (posSemidef_vecMulVec_self_star Z2).isHermitian).eq] at this
  have hW2X2_le : (W2 * X2).trace.re ≤ D2.trace.re - C * n_neg := by
    have htr_R : (R2 * X2).trace.re ≤ D2.trace.re := by
      rw [hX2_split, mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
        trace_add, trace_add, trace_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have hterm2 : (R2 * (Pi2 - P2)).trace.re = ((Pi2 * R2 * Pi2) * (Pi2 - P2)).trace.re := by
        congr 1
        calc (R2 * (Pi2 - P2)).trace = (R2 * ((Pi2 - P2) * Pi2)).trace := by rw [Matrix.sub_mul, hPi2_id, hP2_Pi2]
          _ = (Pi2 * R2 * (Pi2 - P2)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
          _ = (Pi2 * R2 * (Pi2 * (Pi2 - P2))).trace := by rw [Matrix.mul_sub Pi2 Pi2 P2, hPi2_id, hPi2_P2]
          _ = ((Pi2 * R2 * Pi2) * (Pi2 - P2)).trace := by simp only [Matrix.mul_assoc]
      have hterm3 : (R2 * vecMulVec Z2 (star Z2)).trace.re = 0 := by
        rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, hR2_Z2]
      have hD2_tr : D2.trace.re = t ^ 2 * R2.trace.re + a * Q2.trace.re := by
        have hD2_eq : D2 = ((t ^ 2 : ℝ) : ℂ) • R2 + (a : ℂ) • Q2 := by ext p q; rfl
        rw [hD2_eq, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      rw [hterm2, hterm3, mul_zero, add_zero, hD2_tr]
      linarith only [mul_le_mul_of_nonneg_left hky ha_pos.le]
    have htr_Z : (vecMulVec Z2 (star Z2) * X2).trace.re = C := by
      rw [hX2_split, mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
        trace_add, trace_add, trace_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have h1 : (vecMulVec Z2 (star Z2)).trace = 1 := by rw [trace_vecMulVec, dotProduct_comm, hZZ]
      have h2 : (vecMulVec Z2 (star Z2) * (Pi2 - P2)).trace = 0 := by
        rw [Matrix.trace_mul_comm, mul_vecMulVec, Matrix.sub_mulVec, hPi2_Z, hP2Z, sub_self,
          trace_vecMulVec, zero_dotProduct]
      have h3 : (vecMulVec Z2 (star Z2) * vecMulVec Z2 (star Z2)).trace = 1 := by
        rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
        have h4 : vecMulVec Z2 (star Z2) *ᵥ Z2 = Z2 := by
          funext p; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply]
          have h5 : ∑ q, Z2 p * star (Z2 q) * Z2 q = Z2 p * (star Z2 ⬝ᵥ Z2) := by
            rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by simp only [Pi.star_apply]; ring
          rw [h5, hZZ, mul_one]
        rw [h4, hZZ]
      rw [h1, h2, h3]; simp only [mul_one, mul_zero, add_zero, Complex.add_re, Complex.ofReal_re]
      dsimp only [a, b, C]; ring
    rw [hW2_eq, sub_mul, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul, Complex.sub_re,
      Complex.re_ofReal_mul, htr_Z]
    linarith only [htr_R]
  have hD2_le_D0 : D2.trace.re ≤ D0.trace.re := by
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum, D2]
    have hdiag_nn (p : Fin N × Fin M) : 0 ≤ (D0 p p).re :=
      (Complex.nonneg_iff.mp (hD0_psd.diag_nonneg (i := p))).1
    have hinj : Function.Injective emb2 := fun p q h =>
      Prod.ext (Fin.ext (by simpa [emb2] using congrArg (fun x => x.1.val) h))
        (Fin.ext (by simpa [emb2] using congrArg (fun x => x.2.val) h))
    rw [← Finset.sum_image (f := fun p => (D0 p p).re) (fun p _ q _ h => hinj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => hdiag_nn p
  linarith only [hX2_nn, hW2X2_le, hD2_le_D0, hD0_tr, hF_gt]

/-- Fourth-root phase-average bound (`PROOF_v149 §4`): for Schmidt rank `k ≥ 3` with deleted
corner `(ik, jk) = (k-1, k-1)`, `n_neg ≤ √(v_0 v_k) M_edge + √(v_0 v_1) M_L`. -/
private lemma single_neg_fourth_root_bound {n m k : ℕ} (hn2 : 2 ≤ n) (hnm : n ≤ m)
    (hk_ge3 : 3 ≤ k) (hk_le : k ≤ n + 1)
    {n_neg : ℝ} {W0 : State (n + 1) (m + 1)} {Z0 : Fin (n + 1) × Fin (m + 1) → ℂ}
    (hW0_bp : IsProductPositive W0) (hZ0_n : (star Z0 ⬝ᵥ Z0).re = 1)
    (hW0Z0 : W0 *ᵥ Z0 = (-(n_neg : ℂ)) • Z0)
    {v : Fin (n + 1) → ℝ} (hv_anti : Antitone v) (hv_nn : ∀ i, 0 ≤ v i)
    (hk_iff : ∀ i : Fin (n + 1), 0 < v i ↔ i.val < k)
    (hZ_sch : ∀ (i : Fin (n + 1)) (j : Fin (m + 1)),
      Z0 (i, j) = if i.val = j.val ∧ i.val < k then (Real.sqrt (v i) : ℂ) else 0) :
    let ik : Fin (n + 1) := ⟨k - 1, by omega⟩
    let jk : Fin (m + 1) := ⟨k - 1, by omega⟩
    let M_edge : ℝ := (∑ b_idx : Fin m, (W0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re) +
      (∑ a_idx : Fin n, (W0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re)
    let M_L : ℝ := ∑ p : Fin n × Fin m, (W0 (ik.succAbove p.1, jk.succAbove p.2)
      (ik.succAbove p.1, jk.succAbove p.2)).re
    n_neg ≤ Real.sqrt (v ⟨0, by omega⟩ * v ik) * M_edge +
      Real.sqrt (v ⟨0, by omega⟩ * v ⟨1, by omega⟩) * M_L := by
  intro ik jk M_edge M_L
  let vk : ℝ := v ik
  have hvk_pos : 0 < vk := (hk_iff ik).mpr (by dsimp only [ik]; omega)
  let emb : Fin n × Fin m → Fin (n + 1) × Fin (m + 1) := fun p => (ik.succAbove p.1, jk.succAbove p.2)
  let a_wt (i : Fin (n + 1)) : ℝ := Real.sqrt (Real.sqrt (v i))
  let b_vec (i : Fin (n + 1)) : Fin (m + 1) → ℂ :=
    if h : i.val < k then Pi.single ⟨i.val, by omega⟩ 1 else 0
  have havg_raw := fourth_root_phase_avg hW0_bp a_wt b_vec
  dsimp only at havg_raw
  have hz_match : (fun p : Fin (n + 1) × Fin (m + 1) => ((a_wt p.1 ^ 2 : ℝ) : ℂ) * b_vec p.1 p.2) = Z0 := by
    funext ⟨i, j⟩
    rw [hZ_sch i j]; dsimp only [a_wt, b_vec]
    rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    by_cases hi : i.val < k
    · simp only [hi, ↓reduceDIte, Pi.single_apply]
      by_cases hj : j = ⟨i.val, by omega⟩
      · subst hj; simp
      · have hne : i.val ≠ j.val := fun e => hj (Fin.ext e.symm)
        simp [hj, hne]
    · simp [hi]
  rw [hz_match] at havg_raw
  have hZ0W0 : (star Z0 ⬝ᵥ W0 *ᵥ Z0).re = -n_neg := by
    rw [hW0Z0, dotProduct_smul, smul_eq_mul, dot_self_eq_re Z0, hZ0_n, Complex.ofReal_one,
      mul_one, Complex.neg_re, Complex.ofReal_re]
  rw [hZ0W0] at havg_raw
  let term (i : Fin (n + 1)) (l : Fin (n + 1)) : ℝ :=
    (a_wt i ^ 2 * a_wt l ^ 2) * (star (b_vec l) ⬝ᵥ piece W0 i i *ᵥ b_vec l).re
  have hterm_val (i l : Fin (n + 1)) :
      term i l = if hl : l.val < k then
          Real.sqrt (v i * v l) * (W0 (i, ⟨l.val, by omega⟩) (i, ⟨l.val, by omega⟩)).re
        else 0 := by
    dsimp only [term, a_wt, b_vec]
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.sqrt_mul (hv_nn i)]
    by_cases hl : l.val < k
    · simp only [hl, ↓reduceDIte]; congr 1
      simp [dotProduct, mulVec, piece, Pi.single_apply]
    · simp [hl]
  let wt_p (p : Fin (n + 1) × Fin (m + 1)) : ℝ :=
    if p.1 = ik ∧ p.2 = jk then 0
    else if p.1 = ik ∨ p.2 = jk then Real.sqrt (v ⟨0, by omega⟩ * vk)
    else Real.sqrt (v ⟨0, by omega⟩ * v ⟨1, by omega⟩)
  have hwt_sum : ∑ p : Fin (n + 1) × Fin (m + 1), wt_p p * (W0 p p).re =
      Real.sqrt (v ⟨0, by omega⟩ * vk) * M_edge +
      Real.sqrt (v ⟨0, by omega⟩ * v ⟨1, by omega⟩) * M_L := by
    rw [sum_split_succAbove ik jk]
    have ho0 : wt_p (ik, jk) * (W0 (ik, jk) (ik, jk)).re = 0 := by simp [wt_p]
    have hrow_eq : ∑ b_idx : Fin m, wt_p (ik, jk.succAbove b_idx) *
          (W0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re =
        Real.sqrt (v ⟨0, by omega⟩ * vk) *
          ∑ b_idx : Fin m, (W0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b_idx _ => ?_
      have hne : jk.succAbove b_idx ≠ jk := Fin.succAbove_ne jk b_idx
      simp [wt_p, hne]
    have hcol_eq : ∑ a_idx : Fin n, wt_p (ik.succAbove a_idx, jk) *
          (W0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re =
        Real.sqrt (v ⟨0, by omega⟩ * vk) *
          ∑ a_idx : Fin n, (W0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a_idx _ => ?_
      have hne : ik.succAbove a_idx ≠ ik := Fin.succAbove_ne ik a_idx
      simp [wt_p, hne]
    have hL_eq : ∑ p : Fin n × Fin m, wt_p (emb p) * (W0 (emb p) (emb p)).re =
        Real.sqrt (v ⟨0, by omega⟩ * v ⟨1, by omega⟩) * M_L := by
      dsimp only [M_L]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      have h1 : ik.succAbove p.1 ≠ ik := Fin.succAbove_ne ik p.1
      have h2 : jk.succAbove p.2 ≠ jk := Fin.succAbove_ne jk p.2
      simp [wt_p, emb, h1, h2]
    rw [ho0, zero_add, hrow_eq, hcol_eq, hL_eq]; dsimp only [M_edge]; ring
  have hdouble_le : ∑ i : Fin (n + 1), ∑ l ∈ Finset.univ.erase i, term i l ≤
      ∑ p : Fin (n + 1) × Fin (m + 1), wt_p p * (W0 p p).re := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ => ?_
    let Sl : Finset (Fin (n + 1)) := (Finset.univ.erase i).filter (fun l => l.val < k)
    have hfilt : ∑ l ∈ Finset.univ.erase i, term i l = ∑ l ∈ Sl, term i l := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun l : Fin (n + 1) => l.val < k)]
      have h0 : ∑ l ∈ (Finset.univ.erase i).filter (fun l : Fin (n + 1) => ¬ l.val < k), term i l = 0 :=
        Finset.sum_eq_zero fun l hl => by rw [hterm_val]; simp [(Finset.mem_filter.mp hl).2]
      rw [h0, add_zero]
    rw [hfilt]
    have hterm_le (l : Fin (n + 1)) (hl : l ∈ Sl) :
        term i l ≤ wt_p (i, ⟨l.val, by have := (Finset.mem_filter.mp hl).2; omega⟩) *
          (W0 (i, ⟨l.val, by have := (Finset.mem_filter.mp hl).2; omega⟩)
            (i, ⟨l.val, by have := (Finset.mem_filter.mp hl).2; omega⟩)).re := by
      have hl_lt : l.val < k := (Finset.mem_filter.mp hl).2
      have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hl).1).1
      rw [hterm_val]; simp only [hl_lt, ↓reduceDIte]
      refine mul_le_mul_of_nonneg_right ?_ (bp_diag_nonneg hW0_bp i _)
      by_cases hi_lt : i.val < k
      · have hne_o : ¬ (i = ik ∧ (⟨l.val, by omega⟩ : Fin (m + 1)) = jk) := by
          rintro ⟨rfl, hj⟩
          exact hli (Fin.ext (by simpa [ik, jk] using congrArg Fin.val hj))
        by_cases hedge : i = ik ∨ (⟨l.val, by omega⟩ : Fin (m + 1)) = jk
        · dsimp only [wt_p]; simp only [hne_o, ↓reduceIte, hedge]
          apply Real.sqrt_le_sqrt
          rcases hedge with rfl | hj
          · have hle : v l ≤ v ⟨0, by omega⟩ := hv_anti (Nat.zero_le _)
            have : v ik * v l ≤ v ⟨0, by omega⟩ * vk := by dsimp only [vk]; nlinarith only [hle, hvk_pos]
            exact this
          · have hl_eq : l = ik := Fin.ext (by simpa [ik, jk] using congrArg Fin.val hj)
            rw [hl_eq]; exact mul_le_mul_of_nonneg_right (hv_anti (Nat.zero_le _)) hvk_pos.le
        · dsimp only [wt_p]; simp only [hne_o, ↓reduceIte, hedge]
          apply Real.sqrt_le_sqrt
          by_cases hi0 : i.val = 0
          · have hl1 : 1 ≤ l.val := by
              have : l.val ≠ 0 := fun e => hli (Fin.ext (e.trans hi0.symm)); omega
            have hle1 : v l ≤ v ⟨1, by omega⟩ := hv_anti hl1
            have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [hi_eq]; exact mul_le_mul_of_nonneg_left hle1 (hv_nn _)
          · have hi1 : 1 ≤ i.val := by omega
            have hle1 : v i ≤ v ⟨1, by omega⟩ := hv_anti hi1
            have hle0 : v l ≤ v ⟨0, by omega⟩ := hv_anti (Nat.zero_le _)
            nlinarith only [hle1, hle0, hv_nn i, hv_nn l, hv_nn ⟨0, by omega⟩, hv_nn ⟨1, by omega⟩]
      · have hvi0 : v i = 0 := le_antisymm (not_lt.mp fun hp => hi_lt ((hk_iff i).mp hp)) (hv_nn i)
        rw [hvi0, zero_mul, Real.sqrt_zero]
        dsimp only [wt_p]; split_ifs <;> positivity
    let f_emb (l : Fin (n + 1)) : Fin (m + 1) := ⟨l.val, by omega⟩
    have hinj : Function.Injective f_emb := fun a c h => Fin.ext (by simpa [f_emb] using congrArg Fin.val h)
    calc ∑ l ∈ Sl, term i l
        ≤ ∑ l ∈ Sl, wt_p (i, f_emb l) * (W0 (i, f_emb l) (i, f_emb l)).re :=
          Finset.sum_le_sum fun l hl => hterm_le l hl
      _ = ∑ j ∈ Sl.image f_emb, wt_p (i, j) * (W0 (i, j) (i, j)).re :=
          (Finset.sum_image (f := fun j => wt_p (i, j) * (W0 (i, j) (i, j)).re) (fun a _ c _ h => hinj h)).symm
      _ ≤ ∑ j : Fin (m + 1), wt_p (i, j) * (W0 (i, j) (i, j)).re :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
            mul_nonneg (by dsimp only [wt_p]; split_ifs <;> positivity) (bp_diag_nonneg hW0_bp i j)
  linarith only [havg_raw, hdouble_le, hwt_sum]

/-- Core contradiction step assuming `N ≤ M` and an interior maximizer from `exists_max_single_neg`,
given the induction hypothesis on all strictly smaller `min N' M' < N`. -/
private lemma single_neg_ind_step_le {N M : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M)
    (hIH : ∀ (N' M' : ℕ), 2 ≤ N' → 2 ≤ M' → min N' M' < N →
      ∀ (W : State N' M'), IsProductPositive W → W.trace.re = 1 →
      ∀ (n_neg : ℝ), 0 ≤ n_neg →
      ∀ (z : Fin N' × Fin M' → ℂ), (star z ⬝ᵥ z).re = 1 →
      (W + (n_neg : ℂ) • vecMulVec z (star z)).PosSemidef →
      (n_neg = 0 ∨ W *ᵥ z = (-(n_neg : ℂ)) • z) →
      ∀ (P : State N' M'), P.IsHermitian → P * P = P → P.trace = 2 →
      ∀ (t : ℝ), Real.sqrt 2 - 1 ≤ t → t ≤ 1 →
      (1 - t ^ 2) * (W * P).trace.re + (2 * t + t ^ 2 - 1) * n_neg ≤ 1)
    {t n_neg r s : ℝ} {W : State N M} {Z U V : Fin N × Fin M → ℂ}
    (htlo : Real.sqrt 2 - 1 < t) (hthi : t < 1) (hn : 0 < n_neg)
    (hW : IsProductPositive W) (hWtr : W.trace.re = 1)
    (hZ : (star Z ⬝ᵥ Z).re = 1)
    (hs0 : 0 ≤ s) (hsr : s ≤ r)
    (hWZ : W *ᵥ Z = (-(n_neg : ℂ)) • Z)
    (hR_psd : (W + (n_neg : ℂ) • vecMulVec Z (star Z)).PosSemidef)
    (hQ_psd : (W + (n_neg : ℂ) • vecMulVec Z (star Z) - (r : ℂ) • vecMulVec U (star U) -
      (s : ℂ) • vecMulVec V (star V)).PosSemidef)
    (hF_gt : 1 < (t + 1 / t) * n_neg)
    (hDA : TrB (((t ^ 2 : ℝ) : ℂ) • (W + (n_neg : ℂ) • vecMulVec Z (star Z)) +
        ((1 - t ^ 2 : ℝ) : ℂ) • (W + (n_neg : ℂ) • vecMulVec Z (star Z) - (r : ℂ) • vecMulVec U (star U) -
          (s : ℂ) • vecMulVec V (star V))) =
      (((t ^ 2 + 2 * t) * n_neg : ℝ) : ℂ) • TrB (vecMulVec Z (star Z)) -
        (((t + 1 / t) * n_neg - 1 : ℝ) : ℂ) • TrB W)
    (hDB : TrB (rev (((t ^ 2 : ℝ) : ℂ) • (W + (n_neg : ℂ) • vecMulVec Z (star Z)) +
        ((1 - t ^ 2 : ℝ) : ℂ) • (W + (n_neg : ℂ) • vecMulVec Z (star Z) - (r : ℂ) • vecMulVec U (star U) -
          (s : ℂ) • vecMulVec V (star V)))) =
      (((t ^ 2 + 2 * t) * n_neg : ℝ) : ℂ) • TrB (rev (vecMulVec Z (star Z))) -
        (((t + 1 / t) * n_neg - 1 : ℝ) : ℂ) • TrB (rev W)) : False := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have ht_pos : 0 < t := by linarith only [htlo, hs2_ge]
  let a : ℝ := 1 - t ^ 2
  let b : ℝ := 2 * t + t ^ 2 - 1
  let C : ℝ := t ^ 2 + 2 * t
  let F : ℝ := (t + 1 / t) * n_neg
  have ha_pos : 0 < a := by dsimp only [a]; nlinarith only [ht_pos, hthi]
  have hb_pos : 0 < b := by
    have h1 : (Real.sqrt 2 - 1) ^ 2 < t ^ 2 := by nlinarith only [htlo, hs2_ge]
    dsimp only [b]; nlinarith only [h1, hs2, htlo]
  have hC_pos : 0 < C := by dsimp only [C]; nlinarith only [ht_pos]
  -- Rotate into Schmidt basis of `Z` via `schmidt_decomp_unitary`!
  obtain ⟨QA, QB, v, k, hQAu, hQBu, hv_anti, hv_nn, hv_sum, hk_le, hk_iff, hZ_sch⟩ :=
    schmidt_decomp_unitary hNM hZ
  have hQAh_QA : QAᴴ * QA = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQAu
  have hQBh_QB : QBᴴ * QB = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQBu
  have hQA_QAh : QA * QAᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQAu
  have hQB_QBh : QB * QBᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQBu
  let QAB : State N M := QA ⊗ₖ QB
  have hQABh_QAB : QABᴴ * QAB = 1 := by
    dsimp only [QAB]; rw [conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      hQAh_QA, hQBh_QB, one_kronecker_one]
  have hQAB_QABh : QAB * QABᴴ = 1 := mul_conjTranspose_eq_one_any hQABh_QAB
  let W0 : State N M := QABᴴ * W * QAB
  let Z0 : Fin N × Fin M → ℂ := QABᴴ *ᵥ Z
  let U0 : Fin N × Fin M → ℂ := QABᴴ *ᵥ U
  let V0 : Fin N × Fin M → ℂ := QABᴴ *ᵥ V
  let R0 : State N M := W0 + (n_neg : ℂ) • vecMulVec Z0 (star Z0)
  let Q0 : State N M := R0 - (r : ℂ) • vecMulVec U0 (star U0) - (s : ℂ) • vecMulVec V0 (star V0)
  let D0 : State N M := ((t ^ 2 : ℝ) : ℂ) • R0 + (a : ℂ) • Q0
  have hvv_conj (x : Fin N × Fin M → ℂ) :
      vecMulVec (QABᴴ *ᵥ x) (star (QABᴴ *ᵥ x)) = QABᴴ * vecMulVec x (star x) * QAB := by
    ext p q; simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Pi.star_apply,
      conjTranspose_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  have hW0_bp : IsProductPositive W0 := by
    refine ⟨?_, fun x y => ?_⟩
    · dsimp only [W0]; rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hW.1.eq,
        conjTranspose_conjTranspose, Matrix.mul_assoc]
    · have hkv : QAB *ᵥ (fun p : Fin N × Fin M => x p.1 * y p.2) =
          fun p => (QA *ᵥ x) p.1 * (QB *ᵥ y) p.2 := by
        funext ⟨i, j⟩; simp only [QAB, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
          Finset.sum_mul, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
      dsimp only [W0]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, hkv]
      exact hW.2 (QA *ᵥ x) (QB *ᵥ y)
  have hW0_tr : W0.trace.re = 1 := by
    dsimp only [W0]; rw [Matrix.trace_mul_cycle, hQAB_QABh, Matrix.one_mul, hWtr]
  have hZ0_n : (star Z0 ⬝ᵥ Z0).re = 1 := by
    dsimp only [Z0]; rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
      hQAB_QABh, one_mulVec, hZ]
  have hW0Z0 : W0 *ᵥ Z0 = (-(n_neg : ℂ)) • Z0 := by
    dsimp only [W0, Z0]
    rw [mulVec_mulVec, show QABᴴ * W * QAB * QABᴴ = QABᴴ * W by
      rw [Matrix.mul_assoc, hQAB_QABh, Matrix.mul_one], ← mulVec_mulVec, hWZ, Matrix.mulVec_smul]
  have hR0_conj : R0 = QABᴴ * (W + (n_neg : ℂ) • vecMulVec Z (star Z)) * QAB := by
    dsimp only [R0, W0, Z0]; rw [hvv_conj]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hQ0_conj : Q0 = QABᴴ * (W + (n_neg : ℂ) • vecMulVec Z (star Z) - (r : ℂ) • vecMulVec U (star U) -
      (s : ℂ) • vecMulVec V (star V)) * QAB := by
    dsimp only [Q0, U0, V0]; rw [hR0_conj, hvv_conj, hvv_conj]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hD0_conj : D0 = QABᴴ * (((t ^ 2 : ℝ) : ℂ) • (W + (n_neg : ℂ) • vecMulVec Z (star Z)) +
      (a : ℂ) • (W + (n_neg : ℂ) • vecMulVec Z (star Z) - (r : ℂ) • vecMulVec U (star U) -
        (s : ℂ) • vecMulVec V (star V))) * QAB := by
    dsimp only [D0]; rw [hR0_conj, hQ0_conj]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hR0_psd : R0.PosSemidef := by rw [hR0_conj]; exact hR_psd.conjTranspose_mul_mul_same QAB
  have hQ0_psd : Q0.PosSemidef := by rw [hQ0_conj]; exact hQ_psd.conjTranspose_mul_mul_same QAB
  have hD0_psd : D0.PosSemidef :=
    (hR0_psd.smul (by exact_mod_cast sq_nonneg t)).add (hQ0_psd.smul (by exact_mod_cast ha_pos.le))
  have hR0_Z0 : R0 *ᵥ Z0 = 0 := by
    dsimp only [R0]; rw [Matrix.add_mulVec, Matrix.smul_mulVec, hW0Z0]
    have h1 : vecMulVec Z0 (star Z0) *ᵥ Z0 = Z0 := by
      funext p; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply]
      have h2 : ∑ q, Z0 p * star (Z0 q) * Z0 q = Z0 p * (star Z0 ⬝ᵥ Z0) := by
        rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by simp only [Pi.star_apply]; ring
      rw [h2, dot_self_eq_re Z0, hZ0_n, Complex.ofReal_one, mul_one]
    rw [h1]; simp
  have hD0A : TrB D0 = ((C * n_neg : ℝ) : ℂ) • TrB (vecMulVec Z0 (star Z0)) - ((F - 1 : ℝ) : ℂ) • TrB W0 := by
    rw [hD0_conj, TrB_conj_local QA hQB_QBh, hDA]
    rw [show W0 = QABᴴ * W * QAB from rfl, TrB_conj_local QA hQB_QBh,
      show vecMulVec Z0 (star Z0) = QABᴴ * vecMulVec Z (star Z) * QAB from hvv_conj Z,
      TrB_conj_local QA hQB_QBh]
    dsimp only [C, F]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hD0B : TrB (rev D0) = ((C * n_neg : ℝ) : ℂ) • TrB (rev (vecMulVec Z0 (star Z0))) -
      ((F - 1 : ℝ) : ℂ) • TrB (rev W0) := by
    rw [hD0_conj, TrB_rev_conj_local hQA_QAh QB, hDB]
    rw [show W0 = QABᴴ * W * QAB from rfl, TrB_rev_conj_local hQA_QAh QB,
      show vecMulVec Z0 (star Z0) = QABᴴ * vecMulVec Z (star Z) * QAB from hvv_conj Z,
      TrB_rev_conj_local hQA_QAh QB]
    dsimp only [C, F]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hD0_tr : D0.trace.re = C * n_neg - (F - 1) := by
    have htr_TrB (X : State N M) : (TrB X).trace = X.trace := by
      simp [TrB, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
    have h1 := congrArg (fun X => X.trace.re) hD0A
    rw [htr_TrB, trace_sub, trace_smul, trace_smul, htr_TrB, htr_TrB, trace_vecMulVec,
      dotProduct_comm, smul_eq_mul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, hZ0_n, hW0_tr, mul_one, mul_one] at h1
    exact h1
  -- Show `2 ≤ k` (Schmidt rank 0 or 1 is impossible)!
  have hk_ge2 : 2 ≤ k := by
    by_contra! hlt
    have hk_ne0 : k ≠ 0 := by
      intro h0
      have hsum0 : ∑ i : Fin N, v i = 0 := Finset.sum_eq_zero fun i _ =>
        le_antisymm (not_lt.mp fun hp => by have := (hk_iff i).mp hp; omega) (hv_nn i)
      linarith only [hv_sum, hsum0]
    have hk1 : k = 1 := by omega
    let e0N : Fin N → ℂ := Pi.single ⟨0, by omega⟩ (1 : ℂ)
    let e0M : Fin M → ℂ := Pi.single ⟨0, by omega⟩ (1 : ℂ)
    have hZ_prod : Z0 = fun p : Fin N × Fin M =>
        ((Real.sqrt (v ⟨0, by omega⟩) : ℂ) * e0N p.1) * e0M p.2 := by
      funext ⟨i, j⟩
      have h := hZ_sch i j; change Z0 (i, j) = _ at h; rw [h, hk1]
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · have hi' : i = ⟨0, by omega⟩ := Fin.ext hi
        have hj' : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [hi', hj']; simp [e0N, e0M]
      · have hj' : j ≠ ⟨0, by omega⟩ := fun e => hj (congrArg Fin.val e)
        have hij : ¬ (i.val = j.val ∧ i.val < 1) := by omega
        simp only [hij, ↓reduceIte, e0M, Pi.single_apply, hj', mul_zero]
      · have hi' : i ≠ ⟨0, by omega⟩ := fun e => hi (congrArg Fin.val e)
        have hij : ¬ (i.val = j.val ∧ i.val < 1) := by omega
        simp only [hij, ↓reduceIte, e0N, Pi.single_apply, hi', mul_zero, zero_mul]
      · have hi' : i ≠ ⟨0, by omega⟩ := fun e => hi (congrArg Fin.val e)
        have hij : ¬ (i.val = j.val ∧ i.val < 1) := by omega
        simp only [hij, ↓reduceIte, e0N, Pi.single_apply, hi', mul_zero, zero_mul]
    have hnn : 0 ≤ (star Z0 ⬝ᵥ W0 *ᵥ Z0).re := by
      rw [hZ_prod]; exact hW0_bp.2 (fun i => (Real.sqrt (v ⟨0, by omega⟩) : ℂ) * e0N i) e0M
    have hneg : (star Z0 ⬝ᵥ W0 *ᵥ Z0).re = -n_neg := by
      rw [hW0Z0, dotProduct_smul, smul_eq_mul, dot_self_eq_re Z0, hZ0_n, Complex.ofReal_one,
        mul_one, Complex.neg_re, Complex.ofReal_re]
    linarith only [hnn, hneg, hn]
  -- Split into `k = 2` (exact `2 × 2` PPT contradiction) vs `3 ≤ k` (Schur + 4th-root + `Single149Cert`)!
  by_cases hk2 : k = 2
  · subst hk2
    exact single_neg_step_k2 hN hNM htlo hthi ha_pos hF_gt hW0_bp hs0 hsr
      hR0_psd hQ0_psd hD0_psd hR0_Z0 hD0_tr hv_nn hv_sum hk_iff (fun i j => hZ_sch i j)
  · -- Case `3 ≤ k ≤ N ≤ M`: write `N = n + 1`, `M = m + 1` (`2 ≤ n`, `2 ≤ m`), drop row/col `k - 1`!
    have hk_ge3 : 3 ≤ k := by omega
    cases N with
    | zero => omega
    | succ n =>
      cases M with
      | zero => omega
      | succ m =>
        have hn2 : 2 ≤ n := by omega
        have hm2 : 2 ≤ m := by omega
        have hmin_lt : min n m < n + 1 := by omega
        let ik : Fin (n + 1) := ⟨k - 1, by omega⟩
        let jk : Fin (m + 1) := ⟨k - 1, by omega⟩
        let vk : ℝ := v ik
        have hvk_pos : 0 < vk := (hk_iff ik).mpr (by dsimp only [ik]; omega)
        have hv1_ge_vk : vk ≤ v ⟨1, by omega⟩ := hv_anti (show (⟨1, by omega⟩ : Fin (n + 1)) ≤ ik by
          show 1 ≤ k - 1; omega)
        have hv0_ge_v1 : v ⟨1, by omega⟩ ≤ v ⟨0, by omega⟩ := hv_anti (by show (0 : ℕ) ≤ 1; omega)
        have hv_sum3 : v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + vk ≤ 1 := by
          let S3 : Finset (Fin (n + 1)) := {⟨0, by omega⟩, ⟨1, by omega⟩, ik}
          have h01 : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ⟨1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have h0k : (⟨0, by omega⟩ : Fin (n + 1)) ≠ ik := by
            intro h; have := congrArg Fin.val h; dsimp only [ik] at this; omega
          have h1k : (⟨1, by omega⟩ : Fin (n + 1)) ≠ ik := by
            intro h; have := congrArg Fin.val h; dsimp only [ik] at this; omega
          have hS3_sum : ∑ i ∈ S3, v i = v ⟨0, by omega⟩ + v ⟨1, by omega⟩ + vk := by
            dsimp only [S3, vk]
            rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h0k⟩),
              Finset.sum_pair h1k]; ring
          rw [← hS3_sum, ← hv_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hv_nn i
        have hvk_lt1 : vk < 1 := by linarith only [hv_sum3, hv1_ge_vk, hv0_ge_v1, hvk_pos]
        have h1mv_pos : 0 < 1 - vk := sub_pos.mpr hvk_lt1
        -- Corner `o = (ik, jk)`, embedding `emb : Fin n × Fin m → Fin (n+1) × Fin (m+1)`!
        let emb : Fin n × Fin m → Fin (n + 1) × Fin (m + 1) := fun p => (ik.succAbove p.1, jk.succAbove p.2)
        let WL : State n m := fun p q => W0 (emb p) (emb q)
        let RL : State n m := fun p q => R0 (emb p) (emb q)
        let QL : State n m := fun p q => Q0 (emb p) (emb q)
        let DL : State n m := fun p q => D0 (emb p) (emb q)
        let UL : Fin n × Fin m → ℂ := fun p => U0 (emb p)
        let VL : Fin n × Fin m → ℂ := fun p => V0 (emb p)
        let f : Fin n × Fin m → ℂ := fun p => W0 (emb p) (ik, jk)
        let Z' : Fin n × Fin m → ℂ := (((Real.sqrt (1 - vk))⁻¹ : ℝ) : ℂ) • (fun p => Z0 (emb p))
        have hZ0_o : Z0 (ik, jk) = (Real.sqrt vk : ℂ) := by
          have h := hZ_sch ik jk; change Z0 (ik, jk) = _ at h; rw [h]; dsimp only [ik, jk, vk]
          have hlt : k - 1 < k := by omega
          simp [hlt]
        have hZ0_row (b_idx : Fin m) : Z0 (ik, jk.succAbove b_idx) = 0 := by
          have h := hZ_sch ik (jk.succAbove b_idx); change Z0 _ = _ at h; rw [h]
          have hne : ik.val ≠ (jk.succAbove b_idx).val := fun e =>
            Fin.succAbove_ne jk b_idx (Fin.ext (by dsimp only [ik, jk] at e ⊢; omega))
          simp [hne]
        have hZ0_col (a_idx : Fin n) : Z0 (ik.succAbove a_idx, jk) = 0 := by
          have h := hZ_sch (ik.succAbove a_idx) jk; change Z0 _ = _ at h; rw [h]
          have hne : (ik.succAbove a_idx).val ≠ jk.val := fun e =>
            Fin.succAbove_ne ik a_idx (Fin.ext (by dsimp only [ik, jk] at e ⊢; omega))
          simp [hne]
        have hZ_L (p : Fin n × Fin m) : Z0 (emb p) = (Real.sqrt (1 - vk) : ℂ) * Z' p := by
          dsimp only [Z', Pi.smul_apply, smul_eq_mul]
          rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr h1mv_pos).ne',
            Complex.ofReal_one, one_mul]
        have hZ'_n : (star Z' ⬝ᵥ Z').re = 1 := by
          have hsumZ : ∑ p : Fin n × Fin m, ‖Z0 (emb p)‖ ^ 2 = 1 - vk := by
            have h1 := sum_split_succAbove ik jk (fun p => ‖Z0 p‖ ^ 2)
            rw [← norm_sq_eq_dot_re, hZ0_n, hZ0_o, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hvk_pos.le] at h1
            have hr0 : ∑ b_idx : Fin m, ‖Z0 (ik, jk.succAbove b_idx)‖ ^ 2 = 0 :=
              Finset.sum_eq_zero fun b_idx _ => by rw [hZ0_row b_idx, norm_zero, zero_pow two_ne_zero]
            have hc0 : ∑ a_idx : Fin n, ‖Z0 (ik.succAbove a_idx, jk)‖ ^ 2 = 0 :=
              Finset.sum_eq_zero fun a_idx _ => by rw [hZ0_col a_idx, norm_zero, zero_pow two_ne_zero]
            rw [hr0, hc0] at h1; linarith only [h1]
          dsimp only [Z']
          rw [norm_sq_eq_dot_re]
          have h2 : ∑ p : Fin n × Fin m, ‖(((Real.sqrt (1 - vk))⁻¹ : ℝ) : ℂ) * Z0 (emb p)‖ ^ 2 =
              (1 - vk)⁻¹ * ∑ p : Fin n × Fin m, ‖Z0 (emb p)‖ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
              inv_pow, Real.sq_sqrt h1mv_pos.le]
          rw [show (∑ p : Fin n × Fin m, ‖((((Real.sqrt (1 - vk))⁻¹ : ℝ) : ℂ) • fun p => Z0 (emb p)) p‖ ^ 2) =
              ∑ p : Fin n × Fin m, ‖(((Real.sqrt (1 - vk))⁻¹ : ℝ) : ℂ) * Z0 (emb p)‖ ^ 2 from rfl,
            h2, hsumZ, inv_mul_cancel₀ h1mv_pos.ne']
        -- Ky Fan rank-2 tail on `L`: obtain `PL` with `PL *ᵥ Z' = 0` and `Re Tr((PiL RL PiL)(PiL - PL)) ≤ Re Tr QL`!
        have hRL_psd : RL.PosSemidef := hR0_psd.submatrix emb
        have hQL_psd : QL.PosSemidef := hQ0_psd.submatrix emb
        have hRL_eq : RL = QL + (r : ℂ) • vecMulVec UL (star UL) + (s : ℂ) • vecMulVec VL (star VL) := by
          ext p q
          simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
          dsimp only [RL, QL, UL, VL, Q0]
          simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]; ring
        have hcardL : 4 ≤ Fintype.card (Fin n × Fin m) := by
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith only [hn2, hm2]
        obtain ⟨PL, hPLh, hPLid, hPLtr, hPLZ, hkyL⟩ :=
          ky_fan_rank2_tail hcardL hRL_psd hQL_psd (le_trans hs0 hsr) hs0 hZ'_n hRL_eq
        let PiL : State n m := 1 - vecMulVec Z' (star Z')
        let X : State n m := (1 : State n m) - (a : ℂ) • PL + (b : ℂ) • vecMulVec Z' (star Z')
        -- Check `X - C |Z'⟩⟨Z'| ⪰ 0` and `C • 1 - X ⪰ 0`!
        have hZ'Z' : star Z' ⬝ᵥ Z' = 1 := by rw [dot_self_eq_re, hZ'_n, Complex.ofReal_one]
        have hPiLh : PiL.IsHermitian := isHermitian_one.sub (posSemidef_vecMulVec_self_star Z').isHermitian
        have hPiLid : PiL * PiL = PiL := by
          have hPz : vecMulVec Z' (star Z') * vecMulVec Z' (star Z') = vecMulVec Z' (star Z') := by
            ext p q; simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
            have h1 : ∑ q', Z' p * star (Z' q') * (Z' q' * star (Z' q)) = (Z' p * star (Z' q)) * (star Z' ⬝ᵥ Z') := by
              rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun q' _ => by simp only [Pi.star_apply]; ring
            rw [h1, hZ'Z', mul_one]
          dsimp only [PiL]; simp [sub_mul, mul_sub, hPz]
        have hPiL_PL : PiL * PL = PL := by
          have h1 : PL * vecMulVec Z' (star Z') = 0 := by ext p q; rw [mul_vecMulVec, hPLZ]; simp [vecMulVec_apply]
          have h2 : vecMulVec Z' (star Z') * PL = 0 := by
            have := congrArg conjTranspose h1
            rwa [conjTranspose_mul, (posSemidef_vecMulVec_self_star Z').isHermitian.eq, hPLh.eq, conjTranspose_zero] at this
          dsimp only [PiL]; rw [sub_mul, Matrix.one_mul, h2, sub_zero]
        have hPL_PiL : PL * PiL = PL := by
          have := congrArg conjTranspose hPiL_PL
          rwa [conjTranspose_mul, hPLh.eq, hPiLh.eq] at this
        have hPiL_psd : PiL.PosSemidef := posSemidef_of_herm_idem hPiLh hPiLid
        have hPL_psd : PL.PosSemidef := posSemidef_of_herm_idem hPLh hPLid
        have hPiLmP_psd : (PiL - PL).PosSemidef := posSemidef_of_herm_idem (hPiLh.sub hPLh) (by
          calc (PiL - PL) * (PiL - PL)
              = PiL * PiL - PiL * PL - PL * PiL + PL * PL := by noncomm_ring
            _ = PiL - PL := by rw [hPiLid, hPiL_PL, hPL_PiL, hPLid]; abel)
        have hX_ge : (X - (C : ℂ) • vecMulVec Z' (star Z')).PosSemidef := by
          have heq : X - (C : ℂ) • vecMulVec Z' (star Z') = ((t ^ 2 : ℝ) : ℂ) • PiL + (a : ℂ) • (PiL - PL) := by
            dsimp only [X, PiL, a, b, C]; ext p q
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
          rw [heq]; exact (hPiL_psd.smul (by exact_mod_cast sq_nonneg t)).add (hPiLmP_psd.smul (by exact_mod_cast ha_pos.le))
        have hX_le : ((C : ℂ) • (1 : State n m) - X).PosSemidef := by
          have heq : (C : ℂ) • (1 : State n m) - X = (b : ℂ) • PiL + (a : ℂ) • PL := by
            dsimp only [X, PiL, a, b, C]; ext p q
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
          rw [heq]; exact (hPiL_psd.smul (by exact_mod_cast hb_pos.le)).add (hPL_psd.smul (by exact_mod_cast ha_pos.le))
        have hX_psd : X.PosSemidef := by
          have heq : X = (X - (C : ℂ) • vecMulVec Z' (star Z')) + (C : ℂ) • vecMulVec Z' (star Z') := by abel
          rw [heq]; exact hX_ge.add ((posSemidef_vecMulVec_self_star Z').smul (by exact_mod_cast hC_pos.le))
        -- Prove `hIH_X`: every at-most-one-neg BP `V` on `L` satisfies `0 ≤ Re Tr(V X)` by IH!
        have hIH_X : ∀ V : State n m, IsProductPositive V →
            (∃ (m_neg : ℝ) (zV : Fin n × Fin m → ℂ), 0 ≤ m_neg ∧
              (V + (m_neg : ℂ) • vecMulVec zV (star zV)).PosSemidef) →
            0 ≤ (V * X).trace.re := by
          intro V hV ⟨m_neg, zV, hm_nn, hVshift⟩
          have htr_nn : 0 ≤ V.trace.re := bp_trace_re_nonneg hV
          rcases htr_nn.eq_or_lt with h0 | hpos
          · rw [bp_eq_zero_of_trace_re_eq_zero hV h0.symm, Matrix.zero_mul, trace_zero, Complex.zero_re]
          · let V1 : State n m := ((V.trace.re⁻¹ : ℝ) : ℂ) • V
            have hV1_bp : IsProductPositive V1 := bp_smul_pos hV (inv_pos.mpr hpos).le
            have hV1_tr : V1.trace.re = 1 := by
              dsimp only [V1]; rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul, inv_mul_cancel₀ hpos.ne']
            have hV1_shift : (V1 + ((V.trace.re⁻¹ * m_neg : ℝ) : ℂ) • vecMulVec zV (star zV)).PosSemidef := by
              have heq : V1 + ((V.trace.re⁻¹ * m_neg : ℝ) : ℂ) • vecMulVec zV (star zV) =
                  ((V.trace.re⁻¹ : ℝ) : ℂ) • (V + (m_neg : ℂ) • vecMulVec zV (star zV)) := by
                dsimp only [V1]; simp only [smul_add, smul_smul, Complex.ofReal_mul]
              rw [heq]; exact hVshift.smul (by exact_mod_cast (inv_pos.mpr hpos).le)
            suffices h1 : 0 ≤ (V1 * X).trace.re by
              dsimp only [V1] at h1
              rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h1
              have := mul_nonneg hpos.le h1
              rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at this
            rcases atMostOneNeg_eigenpair hV1_bp.1 (mul_nonneg (inv_pos.mpr hpos).le hm_nn) hV1_shift with
              hV1_psd | ⟨me, ze, hme_pos, hze_n, hV1ze, hV1_R, _⟩
            · exact posSemidef_trace_mul_nonneg hV1_psd hX_psd
            · have hbd := hIH n m hn2 hm2 hmin_lt V1 hV1_bp hV1_tr me hme_pos.le ze hze_n hV1_R
                (Or.inr hV1ze) PL hPLh hPLid hPLtr t htlo.le hthi.le
              have hZ'_lb : -(star Z' ⬝ᵥ V1 *ᵥ Z').re ≤ me := by
                have hnn := (Complex.nonneg_iff.mp (hV1_R.dotProduct_mulVec_nonneg Z')).1
                have hv : (star Z' ⬝ᵥ vecMulVec ze (star ze) *ᵥ Z').re = ‖star ze ⬝ᵥ Z'‖ ^ 2 := by
                  have h1 : star Z' ⬝ᵥ vecMulVec ze (star ze) *ᵥ Z' = star (star ze ⬝ᵥ Z') * (star ze ⬝ᵥ Z') := by
                    rw [← dot_conj_symm_any ze Z']
                    simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply]
                    calc ∑ p, star (Z' p) * ∑ q, ze p * star (ze q) * Z' q
                        = ∑ p, ∑ q, (star (Z' p) * ze p) * (star (ze q) * Z' q) := by
                            refine Finset.sum_congr rfl fun p _ => ?_
                            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
                      _ = (∑ p, star (Z' p) * ze p) * (∑ q, star (ze q) * Z' q) := by
                            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
                  rw [h1, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
                rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re,
                  Matrix.smul_mulVec (me : ℂ) (vecMulVec ze (star ze)) Z',
                  dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hv] at hnn
                have hcs := cauchy_schwarz_dot ze Z'; rw [hze_n, hZ'_n, one_mul] at hcs
                nlinarith only [hnn, hcs, hme_pos]
              have hVX : (V1 * X).trace.re = 1 - a * (V1 * PL).trace.re + b * (star Z' ⬝ᵥ V1 *ᵥ Z').re := by
                dsimp only [X]
                rw [Matrix.mul_add V1, Matrix.mul_sub V1, Matrix.mul_one,
                  Matrix.mul_smul V1 (a : ℂ) PL, Matrix.mul_smul V1 (b : ℂ) (vecMulVec Z' (star Z')),
                  trace_add, trace_sub, trace_smul (a : ℂ), trace_smul (b : ℂ),
                  smul_eq_mul, smul_eq_mul, mul_vecMulVec, trace_vecMulVec, dotProduct_comm,
                  Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hV1_tr]
              rw [hVX]; dsimp only [a, b] at hbd ⊢; nlinarith only [hbd, hZ'_lb, hb_pos]
        -- Define `w, d_row, d_col, d, c0` and prove all inequalities from `PROOF_v149 §§2-3`!
        let w : ℝ := (W0 (ik, jk) (ik, jk)).re / n_neg
        have hw0 : 0 ≤ w := div_nonneg (bp_diag_nonneg hW0_bp ik jk) hn.le
        have hWo : (W0 (ik, jk) (ik, jk)).re = n_neg * w := by dsimp only [w]; field_simp [hn.ne']
        let d_row : ℝ := (∑ b_idx : Fin m, (D0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re) / n_neg
        let d_col : ℝ := (∑ a_idx : Fin n, (D0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re) / n_neg
        let d : ℝ := max d_row d_col
        have hD0_diag_nn (p : Fin (n + 1) × Fin (m + 1)) : 0 ≤ (D0 p p).re :=
          (Complex.nonneg_iff.mp (hD0_psd.diag_nonneg (i := p))).1
        have hd_row0 : 0 ≤ d_row := div_nonneg (Finset.sum_nonneg fun _ _ => hD0_diag_nn _) hn.le
        have hd_col0 : 0 ≤ d_col := div_nonneg (Finset.sum_nonneg fun _ _ => hD0_diag_nn _) hn.le
        have hd0 : 0 ≤ d := le_trans hd_row0 (le_max_left _ _)
        -- Marginals of `D0` at `ik` and `jk`:
        have hD0_row_eq : (D0 (ik, jk) (ik, jk)).re + n_neg * d_row =
            C * n_neg * vk - (F - 1) * (∑ j : Fin (m + 1), (W0 (ik, j) (ik, j)).re) := by
          have h := congrArg Complex.re (congrFun (congrFun hD0A ik) ik)
          simp only [TrB, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
            Complex.re_ofReal_mul, Complex.re_sum, vecMulVec_apply, Pi.star_apply] at h
          have hL : ∑ j : Fin (m + 1), (D0 (ik, j) (ik, j)).re = (D0 (ik, jk) (ik, jk)).re + n_neg * d_row := by
            rw [Fin.sum_univ_succAbove _ jk]; dsimp only [d_row]; field_simp [hn.ne']
          have hZ_row : ∑ j : Fin (m + 1), (Z0 (ik, j) * star (Z0 (ik, j))).re = vk := by
            rw [Fin.sum_univ_succAbove _ jk, hZ0_o]
            have h0 : ∑ b_idx : Fin m, (Z0 (ik, jk.succAbove b_idx) * star (Z0 (ik, jk.succAbove b_idx))).re = 0 :=
              Finset.sum_eq_zero fun b_idx _ => by rw [hZ0_row b_idx, zero_mul, Complex.zero_re]
            rw [h0, add_zero, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt hvk_pos.le, Complex.ofReal_re]
          rw [hL, hZ_row] at h; exact h
        have hD0_col_eq : (D0 (ik, jk) (ik, jk)).re + n_neg * d_col =
            C * n_neg * vk - (F - 1) * (∑ i : Fin (n + 1), (W0 (i, jk) (i, jk)).re) := by
          have h := congrArg Complex.re (congrFun (congrFun hD0B jk) jk)
          simp only [TrB, rev, Prod.swap_prod_mk, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum, vecMulVec_apply, Pi.star_apply] at h
          have hL : ∑ i : Fin (n + 1), (D0 (i, jk) (i, jk)).re = (D0 (ik, jk) (ik, jk)).re + n_neg * d_col := by
            rw [Fin.sum_univ_succAbove _ ik]; dsimp only [d_col]; field_simp [hn.ne']
          have hZ_col : ∑ i : Fin (n + 1), (Z0 (i, jk) * star (Z0 (i, jk))).re = vk := by
            rw [Fin.sum_univ_succAbove _ ik, hZ0_o]
            have h0 : ∑ a_idx : Fin n, (Z0 (ik.succAbove a_idx, jk) * star (Z0 (ik.succAbove a_idx, jk))).re = 0 :=
              Finset.sum_eq_zero fun a_idx _ => by rw [hZ0_col a_idx, zero_mul, Complex.zero_re]
            rw [h0, add_zero, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
              Real.mul_self_sqrt hvk_pos.le, Complex.ofReal_re]
          rw [hL, hZ_col] at h; exact h
        have hD0_oo_lb : t ^ 2 * n_neg * (w + vk) ≤ (D0 (ik, jk) (ik, jk)).re := by
          have hQoo : 0 ≤ (Q0 (ik, jk) (ik, jk)).re := (Complex.nonneg_iff.mp (hQ0_psd.diag_nonneg (i := (ik, jk)))).1
          have hRoo : (R0 (ik, jk) (ik, jk)).re = n_neg * (w + vk) := by
            dsimp only [R0]; simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
              smul_eq_mul, Complex.add_re, hWo, hZ0_o, Complex.star_def,
              Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hvk_pos.le, Complex.ofReal_re]
            ring
          have hDoo : (D0 (ik, jk) (ik, jk)).re = t ^ 2 * (R0 (ik, jk) (ik, jk)).re + a * (Q0 (ik, jk) (ik, jk)).re := by
            dsimp only [D0]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.add_re,
              Complex.re_ofReal_mul]
          rw [hDoo, hRoo]; nlinarith only [hQoo, ha_pos]
        -- Deduce `d ≤ 2 t vk - t^2 w` and `w ≤ 2 vk / t`!
        have hd_le_2tv : d ≤ 2 * t * vk - t ^ 2 * w := by
          have hrow_W_nn : 0 ≤ ∑ j : Fin (m + 1), (W0 (ik, j) (ik, j)).re :=
            Finset.sum_nonneg fun j _ => bp_diag_nonneg hW0_bp ik j
          have hcol_W_nn : 0 ≤ ∑ i : Fin (n + 1), (W0 (i, jk) (i, jk)).re :=
            Finset.sum_nonneg fun i _ => bp_diag_nonneg hW0_bp i jk
          have h1 : n_neg * d_row ≤ n_neg * (2 * t * vk - t ^ 2 * w) := by
            dsimp only [C] at hD0_row_eq; nlinarith only [hD0_row_eq, hD0_oo_lb, hrow_W_nn, hF_gt]
          have h2 : n_neg * d_col ≤ n_neg * (2 * t * vk - t ^ 2 * w) := by
            dsimp only [C] at hD0_col_eq; nlinarith only [hD0_col_eq, hD0_oo_lb, hcol_W_nn, hF_gt]
          exact max_le (le_of_mul_le_mul_left h1 hn) (le_of_mul_le_mul_left h2 hn)
        have hw_le : w ≤ 2 * vk / t := by
          rw [le_div_iff₀ ht_pos]; nlinarith only [hd0, hd_le_2tv, ht_pos]
        -- Deduce `Tr DL + n_neg * d ≤ C * n_neg * (1 - vk)`!
        have hDL_tr_ub : DL.trace.re + n_neg * d ≤ C * n_neg * (1 - vk) := by
          have hsplit_D : D0.trace.re = (D0 (ik, jk) (ik, jk)).re + n_neg * d_row + n_neg * d_col + DL.trace.re := by
            have h1 := sum_split_succAbove ik jk (fun p => (D0 p p).re)
            have htr0 : D0.trace.re = ∑ p : Fin (n + 1) × Fin (m + 1), (D0 p p).re := by
              simp [Matrix.trace, Matrix.diag, Complex.re_sum]
            have htrL : DL.trace.re = ∑ p : Fin n × Fin m, (D0 (emb p) (emb p)).re := by
              simp [DL, Matrix.trace, Matrix.diag, Complex.re_sum]
            have hr : ∑ b_idx : Fin m, (D0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re = n_neg * d_row := by
              dsimp only [d_row]; field_simp [hn.ne']
            have hc : ∑ a_idx : Fin n, (D0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re = n_neg * d_col := by
              dsimp only [d_col]; field_simp [hn.ne']
            rw [htr0, h1, hr, hc, htrL]
          have hrow_W_le1 : ∑ j : Fin (m + 1), (W0 (ik, j) (ik, j)).re ≤ 1 := by
            have h1 : ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), (W0 (i, j) (i, j)).re = 1 := by
              simpa [Matrix.trace, Matrix.diag, Complex.re_sum, Fintype.sum_prod_type] using hW0_tr
            rw [← h1]
            exact Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => bp_diag_nonneg hW0_bp i j) (mem_univ ik)
          have hcol_W_le1 : ∑ i : Fin (n + 1), (W0 (i, jk) (i, jk)).re ≤ 1 := by
            have h1 : ∑ j : Fin (m + 1), ∑ i : Fin (n + 1), (W0 (i, j) (i, j)).re = 1 := by
              rw [Finset.sum_comm]
              simpa [Matrix.trace, Matrix.diag, Complex.re_sum, Fintype.sum_prod_type] using hW0_tr
            rw [← h1]
            exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun i _ => bp_diag_nonneg hW0_bp i j) (mem_univ jk)
          have h1 : DL.trace.re + n_neg * d_col ≤ C * n_neg * (1 - vk) := by
            nlinarith only [hsplit_D, hD0_tr, hD0_row_eq, hrow_W_le1, hF_gt]
          have h2 : DL.trace.re + n_neg * d_row ≤ C * n_neg * (1 - vk) := by
            nlinarith only [hsplit_D, hD0_tr, hD0_col_eq, hcol_W_le1, hF_gt]
          dsimp only [d]
          rcases le_total d_row d_col with hle | hle
          · rwa [max_eq_right hle]
          · rwa [max_eq_left hle]
        -- Deduce `hJ_tr` and `hK_tr` (`D0 ≥ t² W0` on non-corner deleted row/col)!
        have hJ_tr : (∑ a_idx : Fin n, (W0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re) ≤ n_neg * d / t ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos ht_pos), mul_comm]
          have hle : t ^ 2 * (∑ a_idx : Fin n, (W0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re) ≤ n_neg * d_col := by
            rw [Finset.mul_sum]
            have hc : n_neg * d_col = ∑ a_idx : Fin n, (D0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re := by
              dsimp only [d_col]; field_simp [hn.ne']
            rw [hc]; refine Finset.sum_le_sum fun a_idx _ => ?_
            have hQnn : 0 ≤ (Q0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re :=
              (Complex.nonneg_iff.mp (hQ0_psd.diag_nonneg (i := (ik.succAbove a_idx, jk)))).1
            have hR_eq : (R0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re =
                (W0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re := by
              dsimp only [R0]; simp [vecMulVec_apply, hZ0_col a_idx]
            have hD_eq : (D0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re =
                t ^ 2 * (R0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re +
                  a * (Q0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re := by
              dsimp only [D0]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
                Complex.add_re, Complex.re_ofReal_mul]
            rw [hD_eq, hR_eq]; nlinarith only [hQnn, ha_pos]
          nlinarith only [hle, mul_le_mul_of_nonneg_left (le_max_right d_row d_col) hn.le]
        have hK_tr : (∑ b_idx : Fin m, (W0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re) ≤ n_neg * d / t ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos ht_pos), mul_comm]
          have hle : t ^ 2 * (∑ b_idx : Fin m, (W0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re) ≤ n_neg * d_row := by
            rw [Finset.mul_sum]
            have hr : n_neg * d_row = ∑ b_idx : Fin m, (D0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re := by
              dsimp only [d_row]; field_simp [hn.ne']
            rw [hr]; refine Finset.sum_le_sum fun b_idx _ => ?_
            have hQnn : 0 ≤ (Q0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re :=
              (Complex.nonneg_iff.mp (hQ0_psd.diag_nonneg (i := (ik, jk.succAbove b_idx)))).1
            have hR_eq : (R0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re =
                (W0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re := by
              dsimp only [R0]; simp [vecMulVec_apply, hZ0_row b_idx]
            have hD_eq : (D0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re =
                t ^ 2 * (R0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re +
                  a * (Q0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re := by
              dsimp only [D0]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
                Complex.add_re, Complex.re_ofReal_mul]
            rw [hD_eq, hR_eq]; nlinarith only [hQnn, ha_pos]
          nlinarith only [hle, mul_le_mul_of_nonneg_left (le_max_left d_row d_col) hn.le]
        -- Compute `star Z' ⬝ᵥ f` and `Re ⟨Z', WL Z'⟩` from `W0 *ᵥ Z0 = (-n_neg) • Z0`!
        have hZ'f_eq : star Z' ⬝ᵥ f = (((-(n_neg * Real.sqrt (vk / (1 - vk)) * (1 + w))) : ℝ) : ℂ) := by
          have ho := congrFun hW0Z0 (ik, jk)
          rw [mulVec, dotProduct, sum_split_succAbove ik jk] at ho
          have hr0 : ∑ b_idx : Fin m, W0 (ik, jk) (ik, jk.succAbove b_idx) * Z0 (ik, jk.succAbove b_idx) = 0 :=
            Finset.sum_eq_zero fun b_idx _ => by rw [hZ0_row b_idx, mul_zero]
          have hc0 : ∑ a_idx : Fin n, W0 (ik, jk) (ik.succAbove a_idx, jk) * Z0 (ik.succAbove a_idx, jk) = 0 :=
            Finset.sum_eq_zero fun a_idx _ => by rw [hZ0_col a_idx, mul_zero]
          have hWo_c : W0 (ik, jk) (ik, jk) = ((n_neg * w : ℝ) : ℂ) := by
            have him : (W0 (ik, jk) (ik, jk)).im = 0 := by
              have h := congrArg Complex.im (congrFun (congrFun hW0_bp.1.eq (ik, jk)) (ik, jk))
              simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith only [h]
            exact Complex.ext (by simp [hWo]) (by simp [him])
          have hLsum : ∑ p : Fin n × Fin m, W0 (ik, jk) (emb p) * Z0 (emb p) =
              (Real.sqrt (1 - vk) : ℂ) * (star f ⬝ᵥ Z') := by
            rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
            have hsym : W0 (ik, jk) (emb p) = star (f p) := by
              have := congrFun (congrFun hW0_bp.1.eq (ik, jk)) (emb p); simpa [f, conjTranspose_apply] using this.symm
            rw [hsym, hZ_L p]; simp only [Pi.star_apply]; ring
          rw [hr0, hc0, add_zero, add_zero, hWo_c, hZ0_o, hLsum, Pi.smul_apply, smul_eq_mul, hZ0_o] at ho
          have hfZ' : star f ⬝ᵥ Z' = (((-(n_neg * Real.sqrt (vk / (1 - vk)) * (1 + w))) : ℝ) : ℂ) := by
            have hsr_ne : (Real.sqrt (1 - vk) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr h1mv_pos).ne'
            have hdiv : Real.sqrt (vk / (1 - vk)) = Real.sqrt vk / Real.sqrt (1 - vk) := Real.sqrt_div hvk_pos.le _
            apply mul_left_cancel₀ hsr_ne
            rw [hdiv]; push_cast at ho ⊢
            have hcancel : (Real.sqrt (1 - vk) : ℂ) * ((n_neg : ℂ) * ((Real.sqrt vk : ℂ) / (Real.sqrt (1 - vk) : ℂ)) * (1 + (w : ℂ))) =
                (n_neg : ℂ) * (Real.sqrt vk : ℂ) * (1 + (w : ℂ)) := by field_simp [hsr_ne]
            linear_combination ho + hcancel
          rw [dot_conj_symm_any f Z', hfZ', Complex.star_def, Complex.conj_ofReal]
        have hf_dot : ‖star Z' ⬝ᵥ f‖ = n_neg * Real.sqrt (vk / (1 - vk)) * (1 + w) := by
          rw [hZ'f_eq, Complex.norm_real, Real.norm_of_nonpos (by
            have : 0 ≤ n_neg * Real.sqrt (vk / (1 - vk)) * (1 + w) := by positivity
            linarith only [this]), neg_neg]
        have hWL_Z' : (star Z' ⬝ᵥ WL *ᵥ Z').re = -n_neg * (1 - vk) + n_neg * vk * (w + vk) / (1 - vk) := by
          have hdot_p (p : Fin n × Fin m) : (WL *ᵥ Z') p =
              (-(n_neg : ℂ)) * Z' p - (((Real.sqrt (vk / (1 - vk)) : ℝ)) : ℂ) * f p := by
            have hp := congrFun hW0Z0 (emb p)
            rw [mulVec, dotProduct, sum_split_succAbove ik jk] at hp
            have hr0 : ∑ b_idx : Fin m, W0 (emb p) (ik, jk.succAbove b_idx) * Z0 (ik, jk.succAbove b_idx) = 0 :=
              Finset.sum_eq_zero fun b_idx _ => by rw [hZ0_row b_idx, mul_zero]
            have hc0 : ∑ a_idx : Fin n, W0 (emb p) (ik.succAbove a_idx, jk) * Z0 (ik.succAbove a_idx, jk) = 0 :=
              Finset.sum_eq_zero fun a_idx _ => by rw [hZ0_col a_idx, mul_zero]
            have hLs : ∑ q : Fin n × Fin m, W0 (emb p) (emb q) * Z0 (emb q) =
                (Real.sqrt (1 - vk) : ℂ) * (WL *ᵥ Z') p := by
              rw [mulVec, dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun q _ => by rw [hZ_L q]; dsimp only [WL]; ring
            rw [hr0, hc0, add_zero, add_zero, hZ0_o, hLs, Pi.smul_apply, smul_eq_mul, hZ_L p] at hp
            have hsr_ne : (Real.sqrt (1 - vk) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr h1mv_pos).ne'
            have hdiv : Real.sqrt (vk / (1 - vk)) = Real.sqrt vk / Real.sqrt (1 - vk) := Real.sqrt_div hvk_pos.le _
            apply mul_left_cancel₀ hsr_ne
            rw [hdiv]; push_cast
            have hc2 : (Real.sqrt (1 - vk) : ℂ) * (((Real.sqrt vk : ℂ) / (Real.sqrt (1 - vk) : ℂ)) * f p) =
                f p * (Real.sqrt vk : ℂ) := by field_simp [hsr_ne]
            linear_combination hp + hc2
          have hvec : WL *ᵥ Z' = (-(n_neg : ℂ)) • Z' - (((Real.sqrt (vk / (1 - vk)) : ℝ)) : ℂ) • f :=
            funext hdot_p
          rw [hvec, dotProduct_sub,
            dotProduct_smul (-(n_neg : ℂ)) (star Z') Z',
            dotProduct_smul (((Real.sqrt (vk / (1 - vk)) : ℝ)) : ℂ) (star Z') f,
            smul_eq_mul, smul_eq_mul, hZ'Z', mul_one, hZ'f_eq, Complex.sub_re, Complex.neg_re,
            Complex.ofReal_re, ← Complex.ofReal_mul, Complex.ofReal_re]
          have hsq : Real.sqrt (vk / (1 - vk)) * (-(n_neg * Real.sqrt (vk / (1 - vk)) * (1 + w))) =
              -(n_neg * (vk / (1 - vk)) * (1 + w)) := by
            have : Real.sqrt (vk / (1 - vk)) * Real.sqrt (vk / (1 - vk)) = vk / (1 - vk) :=
              Real.mul_self_sqrt (div_nonneg hvk_pos.le h1mv_pos.le)
            linear_combination -(n_neg * (1 + w)) * this
          rw [hsq]; field_simp [h1mv_pos.ne']; ring
        -- Compute `c0 = Re Tr(WL * X)` and prove `0 ≤ c0` and `c0 / n_neg + d ≤ 2 t vk (w + vk) / (1 - vk)`!
        let c0 : ℝ := (WL * X).trace.re
        have hc0_nn : 0 ≤ c0 := by
          refine hIH_X WL ?_ ?_
          · refine ⟨?_, fun u z => ?_⟩
            · ext p q; rw [conjTranspose_apply]; exact congrFun (congrFun hW0_bp.1.eq (emb p)) (emb q)
            · let uE : Fin (n + 1) → ℂ := ik.insertNth (0 : ℂ) u
              let zE : Fin (m + 1) → ℂ := jk.insertNth (0 : ℂ) z
              have heq : star (fun p : Fin n × Fin m => u p.1 * z p.2) ⬝ᵥ WL *ᵥ (fun p => u p.1 * z p.2) =
                  star (fun p => uE p.1 * zE p.2) ⬝ᵥ W0 *ᵥ (fun p => uE p.1 * zE p.2) := by
                simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, WL, emb]
                symm; rw [Fin.sum_univ_succAbove _ ik]
                simp only [uE, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_mul,
                  star_zero, Finset.sum_const_zero, zero_add]
                refine Finset.sum_congr rfl fun a_i _ => ?_
                rw [Fin.sum_univ_succAbove _ jk]
                simp only [zE, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zero,
                  star_zero, zero_mul, zero_add]
                refine Finset.sum_congr rfl fun b_i _ => ?_
                congr 1; rw [Fin.sum_univ_succAbove _ ik]
                simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_mul, mul_zero,
                  Finset.sum_const_zero, zero_add]
                refine Finset.sum_congr rfl fun c_i _ => ?_
                rw [Fin.sum_univ_succAbove _ jk]
                simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zero, zero_add]
              rw [heq]; exact hW0_bp.2 uE zE
          · refine ⟨n_neg * (1 - vk), Z', mul_nonneg hn.le h1mv_pos.le, ?_⟩
            have heq : WL + ((n_neg * (1 - vk) : ℝ) : ℂ) • vecMulVec Z' (star Z') = RL := by
              ext p q
              simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
              dsimp only [WL, RL, R0]
              simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
                hZ_L p, hZ_L q, star_mul, Complex.star_def, Complex.conj_ofReal]
              have hsq : (Real.sqrt (1 - vk) : ℂ) * (Real.sqrt (1 - vk) : ℂ) = ((1 - vk : ℝ) : ℂ) := by
                rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1mv_pos.le]
              push_cast at hsq ⊢; linear_combination -((n_neg : ℂ) * Z' p * (starRingEnd ℂ) (Z' q)) * hsq
            rw [heq]; exact hRL_psd
        have hc0_ub : c0 / n_neg + d ≤ 2 * t * vk * (w + vk) / (1 - vk) := by
          have hWL_RL : WL = RL - ((n_neg * (1 - vk) : ℝ) : ℂ) • vecMulVec Z' (star Z') := by
            ext p q
            simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
            dsimp only [WL, RL, R0]
            simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
              hZ_L p, hZ_L q, star_mul, Complex.star_def, Complex.conj_ofReal]
            have hsq : (Real.sqrt (1 - vk) : ℂ) * (Real.sqrt (1 - vk) : ℂ) = ((1 - vk : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1mv_pos.le]
            push_cast at hsq ⊢; linear_combination -((n_neg : ℂ) * Z' p * (starRingEnd ℂ) (Z' q)) * hsq
          have hX_sp : X = ((t ^ 2 : ℝ) : ℂ) • (1 : State n m) + (a : ℂ) • (PiL - PL) +
              ((a + b : ℝ) : ℂ) • vecMulVec Z' (star Z') := by
            dsimp only [X, PiL, a, b]; ext p q
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
          have hPiL_Z' : PiL *ᵥ Z' = 0 := by
            funext p; dsimp only [PiL]; rw [Matrix.sub_mulVec, one_mulVec, Pi.sub_apply]
            simp only [mulVec, dotProduct, Pi.zero_apply, vecMulVec_apply, Pi.star_apply]
            have h1 : ∑ q, Z' p * star (Z' q) * Z' q = Z' p * (star Z' ⬝ᵥ Z') := by
              rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by simp only [Pi.star_apply]; ring
            rw [h1, hZ'Z', mul_one, sub_self]
          have hc0_le : c0 ≤ DL.trace.re - t ^ 2 * n_neg * (1 - vk) + (a + b) * (star Z' ⬝ᵥ WL *ᵥ Z').re := by
            dsimp only [c0]
            rw [hX_sp, mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
              trace_add, trace_add, trace_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
              Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
            have h1 : WL.trace.re = RL.trace.re - n_neg * (1 - vk) := by
              rw [hWL_RL, trace_sub, trace_smul, smul_eq_mul, trace_vecMulVec, dotProduct_comm, hZ'Z',
                mul_one, Complex.sub_re, Complex.ofReal_re]
            have h2 : (WL * (PiL - PL)).trace.re = ((PiL * RL * PiL) * (PiL - PL)).trace.re := by
              rw [hWL_RL, sub_mul, Matrix.smul_mul, trace_sub, trace_smul, smul_eq_mul]
              have hkill : (vecMulVec Z' (star Z') * (PiL - PL)).trace = 0 := by
                rw [Matrix.trace_mul_comm, mul_vecMulVec, Matrix.sub_mulVec, hPiL_Z', hPLZ, sub_self,
                  trace_vecMulVec, zero_dotProduct]
              rw [hkill, mul_zero, sub_zero]
              congr 1
              calc (RL * (PiL - PL)).trace = (RL * ((PiL - PL) * PiL)).trace := by rw [Matrix.sub_mul, hPiLid, hPL_PiL]
                _ = (PiL * RL * (PiL - PL)).trace := by rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
                _ = (PiL * RL * (PiL * (PiL - PL))).trace := by rw [Matrix.mul_sub PiL PiL PL, hPiLid, hPiL_PL]
                _ = ((PiL * RL * PiL) * (PiL - PL)).trace := by simp only [Matrix.mul_assoc]
            have h3 : (WL * vecMulVec Z' (star Z')).trace.re = (star Z' ⬝ᵥ WL *ᵥ Z').re := by
              rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
            have hDL_tr : DL.trace.re = t ^ 2 * RL.trace.re + a * QL.trace.re := by
              have hDL_eq : DL = ((t ^ 2 : ℝ) : ℂ) • RL + (a : ℂ) • QL := by ext p q; rfl
              rw [hDL_eq, trace_add, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, Complex.add_re,
                Complex.re_ofReal_mul, Complex.re_ofReal_mul]
            rw [h1, h2, h3, hDL_tr]; nlinarith only [mul_le_mul_of_nonneg_left hkyL ha_pos.le]
          rw [hWL_Z'] at hc0_le
          have htot : c0 + n_neg * d ≤ n_neg * (2 * t * vk * (w + vk) / (1 - vk)) := by
            have hab : a + b = 2 * t := by dsimp only [a, b]; ring
            have hC_eq : C = t ^ 2 + 2 * t := rfl
            rw [hab] at hc0_le
            have hstep : DL.trace.re + n_neg * d - (t ^ 2 + 2 * t) * n_neg * (1 - vk) ≤ 0 := by
              linarith only [hDL_tr_ub, hC_eq]
            linarith only [hc0_le, hstep, show 2 * t * (-n_neg * (1 - vk) + n_neg * vk * (w + vk) / (1 - vk)) -
              t ^ 2 * n_neg * (1 - vk) = -(t ^ 2 + 2 * t) * n_neg * (1 - vk) +
              n_neg * (2 * t * vk * (w + vk) / (1 - vk)) by ring]
          have hdiv := div_le_div_of_nonneg_right htot hn.le
          have hL : (c0 + n_neg * d) / n_neg = c0 / n_neg + d := by field_simp [hn.ne']
          have hR : n_neg * (2 * t * vk * (w + vk) / (1 - vk)) / n_neg = 2 * t * vk * (w + vk) / (1 - vk) := by
            field_simp [hn.ne']
          rwa [hL, hR] at hdiv
        have hdB : d ≤ 2 * t * vk * (w + vk) / (1 - vk) := by
          have : 0 ≤ c0 / n_neg := div_nonneg hc0_nn hn.le; linarith only [hc0_ub, this]
        -- Derive `(1)` via `SingleNegHelpers.schur_ineq_149`!
        have h1_ineq := schur_ineq_149 hW0_bp hn ht_pos hvk_pos hvk_lt1 hw0 hd0 hc0_nn hC_pos ik jk
          hR0_psd hZ_L hZ0_o hWo hX_ge hX_le hJ_tr hK_tr rfl hf_dot hc0_ub hIH_X
        let M_edge : ℝ := (∑ b_idx : Fin m, (W0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re) +
          (∑ a_idx : Fin n, (W0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re)
        let M_L : ℝ := ∑ p : Fin n × Fin m, (W0 (emb p) (emb p)).re
        have hM_tot : n_neg * w + M_edge + M_L = 1 := by
          have h1 := sum_split_succAbove ik jk (fun p => (W0 p p).re)
          have htr : ∑ p : Fin (n + 1) × Fin (m + 1), (W0 p p).re = 1 := by
            simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using hW0_tr
          rw [htr, hWo] at h1; dsimp only [M_edge, M_L]; linarith only [h1]
        have hD_le_R (p : Fin (n + 1) × Fin (m + 1)) : (D0 p p).re ≤ (R0 p p).re := by
          have hdiff : R0 - D0 = ((a * r : ℝ) : ℂ) • vecMulVec U0 (star U0) +
              ((a * s : ℝ) : ℂ) • vecMulVec V0 (star V0) := by
            dsimp only [D0, Q0, a]; ext x y
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
          have hpsd : (R0 - D0).PosSemidef := by
            rw [hdiff]
            exact ((posSemidef_vecMulVec_self_star U0).smul (by exact_mod_cast mul_nonneg ha_pos.le (le_trans hs0 hsr))).add
              ((posSemidef_vecMulVec_self_star V0).smul (by exact_mod_cast mul_nonneg ha_pos.le hs0))
          have hnn := (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := p))).1
          simp only [Matrix.sub_apply, Complex.sub_re] at hnn; linarith only [hnn]
        have hM_edge : n_neg * d ≤ M_edge := by
          have hr_le : n_neg * d_row ≤ ∑ b_idx : Fin m, (W0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re := by
            have heq : n_neg * d_row = ∑ b_idx : Fin m, (D0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re := by
              dsimp only [d_row]; field_simp [hn.ne']
            rw [heq]; refine Finset.sum_le_sum fun b_idx _ => ?_
            have hR : (R0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re =
                (W0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re := by
              dsimp only [R0]; simp [vecMulVec_apply, hZ0_row b_idx]
            linarith only [hD_le_R (ik, jk.succAbove b_idx), hR]
          have hc_le : n_neg * d_col ≤ ∑ a_idx : Fin n, (W0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re := by
            have heq : n_neg * d_col = ∑ a_idx : Fin n, (D0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re := by
              dsimp only [d_col]; field_simp [hn.ne']
            rw [heq]; refine Finset.sum_le_sum fun a_idx _ => ?_
            have hR : (R0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re =
                (W0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re := by
              dsimp only [R0]; simp [vecMulVec_apply, hZ0_col a_idx]
            linarith only [hD_le_R (ik.succAbove a_idx, jk), hR]
          have h1 : 0 ≤ ∑ b_idx : Fin m, (W0 (ik, jk.succAbove b_idx) (ik, jk.succAbove b_idx)).re :=
            Finset.sum_nonneg fun b_idx _ => bp_diag_nonneg hW0_bp ik _
          have h2 : 0 ≤ ∑ a_idx : Fin n, (W0 (ik.succAbove a_idx, jk) (ik.succAbove a_idx, jk)).re :=
            Finset.sum_nonneg fun a_idx _ => bp_diag_nonneg hW0_bp _ jk
          dsimp only [d, M_edge]
          rcases le_total d_row d_col with hle | hle
          · rw [max_eq_right hle]; linarith only [hc_le, h1]
          · rw [max_eq_left hle]; linarith only [hr_le, h2]
        have havg_bound : n_neg ≤ Real.sqrt (v ⟨0, by omega⟩ * vk) * M_edge +
            Real.sqrt (v ⟨0, by omega⟩ * v ⟨1, by omega⟩) * M_L :=
          single_neg_fourth_root_bound hn2 (by omega) hk_ge3 hk_le hW0_bp hZ0_n hW0Z0
            hv_anti hv_nn hk_iff (fun i j => hZ_sch i j)
        obtain ⟨hA_pos, h2_ineq⟩ := fourth_root_scalar_149 ht_pos hn hvk_pos hv1_ge_vk hv0_ge_v1
          hv_sum3 hw0 hd0 hc0_nn (by linarith only [hF_gt]) hc0_ub hM_edge hM_tot havg_bound
        exact Single149Cert.single149_contradiction hvk_pos hvk_lt1 htlo.le hthi.le hw0 hd0 hw_le
          hdB h1_ineq h2_ineq hA_pos

/-! ## Section 4: Theorem 4 (`single_neg_bp_spectral_bound_all_dims_proof`) -/

/-- Universal spectral coupling bound for every unit-trace BP witness with at most one negative
eigenvalue across all rectangular dimensions `2 ≤ N, 2 ≤ M` (`PROOF_v149 §1–4`, T4). -/
theorem single_neg_bp_spectral_bound_all_dims_proof
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (W : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hW : IsProductPositive W) (hWtr : W.trace.re = 1)
    (n_neg : ℝ) (hn0 : 0 ≤ n_neg)
    (z : Fin N × Fin M → ℂ) (hz : (star z ⬝ᵥ z).re = 1)
    (hWshift : (W + (n_neg : ℂ) • Matrix.vecMulVec z (star z)).PosSemidef)
    (hWeig : n_neg = 0 ∨ W.mulVec z = (-(n_neg : ℂ)) • z)
    (P : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hPherm : P.IsHermitian) (hPidem : P * P = P) (hPtr : P.trace = 2)
    (t : ℝ) (htlo : Real.sqrt 2 - 1 ≤ t) (hthi : t ≤ 1) :
    (1 - t ^ 2) * (W * P).trace.re + (2 * t + t ^ 2 - 1) * n_neg ≤ 1 := by
  -- Strong induction on `k_min = min N M`!
  suffices hmain : ∀ k_min : ℕ, ∀ N M : ℕ, min N M = k_min → 2 ≤ N → 2 ≤ M →
      ∀ (W : State N M), IsProductPositive W → W.trace.re = 1 →
      ∀ (n_neg : ℝ), 0 ≤ n_neg →
      ∀ (z : Fin N × Fin M → ℂ), (star z ⬝ᵥ z).re = 1 →
      (W + (n_neg : ℂ) • vecMulVec z (star z)).PosSemidef →
      (n_neg = 0 ∨ W *ᵥ z = (-(n_neg : ℂ)) • z) →
      ∀ (P : State N M), P.IsHermitian → P * P = P → P.trace = 2 →
      ∀ (t : ℝ), Real.sqrt 2 - 1 ≤ t → t ≤ 1 →
      (1 - t ^ 2) * (W * P).trace.re + (2 * t + t ^ 2 - 1) * n_neg ≤ 1 by
    exact hmain (min N M) N M rfl hN hM W hW hWtr n_neg hn0 z hz hWshift hWeig P hPherm hPidem hPtr t htlo hthi
  intro k_min
  induction k_min using Nat.strong_induction_on with
  | ind k_min ih =>
    intro N M hmin hN hM W hW hWtr n_neg hn0 z hz hWshift hWeig P hPherm hPidem hPtr t htlo hthi
    by_contra! hgt
    obtain ⟨u0, v0, hu0, hv0, huv0, hP_eq⟩ := rank2_proj_decomp hPherm hPidem hPtr
    have hWP : (W * P).trace.re = (star u0 ⬝ᵥ W *ᵥ u0).re + (star v0 ⬝ᵥ W *ᵥ v0).re := by
      rw [hP_eq, mul_add, trace_add, mul_vecMulVec, mul_vecMulVec, trace_vecMulVec, trace_vecMulVec,
        dotProduct_comm (W *ᵥ u0), dotProduct_comm (W *ᵥ v0), Complex.add_re]
    rw [hWP] at hgt
    obtain ⟨t', n', r', s', W', Z', U', V', ht'lo, ht'hi, hn'pos, _, hW', hW'tr, hZ', _, _, _, _, _,
      hs'0, hs'r, hW'Z', _, _, hR'psd, hQ'psd, _, hF'gt, hDA', hDB'⟩ :=
      exists_max_single_neg hN hM hW hWtr hn0 hz hWshift hWeig hu0 hv0 huv0 htlo hthi hgt
    by_cases hNM : N ≤ M
    · have hkN : min N M = N := min_eq_left hNM
      exact single_neg_ind_step_le hN hNM
        (fun N' M' hN' hM' hlt => ih (min N' M') (by omega) N' M' rfl hN' hM')
        ht'lo ht'hi hn'pos hW' hW'tr hZ' hs'0 hs'r hW'Z' hR'psd hQ'psd hF'gt hDA' hDB'
    · have hMN : M ≤ N := by omega
      have hkM : min N M = M := min_eq_right hMN
      -- Swap factors via `Blocks.rev`!
      let Zr : Fin M × Fin N → ℂ := fun p => Z' p.swap
      let Ur : Fin M × Fin N → ℂ := fun p => U' p.swap
      let Vr : Fin M × Fin N → ℂ := fun p => V' p.swap
      have hW'r_tr : (rev W').trace.re = 1 := by
        have : (rev W').trace = W'.trace := by
          simp only [rev, Matrix.trace, Matrix.diag]
          exact (Equiv.prodComm (Fin M) (Fin N)).sum_comp fun p => W' p p
        rw [this, hW'tr]
      have hZr_n : (star Zr ⬝ᵥ Zr).re = 1 := by
        have : star Zr ⬝ᵥ Zr = star Z' ⬝ᵥ Z' :=
          (Equiv.prodComm (Fin M) (Fin N)).sum_comp fun p => star (Z' p) * Z' p
        rw [this, hZ']
      have hWr_Zr : rev W' *ᵥ Zr = (-(n' : ℂ)) • Zr := by
        funext p
        have h1 : (rev W' *ᵥ Zr) p = (W' *ᵥ Z') p.swap :=
          (Equiv.prodComm (Fin M) (Fin N)).sum_comp fun q => W' p.swap q * Z' q
        rw [h1, hW'Z']; rfl
      have hrev_vv (x : Fin N × Fin M → ℂ) : rev (vecMulVec x (star x)) =
          vecMulVec (fun p : Fin M × Fin N => x p.swap) (star fun p : Fin M × Fin N => x p.swap) := by
        ext p q; rfl
      have hRr_eq : rev W' + (n' : ℂ) • vecMulVec Zr (star Zr) =
          rev (W' + (n' : ℂ) • vecMulVec Z' (star Z')) := by ext p q; rfl
      have hQr_eq : rev W' + (n' : ℂ) • vecMulVec Zr (star Zr) - (r' : ℂ) • vecMulVec Ur (star Ur) -
          (s' : ℂ) • vecMulVec Vr (star Vr) =
          rev (W' + (n' : ℂ) • vecMulVec Z' (star Z') - (r' : ℂ) • vecMulVec U' (star U') -
            (s' : ℂ) • vecMulVec V' (star V')) := by ext p q; rfl
      have hDr_eq : ((t' ^ 2 : ℝ) : ℂ) • (rev W' + (n' : ℂ) • vecMulVec Zr (star Zr)) +
          ((1 - t' ^ 2 : ℝ) : ℂ) • (rev W' + (n' : ℂ) • vecMulVec Zr (star Zr) -
            (r' : ℂ) • vecMulVec Ur (star Ur) - (s' : ℂ) • vecMulVec Vr (star Vr)) =
          rev (((t' ^ 2 : ℝ) : ℂ) • (W' + (n' : ℂ) • vecMulVec Z' (star Z')) +
            ((1 - t' ^ 2 : ℝ) : ℂ) • (W' + (n' : ℂ) • vecMulVec Z' (star Z') -
              (r' : ℂ) • vecMulVec U' (star U') - (s' : ℂ) • vecMulVec V' (star V'))) := by ext p q; rfl
      have hrev_rev (X : State N M) : rev (rev X) = X := by ext ⟨a, c⟩ ⟨b, d⟩; rfl
      exact single_neg_ind_step_le hM hMN
        (fun N' M' hN' hM' hlt => ih (min N' M') (by omega) N' M' rfl hN' hM')
        ht'lo ht'hi hn'pos (rev_bp hW') hW'r_tr hZr_n hs'0 hs'r hWr_Zr
        (by rw [hRr_eq]; exact hR'psd.submatrix Prod.swap)
        (by rw [hQr_eq]; exact hQ'psd.submatrix Prod.swap) hF'gt
        (by rw [hDr_eq, ← hrev_vv Z']; exact hDB')
        (by rw [hDr_eq, hrev_rev, ← hrev_vv Z', hrev_rev, hrev_rev]; exact hDA')

/-! ## Section 5: APPT Four-Eigenvalue Inequality & Theorem 5 (`single_neg_bp_nonneg_on_appt_all_dims_proof`) -/

/-- Build a permutation of `α` sending 4 pairwise distinct elements `(a0, a1, a2, a3)` to
4 pairwise distinct elements `(b0, b1, b2, b3)`. -/
private lemma exists_perm_four {α : Type*} [DecidableEq α]
    (a0 a1 a2 a3 b0 b1 b2 b3 : α)
    (ha01 : a0 ≠ a1) (ha02 : a0 ≠ a2) (ha03 : a0 ≠ a3)
    (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha23 : a2 ≠ a3)
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2) (hb03 : b0 ≠ b3)
    (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) (hb23 : b2 ≠ b3) :
    ∃ π : Equiv.Perm α, π a0 = b0 ∧ π a1 = b1 ∧ π a2 = b2 ∧ π a3 = b3 := by
  let π0 := Equiv.swap a0 b0
  have hπ0_0 : π0 a0 = b0 := Equiv.swap_apply_left a0 b0
  let π1 := Equiv.swap (π0 a1) b1 * π0
  have hπ1_0 : π1 a0 = b0 := by
    dsimp only [π1]; rw [Equiv.Perm.mul_apply, hπ0_0]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => ha01 (π0.injective (hπ0_0.trans h))) hb01
  have hπ1_1 : π1 a1 = b1 := by dsimp only [π1]; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  let π2 := Equiv.swap (π1 a2) b2 * π1
  have hπ2_0 : π2 a0 = b0 := by
    dsimp only [π2]; rw [Equiv.Perm.mul_apply, hπ1_0]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => ha02 (π1.injective (hπ1_0.trans h))) hb02
  have hπ2_1 : π2 a1 = b1 := by
    dsimp only [π2]; rw [Equiv.Perm.mul_apply, hπ1_1]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => ha12 (π1.injective (hπ1_1.trans h))) hb12
  have hπ2_2 : π2 a2 = b2 := by dsimp only [π2]; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  let π3 := Equiv.swap (π2 a3) b3 * π2
  refine ⟨π3, ?_, ?_, ?_, ?_⟩
  · dsimp only [π3]; rw [Equiv.Perm.mul_apply, hπ2_0]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => ha03 (π2.injective (hπ2_0.trans h))) hb03
  · dsimp only [π3]; rw [Equiv.Perm.mul_apply, hπ2_1]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => ha13 (π2.injective (hπ2_1.trans h))) hb13
  · dsimp only [π3]; rw [Equiv.Perm.mul_apply, hπ2_2]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => ha23 (π2.injective (hπ2_2.trans h))) hb23
  · dsimp only [π3]; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- Single APPT unitary test on a density matrix `ρ` with descending eigenvalues `p`:
establishes `0 < p (D - 3)` AND `p 0 ≤ p (D - 2) + 2 √(p (D - 1) * p (D - 3))`! -/
private lemma appt_four_eig_bound {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    {ρ : State N M} (_hρ : IsDensityMatrix ρ) (hAPPT : IsAbsolutelyPPT ρ)
    {Q : State N M} (hQhQ : Qᴴ * Q = 1)
    {p : Fin (N * M) → ℝ} (hp_anti : Antitone p) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    (hdiag : ρ = Q * diagonal (fun q : Fin N × Fin M => (p (finProdFinEquiv q) : ℂ)) * Qᴴ) :
    let D := N * M
    0 < p ⟨D - 3, by have h4 : 4 ≤ N * M := (by nlinarith only [hN, hM]); omega⟩ ∧
    p ⟨0, by have h4 : 4 ≤ N * M := (by nlinarith only [hN, hM]); omega⟩ ≤
      p ⟨D - 2, by have h4 : 4 ≤ N * M := (by nlinarith only [hN, hM]); omega⟩ +
        2 * Real.sqrt (p ⟨D - 1, by have h4 : 4 ≤ N * M := (by nlinarith only [hN, hM]); omega⟩ *
          p ⟨D - 3, by have h4 : 4 ≤ N * M := (by nlinarith only [hN, hM]); omega⟩) := by
  intro D
  have hD4 : 4 ≤ D := by dsimp only [D]; nlinarith only [hN, hM]
  let i0 : Fin D := ⟨0, by omega⟩
  let i3 : Fin D := ⟨D - 3, by omega⟩
  let i2 : Fin D := ⟨D - 2, by omega⟩
  let i1 : Fin D := ⟨D - 1, by omega⟩
  let a0 := finProdFinEquiv.symm i0; let a1 := finProdFinEquiv.symm i1
  let a2 := finProdFinEquiv.symm i2; let a3 := finProdFinEquiv.symm i3
  let p00 : Fin N × Fin M := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p01 : Fin N × Fin M := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let p10 : Fin N × Fin M := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let p11 : Fin N × Fin M := (⟨1, by omega⟩, ⟨1, by omega⟩)
  have h00_01 : p00 ≠ p01 := by intro h; have := congrArg (fun x => x.2.val) h; dsimp only [p00, p01] at this; omega
  have h00_10 : p00 ≠ p10 := by intro h; have := congrArg (fun x => x.1.val) h; dsimp only [p00, p10] at this; omega
  have h00_11 : p00 ≠ p11 := by intro h; have := congrArg (fun x => x.1.val) h; dsimp only [p00, p11] at this; omega
  have h01_10 : p01 ≠ p10 := by intro h; have := congrArg (fun x => x.1.val) h; dsimp only [p01, p10] at this; omega
  have h01_11 : p01 ≠ p11 := by intro h; have := congrArg (fun x => x.1.val) h; dsimp only [p01, p11] at this; omega
  have h10_11 : p10 ≠ p11 := by intro h; have := congrArg (fun x => x.2.val) h; dsimp only [p10, p11] at this; omega
  have ha_ne (x y : Fin D) (h : x.val ≠ y.val) : finProdFinEquiv.symm x ≠ finProdFinEquiv.symm y :=
    fun e => h (congrArg Fin.val (finProdFinEquiv.symm.injective e))
  -- Map `a1 ↦ p00`, `a2 ↦ p01`, `a0 ↦ p10`, `a3 ↦ p11`!
  obtain ⟨π, hπ1, hπ2, hπ0, hπ3⟩ := exists_perm_four a1 a2 a0 a3 p00 p01 p10 p11
    (ha_ne i1 i2 (by dsimp only [i1, i2]; omega)) (ha_ne i1 i0 (by dsimp only [i1, i0]; omega))
    (ha_ne i1 i3 (by dsimp only [i1, i3]; omega)) (ha_ne i2 i0 (by dsimp only [i2, i0]; omega))
    (ha_ne i2 i3 (by dsimp only [i2, i3]; omega)) (ha_ne i0 i3 (by dsimp only [i0, i3]; omega))
    h00_01 h00_10 h00_11 h01_10 h01_11 h10_11
  let s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  have hs2_sq : s2 * s2 = (1 / 2 : ℂ) := by
    dsimp only [s2]; rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs2_star : star s2 = s2 := by dsimp only [s2]; rw [Complex.star_def, Complex.conj_ofReal]
  let Uhad : State N M := fun a c =>
    if a = p01 ∧ c = p01 then s2
    else if a = p01 ∧ c = p10 then s2
    else if a = p10 ∧ c = p01 then s2
    else if a = p10 ∧ c = p10 then -s2
    else if a = c then 1 else 0
  have hUhad_h : Uhadᴴ = Uhad := by
    ext a c; rw [conjTranspose_apply]
    by_cases ha1 : a = p01 <;> by_cases ha2 : a = p10 <;>
      by_cases hc1 : c = p01 <;> by_cases hc2 : c = p10 <;>
      simp [Uhad, ha1, ha2, hc1, hc2, hs2_star, eq_comm, h01_10]
  have hUhad_sq : Uhad * Uhad = 1 := by
    ext a c; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases ha1 : a = p01
    · subst ha1
      rw [Finset.sum_eq_add p01 p10 h01_10
        (fun k _ ⟨hk1, hk2⟩ => by simp [Uhad, hk1, hk2, h01_10, hk1.symm])
        (fun h => absurd (mem_univ _) h) (fun h => absurd (mem_univ _) h)]
      by_cases hc1 : c = p01
      · subst hc1; simp only [Uhad, ↓reduceIte, h01_10, h01_10.symm, and_self, and_false, false_and]
        linear_combination 2 * hs2_sq
      · by_cases hc2 : c = p10
        · subst hc2; simp only [Uhad, ↓reduceIte, h01_10, h01_10.symm, and_self, and_false, false_and]; ring
        · simp [Uhad, hc1, hc2, Ne.symm hc1, Ne.symm hc2, h01_10, h01_10.symm]
    · by_cases ha2 : a = p10
      · subst ha2
        rw [Finset.sum_eq_add p01 p10 h01_10
          (fun k _ ⟨hk1, hk2⟩ => by simp [Uhad, hk1, hk2, h01_10.symm, hk2.symm])
          (fun h => absurd (mem_univ _) h) (fun h => absurd (mem_univ _) h)]
        by_cases hc1 : c = p01
        · subst hc1; simp only [Uhad, ↓reduceIte, h01_10, h01_10.symm, and_self, and_false, false_and]; ring
        · by_cases hc2 : c = p10
          · subst hc2; simp only [Uhad, ↓reduceIte, h01_10, h01_10.symm, and_self, and_false, false_and]
            linear_combination 2 * hs2_sq
          · simp [Uhad, hc1, hc2, Ne.symm hc1, Ne.symm hc2, h01_10, h01_10.symm]
      · have hrow (k : Fin N × Fin M) : Uhad a k = if a = k then 1 else 0 := by simp [Uhad, ha1, ha2]
        simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  let Pperm : State N M := fun a c => if a = π c then 1 else 0
  have hPperm_u : Pperm ∈ unitaryGroup (Fin N × Fin M) ℂ := by
    rw [mem_unitaryGroup_iff']; change Ppermᴴ * Pperm = 1; ext a c; rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 (k : Fin N × Fin M) : Ppermᴴ a k * Pperm k c = if k = π a ∧ k = π c then 1 else 0 := by
      rw [conjTranspose_apply]; dsimp only [Pperm]
      by_cases h1 : k = π a <;> by_cases h2 : k = π c <;> simp [h1, h2]
    simp_rw [h1]
    by_cases hac : a = c
    · subst hac; simp
    · simp only [hac, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ => by
        have : ¬ (k = π a ∧ k = π c) := fun ⟨h1, h2⟩ => hac (π.injective (h1.symm.trans h2))
        simp [this]
  have hUhad_u : Uhad ∈ unitaryGroup (Fin N × Fin M) ℂ := by
    rw [mem_unitaryGroup_iff']; change Uhadᴴ * Uhad = 1; rw [hUhad_h, hUhad_sq]
  have hQu : Q ∈ unitaryGroup (Fin N × Fin M) ℂ := mem_unitaryGroup_iff'.mpr hQhQ
  have hQhu : Qᴴ ∈ unitaryGroup (Fin N × Fin M) ℂ := by
    rw [mem_unitaryGroup_iff']; change Qᴴᴴ * Qᴴ = 1
    rw [conjTranspose_conjTranspose]; exact mem_unitaryGroup_iff.mp hQu
  let U : State N M := Uhad * Pperm * Qᴴ
  have hUu : U ∈ unitaryGroup (Fin N × Fin M) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hUhad_u hPperm_u) hQhu
  -- Simplify `U * ρ * star U = Uhad * diag(p ∘ finProdFinEquiv ∘ π.symm) * Uhad`!
  let p' (q : Fin N × Fin M) : ℝ := p (finProdFinEquiv (π.symm q))
  have hUρU : U * ρ * star U = Uhad * diagonal (fun q => (p' q : ℂ)) * Uhad := by
    have hPdiag : Pperm * diagonal (fun q => (p (finProdFinEquiv q) : ℂ)) * Ppermᴴ =
        diagonal (fun q => (p' q : ℂ)) := by
      ext a c; rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
      have hterm (k : Fin N × Fin M) :
          Pperm a k * (p (finProdFinEquiv k) : ℂ) * Ppermᴴ k c =
            if k = π.symm a ∧ a = c then (p' a : ℂ) else 0 := by
        rw [conjTranspose_apply]; dsimp only [Pperm, p']
        by_cases hk : k = π.symm a
        · subst hk; rw [π.apply_symm_apply]
          by_cases hac : a = c
          · subst hac; simp
          · simp [hac, Ne.symm hac]
        · have ha : a ≠ π k := fun h => hk (by rw [h, π.symm_apply_apply])
          simp [hk, ha]
      simp_rw [hterm, diagonal_apply]
      by_cases hac : a = c
      · subst hac; simp
      · simp [hac]
    have hstar : star U = Q * Ppermᴴ * Uhad := by
      rw [star_eq_conjTranspose]; dsimp only [U]
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hUhad_h, Matrix.mul_assoc]
    rw [hstar, hdiag]; dsimp only [U]
    calc Uhad * Pperm * Qᴴ * (Q * diagonal (fun q => (p (finProdFinEquiv q) : ℂ)) * Qᴴ) *
            (Q * Ppermᴴ * Uhad)
        = Uhad * (Pperm * ((Qᴴ * Q) * diagonal (fun q => (p (finProdFinEquiv q) : ℂ)) * (Qᴴ * Q)) *
            Ppermᴴ) * Uhad := by simp only [Matrix.mul_assoc]
      _ = Uhad * (Pperm * diagonal (fun q => (p (finProdFinEquiv q) : ℂ)) * Ppermᴴ) * Uhad := by
            rw [hQhQ, Matrix.one_mul, Matrix.mul_one]
      _ = Uhad * diagonal (fun q => (p' q : ℂ)) * Uhad := by rw [hPdiag]
  -- Evaluate the 4 entries of `(U * ρ * star U)^Γ` on `{p00, p11}`!
  have hp'_00 : p' p00 = p i1 := by dsimp only [p']; rw [← hπ1, π.symm_apply_apply, Equiv.apply_symm_apply]
  have hp'_01 : p' p01 = p i2 := by dsimp only [p']; rw [← hπ2, π.symm_apply_apply, Equiv.apply_symm_apply]
  have hp'_10 : p' p10 = p i0 := by dsimp only [p']; rw [← hπ0, π.symm_apply_apply, Equiv.apply_symm_apply]
  have hp'_11 : p' p11 = p i3 := by dsimp only [p']; rw [← hπ3, π.symm_apply_apply, Equiv.apply_symm_apply]
  have hentry (x y : Fin N × Fin M) :
      (Uhad * diagonal (fun q => (p' q : ℂ)) * Uhad) x y =
        ∑ k, Uhad x k * (p' k : ℂ) * Uhad k y := by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal]
  have hM_00 : (U * ρ * star U) p00 p00 = (p i1 : ℂ) := by
    rw [hUρU, hentry, Finset.sum_eq_single p00
      (fun k _ hk => by simp [Uhad, h00_01, h00_10, Ne.symm hk]) (fun h => absurd (mem_univ _) h)]
    simp [Uhad, h00_01, h00_10, hp'_00]
  have hM_11 : (U * ρ * star U) p11 p11 = (p i3 : ℂ) := by
    rw [hUρU, hentry, Finset.sum_eq_single p11
      (fun k _ hk => by simp [Uhad, h01_11.symm, h10_11.symm, Ne.symm hk]) (fun h => absurd (mem_univ _) h)]
    simp [Uhad, h01_11.symm, h10_11.symm, hp'_11]
  have hM_01_10 : (U * ρ * star U) p01 p10 = (((p i2 - p i0) / 2 : ℝ) : ℂ) := by
    rw [hUρU, hentry, Finset.sum_eq_add p01 p10 h01_10
      (fun k _ ⟨hk1, hk2⟩ => by simp [Uhad, hk1, hk2, h01_10, hk1.symm])
      (fun h => absurd (mem_univ _) h) (fun h => absurd (mem_univ _) h)]
    simp only [Uhad, ↓reduceIte, h01_10.symm, and_self, and_false, false_and, hp'_01, hp'_10]
    push_cast; linear_combination ((p i2 : ℂ) - (p i0 : ℂ)) * hs2_sq
  have hM_10_01 : (U * ρ * star U) p10 p01 = (((p i2 - p i0) / 2 : ℝ) : ℂ) := by
    rw [hUρU, hentry, Finset.sum_eq_add p01 p10 h01_10
      (fun k _ ⟨hk1, hk2⟩ => by simp [Uhad, hk1, hk2, h01_10.symm, hk2.symm])
      (fun h => absurd (mem_univ _) h) (fun h => absurd (mem_univ _) h)]
    simp only [Uhad, ↓reduceIte, h01_10, h01_10.symm, and_self, and_false, false_and, hp'_01, hp'_10]
    push_cast; linear_combination ((p i2 : ℂ) - (p i0 : ℂ)) * hs2_sq
  -- Test `hAPPT U hUu` on `ψ = α • e_{p00} + β • e_{p11}` for any `α, β : ℝ`!
  have hquad (α β : ℝ) : 0 ≤ α ^ 2 * p i1 + β ^ 2 * p i3 + α * β * (p i2 - p i0) := by
    let ψ : Fin N × Fin M → ℂ := (α : ℂ) • Pi.single p00 1 + (β : ℂ) • Pi.single p11 1
    have hnn := (Complex.nonneg_iff.mp ((hAPPT U hUu).dotProduct_mulVec_nonneg ψ)).1
    have hψ_val (q : Fin N × Fin M) : ψ q = if q = p00 then (α : ℂ) else if q = p11 then (β : ℂ) else 0 := by
      dsimp only [ψ]; by_cases h1 : q = p00
      · subst h1; simp [h00_11]
      · by_cases h2 : q = p11
        · subst h2; simp [h00_11.symm]
        · simp [h1, h2]
    have hsum_2 (f : Fin N × Fin M → ℂ) (hf : ∀ q, q ≠ p00 → q ≠ p11 → f q = 0) :
        ∑ q, f q = f p00 + f p11 :=
      Finset.sum_eq_add p00 p11 h00_11 (fun q _ ⟨h1, h2⟩ => hf q h1 h2)
        (fun h => absurd (mem_univ _) h) (fun h => absurd (mem_univ _) h)
    have hval : star ψ ⬝ᵥ partialTranspose (U * ρ * star U) *ᵥ ψ =
        (((α ^ 2 * p i1 + β ^ 2 * p i3 + α * β * (p i2 - p i0)) : ℝ) : ℂ) := by
      rw [dotProduct, hsum_2 _ (fun q h1 h2 => by simp [hψ_val q, h1, h2])]
      simp only [mulVec, dotProduct, Pi.star_apply, hψ_val, ↓reduceIte, h00_11.symm]
      rw [hsum_2 _ (fun q h1 h2 => by simp [h1, h2]),
        hsum_2 _ (fun q h1 h2 => by simp [h1, h2])]
      simp only [↓reduceIte, h00_11.symm, partialTranspose, p00, p11, Complex.star_def,
        Complex.conj_ofReal]
      change (α : ℂ) * ((U * ρ * star U) p00 p00 * (α : ℂ) + (U * ρ * star U) p01 p10 * (β : ℂ)) +
          (β : ℂ) * ((U * ρ * star U) p10 p01 * (α : ℂ) + (U * ρ * star U) p11 p11 * (β : ℂ)) = _
      rw [hM_00, hM_11, hM_01_10, hM_10_01]; push_cast; ring
    rw [hval, Complex.ofReal_re] at hnn; exact hnn
  have hi3_pos : 0 < p i3 := by
    rcases (hp_nn i3).eq_or_lt with h0 | hpos
    · exfalso
      have h1 : p i1 = 0 := le_antisymm (by rw [h0]; exact hp_anti (show i3.val ≤ i1.val by dsimp only [i3, i1]; omega)) (hp_nn i1)
      have h2 : p i2 = 0 := le_antisymm (by rw [h0]; exact hp_anti (show i3.val ≤ i2.val by dsimp only [i3, i2]; omega)) (hp_nn i2)
      have hq := hquad 1 1; rw [← h0, h1, h2] at hq
      have hp0_0 : p i0 = 0 := le_antisymm (by linarith only [hq]) (hp_nn i0)
      have hall0 : ∑ i : Fin D, p i = 0 := Finset.sum_eq_zero fun i _ =>
        le_antisymm ((hp_anti (show i0 ≤ i by dsimp only [i0]; exact Nat.zero_le _)).trans hp0_0.le) (hp_nn i)
      linarith only [hp_sum, hall0]
    · exact hpos
  refine ⟨hi3_pos, ?_⟩
  have hsq : (p i0 - p i2) ^ 2 ≤ 4 * (p i1 * p i3) := by
    have hq := hquad 1 ((p i0 - p i2) / (2 * p i3))
    have hmul := mul_le_mul_of_nonneg_left hq (show 0 ≤ 4 * p i3 by linarith only [hi3_pos])
    have hid : 4 * p i3 * (1 ^ 2 * p i1 + ((p i0 - p i2) / (2 * p i3)) ^ 2 * p i3 +
        1 * ((p i0 - p i2) / (2 * p i3)) * (p i2 - p i0)) = 4 * (p i1 * p i3) - (p i0 - p i2) ^ 2 := by
      field_simp [hi3_pos.ne']; ring
    linarith only [hmul, hid]
  have hle_sqrt : p i0 - p i2 ≤ 2 * Real.sqrt (p i1 * p i3) := by
    have h1 : p i0 - p i2 ≤ Real.sqrt (4 * (p i1 * p i3)) := Real.le_sqrt_of_sq_le hsq
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
    exact h1
  linarith only [hle_sqrt]

/-- Theorem 5 (`PROOF_v149`): every block-positive witness with at most one strictly negative
eigenvalue (arbitrary Schmidt rank) is nonnegative on every APPT state across all `2 ≤ N, 2 ≤ M`. -/
theorem single_neg_bp_nonneg_on_appt_all_dims_proof
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (W : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) (hW : IsProductPositive W)
    (hOneNeg : ∃ (n_neg : ℝ) (z : Fin N × Fin M → ℂ),
      0 ≤ n_neg ∧ (W + (n_neg : ℂ) • Matrix.vecMulVec z (star z)).PosSemidef)
    (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hρ : IsDensityMatrix ρ) (hAPPT : IsAbsolutelyPPT ρ) :
    0 ≤ (W * ρ).trace.re := by
  -- Step 1: Handle `Tr W = 0`, otherwise normalize to unit-trace `W1`!
  have htr_nn : 0 ≤ W.trace.re := bp_trace_re_nonneg hW
  rcases htr_nn.eq_or_lt with h0 | htr_pos
  · rw [bp_eq_zero_of_trace_re_eq_zero hW h0.symm, Matrix.zero_mul, trace_zero, Complex.zero_re]
  let W1 : State N M := ((W.trace.re⁻¹ : ℝ) : ℂ) • W
  have hW1_bp : IsProductPositive W1 := bp_smul_pos hW (inv_pos.mpr htr_pos).le
  have hW1_tr : W1.trace.re = 1 := by
    dsimp only [W1]; rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul, inv_mul_cancel₀ htr_pos.ne']
  suffices hmain : 0 ≤ (W1 * ρ).trace.re by
    dsimp only [W1] at hmain
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at hmain
    have := mul_nonneg htr_pos.le hmain
    rwa [← mul_assoc, mul_inv_cancel₀ htr_pos.ne', one_mul] at this
  obtain ⟨n0, z0, hn0, hshift0⟩ := hOneNeg
  have hshift1 : (W1 + ((W.trace.re⁻¹ * n0 : ℝ) : ℂ) • vecMulVec z0 (star z0)).PosSemidef := by
    have heq : W1 + ((W.trace.re⁻¹ * n0 : ℝ) : ℂ) • vecMulVec z0 (star z0) =
        ((W.trace.re⁻¹ : ℝ) : ℂ) • (W + (n0 : ℂ) • vecMulVec z0 (star z0)) := by
      dsimp only [W1]; simp only [smul_add, smul_smul, Complex.ofReal_mul]
    rw [heq]; exact hshift0.smul (by exact_mod_cast (inv_pos.mpr htr_pos).le)
  -- Step 2: Apply `atMostOneNeg_eigenpair` to `W1`: if PSD, immediate!
  rcases atMostOneNeg_eigenpair hW1_bp.1 (mul_nonneg (inv_pos.mpr htr_pos).le hn0) hshift1 with
    hW1_psd | ⟨n_neg, Z, hn_pos, hZ_n, hW1Z, hR1_psd, _⟩
  · exact posSemidef_trace_mul_nonneg hW1_psd hρ.1
  have hn_half : n_neg ≤ 1 / 2 := by
    have h := bp_neg_eig_le_half (by omega) (by omega) hW1_bp hW1_tr hZ_n
    have hv : (star Z ⬝ᵥ W1 *ᵥ Z).re = -n_neg := by
      rw [hW1Z, dotProduct_smul, smul_eq_mul, dot_self_eq_re Z, hZ_n, Complex.ofReal_one, mul_one,
        Complex.neg_re, Complex.ofReal_re]
    linarith only [h, hv]
  -- Step 3: Top-2 eigenpairs `(U, r)` and `(V, s)` of `W1`!
  have hcard4 : 4 ≤ Fintype.card (Fin N × Fin M) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith only [hN, hM]
  obtain ⟨U, V, r, s, hU, hV, hUV, _, _, hs0, hsr, hW1U, hW1V, _, htop2⟩ :=
    top2_eig_of_single_neg hcard4 hW1_bp.1 hn_pos hZ_n hW1Z hR1_psd
  have hW1_max1 (u : Fin N × Fin M → ℂ) (hu : (star u ⬝ᵥ u).re = 1) : (star u ⬝ᵥ W1 *ᵥ u).re ≤ r := by
    -- If `s ≤ (star u ⬝ᵥ W1 *ᵥ u).re`, pick any unit `v ⊥ u`? Better: direct spectral check via `W1 - r • 1 ⪯ 0`!
    -- Even simpler: pick `w ⊥ u` in `span{U, V}` (since `U ⊥ V` are 2D), then `W1[w] ≥ s`, so `W1[u] + s ≤ W1[u] + W1[w] ≤ r + s`!
    let cU := star u ⬝ᵥ U; let cV := star u ⬝ᵥ V
    obtain ⟨w, hw_n, huw, hw_ge_s⟩ : ∃ w : Fin N × Fin M → ℂ, (star w ⬝ᵥ w).re = 1 ∧
        star u ⬝ᵥ w = 0 ∧ s ≤ (star w ⬝ᵥ W1 *ᵥ w).re := by
      by_cases hc : cU = 0 ∧ cV = 0
      · refine ⟨V, hV, hc.2, ?_⟩
        rw [hW1V, dotProduct_smul, smul_eq_mul, dot_self_eq_re V, hV, Complex.ofReal_one, mul_one,
          Complex.ofReal_re]
      · push Not at hc
        let w0 := cV • U - cU • V
        have hUU : star U ⬝ᵥ U = 1 := by rw [dot_self_eq_re, hU, Complex.ofReal_one]
        have hVV : star V ⬝ᵥ V = 1 := by rw [dot_self_eq_re, hV, Complex.ofReal_one]
        have hVU : star V ⬝ᵥ U = 0 := by rw [dot_conj_symm_any, hUV, star_zero]
        have hw0_n : (star w0 ⬝ᵥ w0).re = ‖cV‖ ^ 2 + ‖cU‖ ^ 2 := by
          have h1 : star w0 ⬝ᵥ w0 = star cV * cV + star cU * cU := by
            dsimp only [w0]; simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub,
              smul_dotProduct, dotProduct_smul, smul_eq_mul, hUU, hVV, hUV, hVU]; ring
          have hre := congrArg Complex.re h1
          simp only [Complex.add_re, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
            Complex.ofReal_re] at hre; exact hre
        have hw0_pos : 0 < (star w0 ⬝ᵥ w0).re := by
          rw [hw0_n]; by_cases h1 : cU = 0
          · have h2 : cV ≠ 0 := hc h1; nlinarith only [sq_pos_of_pos (norm_pos_iff.mpr h2), sq_nonneg ‖cU‖]
          · nlinarith only [sq_pos_of_pos (norm_pos_iff.mpr h1), sq_nonneg ‖cV‖]
        let w := (((Real.sqrt (star w0 ⬝ᵥ w0).re)⁻¹ : ℝ) : ℂ) • w0
        have hw_n : (star w ⬝ᵥ w).re = 1 := by
          dsimp only [w]
          rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
            Real.mul_self_sqrt hw0_pos.le, Complex.re_ofReal_mul, inv_mul_cancel₀ hw0_pos.ne']
        have huw : star u ⬝ᵥ w = 0 := by
          dsimp only [w]; rw [dotProduct_smul, smul_eq_mul]
          have h0 : star u ⬝ᵥ w0 = 0 := by
            dsimp only [w0]; rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            change cV * cU - cU * cV = 0; ring
          rw [h0, mul_zero]
        have hw0_W : (star w0 ⬝ᵥ W1 *ᵥ w0).re = r * ‖cV‖ ^ 2 + s * ‖cU‖ ^ 2 := by
          have h1 : star w0 ⬝ᵥ W1 *ᵥ w0 = (r : ℂ) * (star cV * cV) + (s : ℂ) * (star cU * cU) := by
            dsimp only [w0]
            rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hW1U, hW1V,
              star_sub, star_smul, star_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub]
            simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hUU, hVV, hUV, hVU]; ring
          have hre := congrArg Complex.re h1
          simp only [Complex.add_re, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
            ← Complex.ofReal_mul, Complex.ofReal_re] at hre; exact hre
        refine ⟨w, hw_n, huw, ?_⟩
        dsimp only [w]
        rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt hw0_pos.le, Complex.re_ofReal_mul, hw0_W, hw0_n]
        rw [inv_mul_eq_div, le_div_iff₀ (by linarith only [hw0_pos, hw0_n] : 0 < ‖cV‖ ^ 2 + ‖cU‖ ^ 2)]
        nlinarith only [hsr, sq_nonneg ‖cV‖, sq_nonneg ‖cU‖]
    linarith only [htop2 u w hu hw_n huw, hw_ge_s]
  -- Step 4: Diagonalize `ρ` descending via `finProdFinEquiv` + `exists_cdiag_sorted_desc`!
  let D : ℕ := N * M
  have hD4 : 4 ≤ D := by dsimp only [D]; nlinarith only [hN, hM]
  let ρF : Sq D := ρ.submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  have hρF_psd : ρF.PosSemidef := hρ.1.submatrix finProdFinEquiv.symm
  obtain ⟨QF, p, hQFhQF, hdiagF, hp_anti⟩ := exists_cdiag_sorted_desc hρF_psd.isHermitian
  let Q : State N M := QF.submatrix finProdFinEquiv finProdFinEquiv
  have hQhQ : Qᴴ * Q = 1 := by
    ext a c; rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := congrFun (congrFun hQFhQF (finProdFinEquiv a)) (finProdFinEquiv c)
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    have hsum : ∑ k : Fin N × Fin M, Qᴴ a k * Q k c =
        ∑ k : Fin D, QFᴴ (finProdFinEquiv a) k * QF k (finProdFinEquiv c) :=
      finProdFinEquiv.sum_comp fun k => QFᴴ (finProdFinEquiv a) k * QF k (finProdFinEquiv c)
    rw [hsum, h1]; simp [finProdFinEquiv.injective.eq_iff]
  have hQQh : Q * Qᴴ = 1 := mul_conjTranspose_eq_one_any hQhQ
  have hdiag : ρ = Q * diagonal (fun q : Fin N × Fin M => (p (finProdFinEquiv q) : ℂ)) * Qᴴ := by
    ext a c
    have h1 := congrFun (congrFun hdiagF (finProdFinEquiv a)) (finProdFinEquiv c)
    simp only [ρF, cdiag, submatrix_apply, Equiv.symm_apply_apply] at h1
    rw [h1, Matrix.mul_apply, Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
    exact (finProdFinEquiv.sum_comp fun k => QF (finProdFinEquiv a) k * (p k : ℂ) * QFᴴ k (finProdFinEquiv c)).symm
  have hp_nn (i : Fin D) : 0 ≤ p i := by
    have hpsd := hρF_psd.conjTranspose_mul_mul_same QF
    have hconj : QFᴴ * ρF * QF = diagonal (fun k => (p k : ℂ)) := by
      rw [hdiagF, cdiag]
      calc QFᴴ * (QF * diagonal (fun k => (p k : ℂ)) * QFᴴ) * QF
          = (QFᴴ * QF) * diagonal (fun k => (p k : ℂ)) * (QFᴴ * QF) := by simp only [Matrix.mul_assoc]
        _ = diagonal (fun k => (p k : ℂ)) := by rw [hQFhQF, Matrix.one_mul, Matrix.mul_one]
    rw [hconj] at hpsd; simpa using (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).1
  have hp_sum : ∑ i : Fin D, p i = 1 := by
    have h1 : ρ.trace = ∑ q : Fin N × Fin M, (p (finProdFinEquiv q) : ℂ) := by
      rw [hdiag, Matrix.trace_mul_cycle, hQhQ, Matrix.one_mul, trace_diagonal]
    rw [hρ.2] at h1
    have h2 : ∑ q : Fin N × Fin M, p (finProdFinEquiv q) = ∑ i : Fin D, p i :=
      finProdFinEquiv.sum_comp p
    have hre := congrArg Complex.re h1
    rw [Complex.one_re, Complex.re_sum] at hre
    simp only [Complex.ofReal_re] at hre; linarith only [hre, h2]
  -- Step 5: Apply `appt_four_eig_bound` to get `0 < p i3` and `p i0 ≤ p i2 + 2 √(p i1 * p i3)`!
  obtain ⟨hi3_pos, h4eig⟩ := appt_four_eig_bound hN hM hρ hAPPT hQhQ hp_anti hp_nn hp_sum hdiag
  let i0 : Fin D := ⟨0, by omega⟩
  let i3 : Fin D := ⟨D - 3, by omega⟩
  let i2 : Fin D := ⟨D - 2, by omega⟩
  let i1 : Fin D := ⟨D - 1, by omega⟩
  let y : ℝ := p i2 / p i3
  let t : ℝ := Real.sqrt (p i1 / p i3)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = p i1 / p i3 := Real.sq_sqrt (div_nonneg (hp_nn i1) hi3_pos.le)
  have hp1_le_p2 : p i1 ≤ p i2 := hp_anti (show i2.val ≤ i1.val by dsimp only [i2, i1]; omega)
  have hp2_le_p3 : p i2 ≤ p i3 := hp_anti (show i3.val ≤ i2.val by dsimp only [i3, i2]; omega)
  have hp3_le_p0 : p i3 ≤ p i0 := hp_anti (show i0.val ≤ i3.val by dsimp only [i0, i3]; exact Nat.zero_le _)
  have ht_le1 : t ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by rw [one_pow]; exact (div_le_one hi3_pos).mpr (hp1_le_p2.trans hp2_le_p3)⟩
  have hy_le1 : y ≤ 1 := (div_le_one hi3_pos).mpr hp2_le_p3
  have ht2_le_y : t ^ 2 ≤ y := by rw [ht_sq]; exact div_le_div_of_nonneg_right hp1_le_p2 hi3_pos.le
  have hp0_ratio : p i0 / p i3 ≤ 2 * t + y := by
    have hdiv := div_le_div_of_nonneg_right h4eig hi3_pos.le
    have hrat : Real.sqrt (p i1 * p i3) / p i3 = t := by
      dsimp only [t]
      rw [Real.sqrt_mul (hp_nn i1), Real.sqrt_div (hp_nn i1)]
      have hsq : Real.sqrt (p i3) * Real.sqrt (p i3) = p i3 := Real.mul_self_sqrt hi3_pos.le
      have hne : Real.sqrt (p i3) ≠ 0 := (Real.sqrt_pos.mpr hi3_pos).ne'
      rw [div_eq_div_iff hi3_pos.ne' hne, mul_assoc, hsq, mul_comm]
    have hR : (p i2 + 2 * Real.sqrt (p i1 * p i3)) / p i3 = 2 * t + y := by
      dsimp only [y]; rw [add_div, mul_div_assoc, hrat]; ring
    rwa [hR] at hdiv
  have h1m2t_le_y : 1 - 2 * t ≤ y := by
    have : 1 ≤ p i0 / p i3 := (one_le_div hi3_pos).mpr hp3_le_p0
    linarith only [this, hp0_ratio]
  -- Step 6: Decompose `ρ = p i3 • 1 + ρ_+ - (p i3 - p i2) |q i2⟩⟨q i2| - (p i3 - p i1) |q i1⟩⟨q i1|`!
  let qvec (i : Fin D) : Fin N × Fin M → ℂ := fun a => Q a (finProdFinEquiv.symm i)
  have hq_dot (i j : Fin D) : star (qvec i) ⬝ᵥ qvec j = if i = j then 1 else 0 := by
    have h := congrFun (congrFun hQhQ (finProdFinEquiv.symm i)) (finProdFinEquiv.symm j)
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    have hiff : (finProdFinEquiv.symm i = finProdFinEquiv.symm j) ↔ i = j :=
      finProdFinEquiv.symm.injective.eq_iff
    simp only [hiff] at h
    simpa only [qvec, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply] using h
  have hq_sum_I : ∑ i : Fin D, vecMulVec (qvec i) (star (qvec i)) = (1 : State N M) := by
    ext a c; rw [Matrix.sum_apply, ← hQQh, Matrix.mul_apply]
    simpa [qvec, vecMulVec_apply, conjTranspose_apply] using
      (finProdFinEquiv.sum_comp fun i => Q a (finProdFinEquiv.symm i) * Qᴴ (finProdFinEquiv.symm i) c).symm
  have hρ_sum : ρ = ∑ i : Fin D, (p i : ℂ) • vecMulVec (qvec i) (star (qvec i)) := by
    rw [hdiag]; ext a c; rw [Matrix.mul_apply, Matrix.sum_apply]; simp_rw [Matrix.mul_diagonal]
    have h1 := finProdFinEquiv.sum_comp fun i => Q a (finProdFinEquiv.symm i) * (p i : ℂ) *
      Qᴴ (finProdFinEquiv.symm i) c
    have h2 : ∑ x : Fin N × Fin M, Q a x * (p (finProdFinEquiv x) : ℂ) * Qᴴ x c =
        ∑ i : Fin D, Q a (finProdFinEquiv.symm i) * (p i : ℂ) * Qᴴ (finProdFinEquiv.symm i) c := by
      simpa using h1
    rw [h2]; refine Finset.sum_congr rfl fun i _ => ?_
    simp [qvec, vecMulVec_apply, conjTranspose_apply]; ring
  let Splus : Finset (Fin D) := Finset.univ.filter (fun i => i.val < D - 3)
  let ρplus : State N M := ∑ i ∈ Splus, ((p i - p i3 : ℝ) : ℂ) • vecMulVec (qvec i) (star (qvec i))
  have hρ_decomp : ρ = (p i3 : ℂ) • (1 : State N M) + ρplus -
      ((p i3 - p i2 : ℝ) : ℂ) • vecMulVec (qvec i2) (star (qvec i2)) -
      ((p i3 - p i1 : ℝ) : ℂ) • vecMulVec (qvec i1) (star (qvec i1)) := by
    rw [hρ_sum, ← hq_sum_I, Finset.smul_sum]
    have hsplit_all : ∑ i : Fin D, (p i : ℂ) • vecMulVec (qvec i) (star (qvec i)) =
        (∑ i : Fin D, (p i3 : ℂ) • vecMulVec (qvec i) (star (qvec i))) +
        ∑ i : Fin D, ((p i - p i3 : ℝ) : ℂ) • vecMulVec (qvec i) (star (qvec i)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← add_smul]; congr 1; push_cast; ring
    rw [hsplit_all]
    have htail : ∑ i : Fin D, ((p i - p i3 : ℝ) : ℂ) • vecMulVec (qvec i) (star (qvec i)) =
        ρplus - ((p i3 - p i2 : ℝ) : ℂ) • vecMulVec (qvec i2) (star (qvec i2)) -
        ((p i3 - p i1 : ℝ) : ℂ) • vecMulVec (qvec i1) (star (qvec i1)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin D => i.val < D - 3)]
      have hcomp : Finset.univ.filter (fun i : Fin D => ¬ i.val < D - 3) = {i3, i2, i1} := by
        ext i; simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, i3, i2, i1]; omega
      have h32 : i3 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp only [i3, i2] at this; omega
      have h31 : i3 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp only [i3, i1] at this; omega
      have h21 : i2 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp only [i2, i1] at this; omega
      rw [hcomp, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h32, h31⟩),
        Finset.sum_pair h21]
      simp only [sub_self, Complex.ofReal_zero, zero_smul, zero_add]
      dsimp only [ρplus, Splus]; ext a c
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [htail]; abel
  have hρplus_psd : ρplus.PosSemidef := by
    refine Matrix.posSemidef_sum Splus fun i hi => ?_
    have hge : p i3 ≤ p i := hp_anti (le_of_lt (Finset.mem_filter.mp hi).2)
    exact (posSemidef_vecMulVec_self_star (qvec i)).smul (by exact_mod_cast sub_nonneg.mpr hge)
  have hρplus_ub : (((p i0 - p i3 : ℝ) : ℂ) • (1 : State N M) - ρplus).PosSemidef := by
    rw [← hq_sum_I, Finset.smul_sum]
    have hdiff : (∑ i : Fin D, ((p i0 - p i3 : ℝ) : ℂ) • vecMulVec (qvec i) (star (qvec i))) - ρplus =
        (∑ i ∈ Splus, ((p i0 - p i : ℝ) : ℂ) • vecMulVec (qvec i) (star (qvec i))) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin D => ¬ i.val < D - 3),
          ((p i0 - p i3 : ℝ) : ℂ) • vecMulVec (qvec i) (star (qvec i)) := by
      conv_lhs => rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin D => i.val < D - 3)]
      dsimp only [ρplus, Splus]
      rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_smul]; congr 1; push_cast; ring
    rw [hdiff]
    refine (Matrix.posSemidef_sum Splus fun i _ =>
      (posSemidef_vecMulVec_self_star _).smul (by exact_mod_cast sub_nonneg.mpr (hp_anti (show i0 ≤ i by dsimp only [i0]; exact Nat.zero_le _)))).add
      (Matrix.posSemidef_sum _ fun i _ =>
        (posSemidef_vecMulVec_self_star _).smul (by exact_mod_cast sub_nonneg.mpr hp3_le_p0))
  -- Lower bound `(W1 * ρplus).trace.re ≥ -n_neg * (p i0 - p i3)`!
  have hW1_ρplus : -n_neg * (p i0 - p i3) ≤ (W1 * ρplus).trace.re := by
    have hRnn : 0 ≤ ((W1 + (n_neg : ℂ) • vecMulVec Z (star Z)) * ρplus).trace.re :=
      posSemidef_trace_mul_nonneg hR1_psd hρplus_psd
    rw [add_mul, Matrix.smul_mul (n_neg : ℂ), trace_add, trace_smul (n_neg : ℂ), smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul] at hRnn
    have hZ_le : (vecMulVec Z (star Z) * ρplus).trace.re ≤ p i0 - p i3 := by
      have hnn := posSemidef_trace_mul_nonneg (posSemidef_vecMulVec_self_star Z) hρplus_ub
      rw [mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul,
        trace_vecMulVec, dotProduct_comm, Complex.sub_re, Complex.re_ofReal_mul, hZ_n, mul_one] at hnn
      linarith only [hnn]
    nlinarith only [hRnn, hZ_le, hn_pos]
  -- Upper bound `(p i3 - p i2) * W1[q i2] + (p i3 - p i1) * W1[q i1] ≤ (p i3 - p i1) * r + (p i3 - p i2) * s`!
  have hq2_n : (star (qvec i2) ⬝ᵥ qvec i2).re = 1 := by simp [hq_dot i2 i2]
  have hq1_n : (star (qvec i1) ⬝ᵥ qvec i1).re = 1 := by simp [hq_dot i1 i1]
  have hq12 : star (qvec i1) ⬝ᵥ qvec i2 = 0 := by
    have hne : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp only [i1, i2] at this; omega
    simp [hq_dot i1 i2, hne]
  have htail_ub : (p i3 - p i2) * (star (qvec i2) ⬝ᵥ W1 *ᵥ qvec i2).re +
      (p i3 - p i1) * (star (qvec i1) ⬝ᵥ W1 *ᵥ qvec i1).re ≤ (p i3 - p i1) * r + (p i3 - p i2) * s := by
    have h1 := hW1_max1 (qvec i1) hq1_n
    have h2 := htop2 (qvec i1) (qvec i2) hq1_n hq2_n hq12
    nlinarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp1_le_p2),
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hp2_le_p3)]
  -- Combine into `(W1 * ρ).trace.re ≥ p i3 * L(y)` where `L(y) = 1 + n - r - s + t² r + y s - (2 t + y) n`!
  have hL_lb : p i3 * (1 + n_neg - r - s + t ^ 2 * r + y * s - (2 * t + y) * n_neg) ≤ (W1 * ρ).trace.re := by
    rw [hρ_decomp, Matrix.mul_sub W1, Matrix.mul_sub W1, Matrix.mul_add W1,
      Matrix.mul_smul W1 (p i3 : ℂ), Matrix.mul_smul W1 ((p i3 - p i2 : ℝ) : ℂ),
      Matrix.mul_smul W1 ((p i3 - p i1 : ℝ) : ℂ), Matrix.mul_one, trace_sub, trace_sub, trace_add,
      trace_smul (p i3 : ℂ), trace_smul ((p i3 - p i2 : ℝ) : ℂ), trace_smul ((p i3 - p i1 : ℝ) : ℂ),
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_vecMulVec, mul_vecMulVec, trace_vecMulVec,
      trace_vecMulVec, dotProduct_comm (W1 *ᵥ qvec i2), dotProduct_comm (W1 *ᵥ qvec i1),
      Complex.sub_re, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hW1_tr, mul_one]
    have hp0_ub : p i0 - p i3 ≤ p i3 * (2 * t + y - 1) := by
      have := mul_le_mul_of_nonneg_left hp0_ratio hi3_pos.le
      rw [mul_div_cancel₀ _ hi3_pos.ne'] at this; linarith only [this]
    have hi3_ne : p i3 ≠ 0 := hi3_pos.ne'
    have hp1_eq : p i3 - p i1 = p i3 * (1 - t ^ 2) := by
      rw [ht_sq, mul_sub, mul_one, mul_div_cancel₀ _ hi3_ne]
    have hp2_eq : p i3 - p i2 = p i3 * (1 - y) := by
      dsimp only [y]; rw [mul_sub, mul_one, mul_div_cancel₀ _ hi3_ne]
    have htail2 : (p i3 - p i2) * (star (qvec i2) ⬝ᵥ W1 *ᵥ qvec i2).re +
        (p i3 - p i1) * (star (qvec i1) ⬝ᵥ W1 *ᵥ qvec i1).re ≤
        p i3 * (1 - t ^ 2) * r + p i3 * (1 - y) * s := by
      linarith only [htail_ub, show (p i3 - p i1) * r + (p i3 - p i2) * s =
        p i3 * (1 - t ^ 2) * r + p i3 * (1 - y) * s by rw [hp1_eq, hp2_eq]]
    have hρp : -n_neg * (p i3 * (2 * t + y - 1)) ≤ (W1 * ρplus).trace.re := by
      nlinarith only [hW1_ρplus, hp0_ub, hn_pos]
    have halg : p i3 + (-n_neg * (p i3 * (2 * t + y - 1))) -
        (p i3 * (1 - t ^ 2) * r + p i3 * (1 - y) * s) =
        p i3 * (1 + n_neg - r - s + t ^ 2 * r + y * s - (2 * t + y) * n_neg) := by ring
    linarith only [hρp, htail2, halg]
  -- Step 7: Show `L(y) ≥ 0` on `y ∈ [max(1 - 2 t, t²), 1]` by checking both affine endpoints!
  suffices hL_nn : 0 ≤ 1 + n_neg - r - s + t ^ 2 * r + y * s - (2 * t + y) * n_neg by
    exact le_trans (mul_nonneg hi3_pos.le hL_nn) hL_lb
  -- Right endpoint `y = 1`: `0 ≤ 1 - (1 - t²) r - 2 t n_neg`!
  have hEnd1 : 0 ≤ 1 - (1 - t ^ 2) * r - 2 * t * n_neg := by
    by_cases hnr : n_neg ≤ r
    · have hr_pos : 0 < r := lt_of_lt_of_le hn_pos hnr
      have hsq := bp_max_min_sq_bound hN hM hW1_bp hW1_tr hW1_max1 ⟨U, hU, hW1U⟩ hn_pos.le hZ_n hW1Z
      have hprod : 0 ≤ r * (1 - (1 - t ^ 2) * r - 2 * t * n_neg) := by
        nlinarith only [hsq, sq_nonneg (t * r - n_neg)]
      exact nonneg_of_mul_nonneg_right hprod hr_pos
    · push Not at hnr
      have h1mt2 : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht0, ht_le1]
      nlinarith only [hnr, h1mt2, hn_half, hn_pos, sq_nonneg (1 - t)]
  -- Left endpoint `y_lo = max(1 - 2 t, t²)`:
  by_cases ht_split : t ≤ Real.sqrt 2 - 1
  · -- Subcase `t ≤ √2 - 1`: `y_lo = 1 - 2 t`, use `TwoDipAllDims.bp_arc_bound_all_dims`!
    have hEndL : 0 ≤ 1 - (1 - t ^ 2) * r - 2 * t * s := by
      have harc := bp_arc_bound_all_dims hN hM hW1_bp hW1_tr hU hV hUV ht0 ht_split
      have hUr : (star U ⬝ᵥ W1 *ᵥ U).re = r := by
        rw [hW1U, dotProduct_smul, smul_eq_mul, dot_self_eq_re U, hU, Complex.ofReal_one, mul_one, Complex.ofReal_re]
      have hVs : (star V ⬝ᵥ W1 *ᵥ V).re = s := by
        rw [hW1V, dotProduct_smul, smul_eq_mul, dot_self_eq_re V, hV, Complex.ofReal_one, mul_one, Complex.ofReal_re]
      rw [hUr, hVs] at harc; linarith only [harc]
    -- `L(y)` is convex combination of `L(1 - 2 t)` and `L(1)`!
    have hden : 0 ≤ 2 * t := by linarith only [ht0]
    rcases hden.eq_or_lt with ht_eq0 | ht_pos
    · have ht0' : t = 0 := by linarith only [ht_eq0]
      have hy1 : y = 1 := le_antisymm hy_le1 (by linarith only [h1m2t_le_y, ht0'])
      rw [ht0', hy1]; rw [ht0'] at hEnd1; linarith only [hEnd1]
    · have ht_ne : t ≠ 0 := by linarith only [ht_pos]
      have hw1 : 0 ≤ (1 - y) / (2 * t) := div_nonneg (sub_nonneg.mpr hy_le1) ht_pos.le
      have hw2 : 0 ≤ (y - (1 - 2 * t)) / (2 * t) := div_nonneg (by linarith only [h1m2t_le_y]) ht_pos.le
      have hcomb : 1 + n_neg - r - s + t ^ 2 * r + y * s - (2 * t + y) * n_neg =
          ((1 - y) / (2 * t)) * (1 - (1 - t ^ 2) * r - 2 * t * s) +
          ((y - (1 - 2 * t)) / (2 * t)) * (1 - (1 - t ^ 2) * r - 2 * t * n_neg) := by
        field_simp [ht_ne]; ring
      rw [hcomb]; exact add_nonneg (mul_nonneg hw1 hEndL) (mul_nonneg hw2 hEnd1)
  · -- Subcase `√2 - 1 ≤ t`: `y_lo = t²`, use **Theorem 4** (`single_neg_bp_spectral_bound_all_dims_proof`)!
    have ht_ge : Real.sqrt 2 - 1 ≤ t := le_of_not_ge ht_split
    have hEndL : 0 ≤ 1 - ((1 - t ^ 2) * (r + s) + (2 * t + t ^ 2 - 1) * n_neg) := by
      let P : State N M := vecMulVec U (star U) + vecMulVec V (star V)
      have hP := rank2_proj_of_orthonormal hU hV hUV
      have hT4 := single_neg_bp_spectral_bound_all_dims_proof N M hN hM W1 hW1_bp hW1_tr
        n_neg hn_pos.le Z hZ_n hR1_psd (Or.inr hW1Z) P hP.1 hP.2.1 hP.2.2 t ht_ge ht_le1
      have hWP : (W1 * P).trace.re = r + s := by
        dsimp only [P]
        rw [mul_add, trace_add, mul_vecMulVec, mul_vecMulVec, trace_vecMulVec, trace_vecMulVec,
          dotProduct_comm (W1 *ᵥ U), dotProduct_comm (W1 *ᵥ V), hW1U, hW1V,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dot_self_eq_re U, dot_self_eq_re V,
          hU, hV, Complex.ofReal_one, mul_one, mul_one, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
      rw [hWP] at hT4; linarith only [hT4]
    have hden : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht0, ht_le1]
    rcases hden.eq_or_lt with h1t_eq0 | h1t_pos
    · have ht1 : t ^ 2 = 1 := by linarith only [h1t_eq0]
      have hy1 : y = 1 := le_antisymm hy_le1 (by linarith only [ht2_le_y, ht1])
      rw [hy1]; linarith only [hEnd1, ht1]
    · have hw1 : 0 ≤ (1 - y) / (1 - t ^ 2) := div_nonneg (sub_nonneg.mpr hy_le1) h1t_pos.le
      have hw2 : 0 ≤ (y - t ^ 2) / (1 - t ^ 2) := div_nonneg (sub_nonneg.mpr ht2_le_y) h1t_pos.le
      have hcomb : 1 + n_neg - r - s + t ^ 2 * r + y * s - (2 * t + y) * n_neg =
          ((1 - y) / (1 - t ^ 2)) * (1 - ((1 - t ^ 2) * (r + s) + (2 * t + t ^ 2 - 1) * n_neg)) +
          ((y - t ^ 2) / (1 - t ^ 2)) * (1 - (1 - t ^ 2) * r - 2 * t * n_neg) := by
        field_simp [h1t_pos.ne']; ring
      rw [hcomb]; exact add_nonneg (mul_nonneg hw1 hEndL) (mul_nonneg hw2 hEnd1)

end SingleNegAllDims
end OpenQuantumProblem15
