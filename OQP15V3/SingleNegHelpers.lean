module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.TwoDipAllDims
public import OQP15V3.Single149Cert
public import OQP15V3.PPTSufficiency

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix Finset

namespace OpenQuantumProblem15
namespace SingleNegHelpers

open PurityContact Blocks NeutralLines TwoDipAllDims GurvitsBarnum.Contr

/-! ## Section 1: Basic Linear-Algebra Helpers & Congruence Stationarity -/

lemma dot_self_eq_re {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((star v ⬝ᵥ v).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp only [dotProduct, Complex.im_sum, Complex.star_def, Pi.star_apply, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    exact Finset.sum_eq_zero fun _ _ => by ring

lemma norm_sq_eq_dot_re {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : ι, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma norm_sq_re_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    0 ≤ (star v ⬝ᵥ v).re := by
  rw [norm_sq_eq_dot_re]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vec_eq_zero_of_dot_re_eq_zero {ι : Type*} [Fintype ι] {v : ι → ℂ}
    (hv : (star v ⬝ᵥ v).re = 0) : v = 0 := by
  rw [norm_sq_eq_dot_re] at hv
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖v j‖).mp hv i (mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)

lemma dot_conj_symm_any {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]

lemma herm_dot_comm_any {ι : Type*} [Fintype ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (u v : ι → ℂ) : star v ⬝ᵥ H *ᵥ u = star (star u ⬝ᵥ H *ᵥ v) := by
  rw [dotProduct_mulVec, ← hH.eq, ← star_mulVec, dot_conj_symm_any, hH.eq]

lemma mul_conjTranspose_eq_one_any {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℂ}
    (h : Qᴴ * Q = 1) : Q * Qᴴ = 1 :=
  mem_unitaryGroup_iff.mp (mem_unitaryGroup_iff'.mpr h)

lemma posSemidef_trace_mul_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨r, w, hw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  rw [hw, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (w k))).1

lemma posSemidef_of_herm_idem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hH : P.IsHermitian) (hI : P * P = P) : P.PosSemidef := by
  have h : Pᴴ * P = P := by rw [hH.eq, hI]
  rw [← h]; exact Matrix.posSemidef_conjTranspose_mul_self P

lemma cauchy_schwarz_dot {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (star u ⬝ᵥ u).re * (star v ⬝ᵥ v).re := by
  have htri : ‖star u ⬝ᵥ v‖ ≤ ∑ i : ι, ‖u i‖ * ‖v i‖ := by
    simpa [dotProduct, norm_mul, norm_star] using norm_sum_le Finset.univ (fun i => star (u i) * v i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  have h2 := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  rwa [← norm_sq_eq_dot_re u, ← norm_sq_eq_dot_re v] at h2

/-- Local congruence stationarity requiring only factor-1 congruence optimality `V = (A ⊗ I)ᴴ W (A ⊗ I)`. -/
theorem stationary_TrB_congr {n m : ℕ} {W T : State n m}
    (hw : W.IsHermitian) (hT : T.IsHermitian) (hwt : W.trace.re = 1)
    (hmax : ∀ A : Sq n,
      (((A ⊗ₖ (1 : Sq m))ᴴ * W * (A ⊗ₖ (1 : Sq m))) * T).trace.re ≤
        (W * T).trace.re * ((A ⊗ₖ (1 : Sq m))ᴴ * W * (A ⊗ₖ (1 : Sq m))).trace.re) :
    (((W * T).trace.re : ℝ) : ℂ) • TrB W = TrB (W * T) := by
  let R : ℝ := (W * T).trace.re
  have hzero (B : Sq n) : (Bᴴ * ((R : ℂ) • TrB W - TrB (W * T))).trace.re = 0 := by
    let D : State n m := B ⊗ₖ (1 : Sq m)
    let X : State n m := Dᴴ * W + W * D
    let Y : State n m := Dᴴ * W * D
    have hlin : (R * X.trace.re - (X * T).trace.re) / 2 = 0 := by
      apply ThreeBudget.stationarity (R * Y.trace.re - (Y * T).trace.re)
      intro t
      have hle := hmax (1 + t • B)
      have hD : ((1 + t • B) ⊗ₖ (1 : Sq m)) = 1 + t • D := by
        rw [add_kronecker, one_kronecker_one, smul_kronecker]
      rw [hD] at hle
      have hid : (1 + t • D)ᴴ * W * (1 + t • D) = W + t • X + t ^ 2 • Y := by
        simp only [X, Y, conjTranspose_add, conjTranspose_one, conjTranspose_smul, star_trivial,
          add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
        module
      rw [hid] at hle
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
        have hDh : Dᴴ = Bᴴ ⊗ₖ (1 : Sq m) := by dsimp only [D]; rw [conjTranspose_kronecker, conjTranspose_one]
        rw [hDh, trace_kron_one_mul]
      have h2 : (W * D).trace.re = (Dᴴ * W).trace.re := by
        have : (W * D)ᴴ = Dᴴ * W := by rw [conjTranspose_mul, hw.eq]
        rw [← this, trace_conj_re]
      simp only [X, trace_add, Complex.add_re, h2, h1]; ring
    have hXT : (X * T).trace.re = 2 * (Bᴴ * TrB (W * T)).trace.re := by
      have h1 : (Dᴴ * W * T).trace = (Bᴴ * TrB (W * T)).trace := by
        have hDh : Dᴴ = Bᴴ ⊗ₖ (1 : Sq m) := by dsimp only [D]; rw [conjTranspose_kronecker, conjTranspose_one]
        rw [Matrix.mul_assoc, hDh, trace_kron_one_mul]
      have h2 : (W * D * T).trace.re = (Dᴴ * W * T).trace.re := by
        calc (W * D * T).trace.re = (T * W * D).trace.re := by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
          _ = ((T * W * D)ᴴ).trace.re := (trace_conj_re _).symm
          _ = (Dᴴ * W * T).trace.re := by rw [conjTranspose_mul, conjTranspose_mul, hw.eq, hT.eq, Matrix.mul_assoc]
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
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hij))

/-! ## Section 2: Descending Unitary Diagonalization & At-Most-One-Negative Eigenpair Extraction -/

/-- Unitary diagonalization on `Fin k` with eigenvalues sorted descending `d 0 ≥ d 1 ≥ ...`. -/
theorem exists_cdiag_sorted_desc {k : ℕ} {A : Sq k} (hA : A.IsHermitian) :
    ∃ (Q : Sq k) (d : Fin k → ℝ),
      Qᴴ * Q = 1 ∧ A = cdiag Q (fun i => (d i : ℂ)) ∧ Antitone d := by
  obtain ⟨U, lam, hUhU, hdiag⟩ := exists_cdiag_of_isHermitian hA
  let σ : Equiv.Perm (Fin k) := Tuple.sort (fun i => OrderDual.toDual (lam i))
  let P : Sq k := fun i j => if i = σ j then 1 else 0
  have hPhP : Pᴴ * P = 1 := by
    ext a c; rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 (r : Fin k) : Pᴴ a r * P r c = if r = σ a ∧ r = σ c then 1 else 0 := by
      rw [conjTranspose_apply]; dsimp only [P]
      by_cases hr1 : r = σ a <;> by_cases hr2 : r = σ c <;> simp [hr1, hr2]
    simp_rw [h1]
    by_cases hac : a = c
    · subst hac; simp
    · simp only [hac, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ => ?_
      have : ¬ (r = σ a ∧ r = σ c) := fun ⟨h1, h2⟩ => hac (σ.injective (h1.symm.trans h2))
      simp [this]
  have hPPh : P * Pᴴ = 1 := mul_conjTranspose_eq_one_any hPhP
  let Q : Sq k := U * P
  let d : Fin k → ℝ := lam ∘ σ
  have hQhQ : Qᴴ * Q = 1 := by
    dsimp only [Q]; rw [conjTranspose_mul]
    calc Pᴴ * Uᴴ * (U * P) = Pᴴ * (Uᴴ * U) * P := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUhU, Matrix.mul_one, hPhP]
  have hPdiag : P * diagonal (fun j => (d j : ℂ)) * Pᴴ = diagonal (fun i => (lam i : ℂ)) := by
    ext a c
    have hL : (P * diagonal (fun j => (d j : ℂ)) * Pᴴ) a c =
        ∑ j : Fin k, P a j * (d j : ℂ) * star (P c j) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_diagonal, conjTranspose_apply]
    rw [hL, diagonal_apply]
    have hterm (j : Fin k) : P a j * (d j : ℂ) * star (P c j) =
        if j = σ.symm a ∧ a = c then (lam a : ℂ) else 0 := by
      dsimp only [P, d, Function.comp_apply]
      by_cases hj : j = σ.symm a
      · subst hj
        rw [σ.apply_symm_apply]
        by_cases hac : a = c
        · subst hac; simp
        · have hca : c ≠ a := Ne.symm hac
          simp [hac, hca]
      · have haj : a ≠ σ j := fun h => hj (by rw [h, σ.symm_apply_apply])
        simp [hj, haj]
    simp_rw [hterm]
    by_cases hac : a = c
    · subst hac; simp
    · simp [hac]
  have hQdiag : A = cdiag Q (fun i => (d i : ℂ)) := by
    rw [hdiag, cdiag, cdiag]; dsimp only [Q]
    rw [conjTranspose_mul, ← hPdiag]
    simp only [Matrix.mul_assoc]
  have hd_anti : Antitone d := by
    intro i j hij
    exact Tuple.monotone_sort (fun r => OrderDual.toDual (lam r)) hij
  exact ⟨Q, d, hQhQ, hQdiag, hd_anti⟩

/-- Every Hermitian matrix `W` with `W + n_neg |z⟩⟨z| ⪰ 0` (`n_neg ≥ 0`) is EITHER PSD, OR has a
unique strictly negative eigenvalue `-m_neg < 0` with unit eigenvector `Z` such that
`W + m_neg |Z⟩⟨Z| ⪰ 0` (and `m_neg ≤ n_neg` whenever `‖z‖ = 1`). -/
theorem atMostOneNeg_eigenpair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hWh : W.IsHermitian)
    {n_neg : ℝ} (hn0 : 0 ≤ n_neg) {z : ι → ℂ}
    (hshift : (W + (n_neg : ℂ) • vecMulVec z (star z)).PosSemidef) :
    W.PosSemidef ∨
      ∃ (m_neg : ℝ) (Z : ι → ℂ),
        0 < m_neg ∧ (star Z ⬝ᵥ Z).re = 1 ∧
        W *ᵥ Z = (-(m_neg : ℂ)) • Z ∧
        (W + (m_neg : ℂ) • vecMulVec Z (star Z)).PosSemidef ∧
        ((star z ⬝ᵥ z).re = 1 → m_neg ≤ n_neg) := by
  obtain ⟨Q, lam, hQhQ, hdiag⟩ := exists_cdiag_of_isHermitian hWh
  have hQQh : Q * Qᴴ = 1 := mul_conjTranspose_eq_one_any hQhQ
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
  by_cases hall : ∀ k : ι, 0 ≤ lam k
  · left
    rw [hdiag, cdiag]
    have hD_psd : (diagonal (fun i : ι => (lam i : ℂ))).PosSemidef :=
      posSemidef_diagonal_iff.mpr fun i => by exact_mod_cast hall i
    exact hD_psd.mul_mul_conjTranspose_same Q
  · right
    push Not at hall
    obtain ⟨k0, hk0⟩ := hall
    -- Prove no other `k ≠ k0` can have `lam k < 0`!
    have hother_nn (k : ι) (hk : k ≠ k0) : 0 ≤ lam k := by
      by_contra! hlt
      let q0 : ι → ℂ := fun p => Q p k0
      let q1 : ι → ℂ := fun p => Q p k
      let c0 : ℂ := star z ⬝ᵥ q0
      let c1 : ℂ := star z ⬝ᵥ q1
      obtain ⟨α, β, hnz, horth⟩ : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ star z ⬝ᵥ (α • q0 + β • q1) = 0 := by
        by_cases hc : c0 = 0 ∧ c1 = 0
        · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
          rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          change 1 * c0 + 0 * c1 = 0; rw [hc.1, hc.2]; ring
        · push Not at hc
          refine ⟨c1, -c0, ?_, ?_⟩
          · by_cases h0 : c0 = 0
            · exact Or.inl (hc h0)
            · exact Or.inr (neg_ne_zero.mpr h0)
          · rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            change c1 * c0 + -c0 * c1 = 0; ring
      let v : ι → ℂ := α • q0 + β • q1
      have hv_shift : 0 ≤ (star v ⬝ᵥ (W + (n_neg : ℂ) • vecMulVec z (star z)) *ᵥ v).re :=
        (Complex.nonneg_iff.mp (hshift.dotProduct_mulVec_nonneg v)).1
      have hvv_z : star v ⬝ᵥ vecMulVec z (star z) *ᵥ v = 0 := by
        have h1 : star v ⬝ᵥ vecMulVec z (star z) *ᵥ v = (star v ⬝ᵥ z) * (star z ⬝ᵥ v) := by
          simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply]
          calc ∑ a, star (v a) * ∑ b, z a * star (z b) * v b
              = ∑ a, ∑ b, (star (v a) * z a) * (star (z b) * v b) := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
            _ = (∑ a, star (v a) * z a) * (∑ b, star (z b) * v b) := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
        rw [h1, horth, mul_zero]
      have hq00 : star q0 ⬝ᵥ q0 = 1 := by simpa [q0] using hcol_dot k0 k0
      have hq11 : star q1 ⬝ᵥ q1 = 1 := by simpa [q1] using hcol_dot k k
      have hq01 : star q0 ⬝ᵥ q1 = 0 := by simpa [q0, q1, hk.symm] using hcol_dot k0 k
      have hq10 : star q1 ⬝ᵥ q0 = 0 := by simpa [q0, q1, hk] using hcol_dot k k0
      have hvW : (star v ⬝ᵥ W *ᵥ v).re = ‖α‖ ^ 2 * lam k0 + ‖β‖ ^ 2 * lam k := by
        have heig0 : W *ᵥ q0 = (lam k0 : ℂ) • q0 := heig k0
        have heig1 : W *ᵥ q1 = (lam k : ℂ) • q1 := heig k
        have h1 : star v ⬝ᵥ W *ᵥ v = (star α * α) * (lam k0 : ℂ) + (star β * β) * (lam k : ℂ) := by
          change star (α • q0 + β • q1) ⬝ᵥ W *ᵥ (α • q0 + β • q1) = _
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, heig0, heig1,
            star_add, star_smul, star_smul, add_dotProduct, dotProduct_add, dotProduct_add]
          simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hq00, hq11, hq01, hq10]
          ring
        have hre := congrArg Complex.re h1
        simp only [Complex.add_re, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          ← Complex.ofReal_mul, Complex.ofReal_re] at hre
        exact hre
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, hvv_z,
        smul_zero, add_zero, hvW] at hv_shift
      rcases hnz with hα | hβ
      · have hαp : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
        nlinarith [mul_neg_of_pos_of_neg hαp hk0, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖β‖) hlt.le]
      · have hβp : 0 < ‖β‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hβ)
        nlinarith [mul_neg_of_pos_of_neg hβp hlt, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖α‖) hk0.le]
    let m_neg : ℝ := -lam k0
    let Z : ι → ℂ := fun p => Q p k0
    have hm_pos : 0 < m_neg := by dsimp only [m_neg]; linarith
    have hZ_n : (star Z ⬝ᵥ Z).re = 1 := by
      rw [show star Z ⬝ᵥ Z = 1 by simpa [Z] using hcol_dot k0 k0, Complex.one_re]
    have hWZ : W *ᵥ Z = (-(m_neg : ℂ)) • Z := by
      have : (-(m_neg : ℂ)) = (lam k0 : ℂ) := by dsimp only [m_neg]; push_cast; ring
      rw [this]; exact heig k0
    have hR_psd : (W + (m_neg : ℂ) • vecMulVec Z (star Z)).PosSemidef := by
      have hPZ : vecMulVec Z (star Z) = Q * diagonal (fun i : ι => if i = k0 then (1 : ℂ) else 0) * Qᴴ := by
        ext a c
        rw [Matrix.mul_apply]
        simp_rw [Matrix.mul_diagonal]
        simp only [vecMulVec_apply, Z, Pi.star_apply, conjTranspose_apply, mul_ite, mul_one,
          mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      have hsum : W + (m_neg : ℂ) • vecMulVec Z (star Z) =
          Q * diagonal (fun i : ι => ((if i = k0 then (0 : ℝ) else lam i) : ℂ)) * Qᴴ := by
        have hPZ_smul : (m_neg : ℂ) • vecMulVec Z (star Z) =
            Q * ((m_neg : ℂ) • diagonal (fun i : ι => if i = k0 then (1 : ℂ) else 0)) * Qᴴ := by
          rw [hPZ, ← Matrix.smul_mul, ← Matrix.mul_smul]
        rw [hdiag, cdiag, hPZ_smul, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext a c
        simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
        by_cases hac : a = c
        · subst hac
          by_cases ha : a = k0
          · subst ha; simp [m_neg]
          · simp [ha]
        · simp [hac]
      rw [hsum]
      refine (posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same Q
      by_cases hi : i = k0
      · subst hi; simp
      · simp only [hi, ↓reduceIte]; exact_mod_cast hother_nn i hi
    refine ⟨m_neg, Z, hm_pos, hZ_n, hWZ, hR_psd, fun hz1 => ?_⟩
    have hnn := (Complex.nonneg_iff.mp (hshift.dotProduct_mulVec_nonneg Z)).1
    have hval : (star Z ⬝ᵥ (W + (n_neg : ℂ) • vecMulVec z (star z)) *ᵥ Z).re =
        -m_neg + n_neg * ‖star z ⬝ᵥ Z‖ ^ 2 := by
      have h1 : star Z ⬝ᵥ vecMulVec z (star z) *ᵥ Z = (star Z ⬝ᵥ z) * (star z ⬝ᵥ Z) := by
        simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply]
        calc ∑ a, star (Z a) * ∑ b, z a * star (z b) * Z b
            = ∑ a, ∑ b, (star (Z a) * z a) * (star (z b) * Z b) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
          _ = (∑ a, star (Z a) * z a) * (∑ b, star (z b) * Z b) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, hWZ,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, dot_self_eq_re Z, hZ_n, Complex.ofReal_one,
        mul_one, h1, dot_conj_symm_any z Z, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
        Complex.re_ofReal_mul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [hval] at hnn
    have hcs : ‖star z ⬝ᵥ Z‖ ^ 2 ≤ 1 := by
      have := cauchy_schwarz_dot z Z; rw [hz1, hZ_n, one_mul] at this; exact this
    nlinarith [mul_le_mul_of_nonneg_left hcs hn0]

/-! ## Section 3: Exact Two-Sided Schmidt Decomposition (`N ≤ M`) -/

/-- Exact two-sided unitary Schmidt decomposition for any unit vector `Z` on `ℂ^N ⊗ ℂ^M` (`N ≤ M`):
produces `Q_A ∈ U(N)`, `Q_B ∈ U(M)`, descending masses `v 0 ≥ v 1 ≥ ... ≥ 0` summing to `1`, and
Schmidt rank `k ≤ N` (`v i > 0 ↔ i.val < k`) such that
`((Q_A ⊗ Q_B)ᴴ *ᵥ Z) (i, j) = if i.val = j.val ∧ i.val < k then √(v i) else 0`. -/
theorem schmidt_decomp_unitary {N M : ℕ} (hNM : N ≤ M)
    {Z : Fin N × Fin M → ℂ} (hZ : (star Z ⬝ᵥ Z).re = 1) :
    ∃ (QA : Sq N) (QB : Sq M) (v : Fin N → ℝ) (k : ℕ),
      QA ∈ unitaryGroup (Fin N) ℂ ∧ QB ∈ unitaryGroup (Fin M) ℂ ∧
      Antitone v ∧ (∀ i, 0 ≤ v i) ∧ (∑ i : Fin N, v i = 1) ∧
      k ≤ N ∧ (∀ i : Fin N, 0 < v i ↔ i.val < k) ∧
      (∀ (i : Fin N) (j : Fin M),
        ((QA ⊗ₖ QB)ᴴ *ᵥ Z) (i, j) =
          if i.val = j.val ∧ i.val < k then (Real.sqrt (v i) : ℂ) else 0) := by
  let ρA : Sq N := TrB (vecMulVec Z (star Z))
  have hρA_psd : ρA.PosSemidef := by
    have h1 : ρA = ∑ j : Fin M, vecMulVec (fun i => Z (i, j)) (star fun i => Z (i, j)) := by
      ext i l; simp [ρA, TrB, Matrix.sum_apply, vecMulVec_apply]
    rw [h1]; exact Matrix.posSemidef_sum Finset.univ fun j _ => posSemidef_vecMulVec_self_star _
  obtain ⟨QA, v, hQAhQA, hdiagA, hv_anti⟩ := exists_cdiag_sorted_desc hρA_psd.isHermitian
  have hQAu : QA ∈ unitaryGroup (Fin N) ℂ := mem_unitaryGroup_iff'.mpr hQAhQA
  have hQAQAh : QA * QAᴴ = 1 := mem_unitaryGroup_iff.mp hQAu
  have hQAconj : QAᴴ * ρA * QA = diagonal (fun i => (v i : ℂ)) := by
    rw [hdiagA, cdiag]
    calc QAᴴ * (QA * diagonal (fun i => (v i : ℂ)) * QAᴴ) * QA
        = (QAᴴ * QA) * diagonal (fun i => (v i : ℂ)) * (QAᴴ * QA) := by simp only [Matrix.mul_assoc]
      _ = diagonal (fun i => (v i : ℂ)) := by rw [hQAhQA, Matrix.one_mul, Matrix.mul_one]
  have hv_nn (i : Fin N) : 0 ≤ v i := by
    have hpsd := hρA_psd.conjTranspose_mul_mul_same QA
    rw [hQAconj] at hpsd
    simpa using (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).1
  have hv_sum : ∑ i : Fin N, v i = 1 := by
    have h1 : (QAᴴ * ρA * QA).trace = ρA.trace := by rw [Matrix.trace_mul_cycle, hQAQAh, Matrix.one_mul]
    have h2 : ρA.trace = (vecMulVec Z (star Z)).trace := by simp [ρA, TrB, Matrix.trace, Fintype.sum_prod_type]
    have h3 : (vecMulVec Z (star Z)).trace = star Z ⬝ᵥ Z := by rw [trace_vecMulVec, dotProduct_comm]
    rw [hQAconj] at h1
    have hre := congrArg Complex.re (h1.trans (h2.trans h3))
    simpa [trace_diagonal, Complex.re_sum, hZ] using hre
  -- Schmidt rank `k = #{i : Fin N | 0 < v i}`!
  let posSet : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => 0 < v i)
  let k : ℕ := posSet.card
  have hk_le : k ≤ N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  have hk_iff (i : Fin N) : 0 < v i ↔ i.val < k := by
    have hdown (a b : Fin N) (hab : a.val ≤ b.val) (hb : 0 < v b) : 0 < v a :=
      lt_of_lt_of_le hb (hv_anti hab)
    have hset_eq : posSet = Finset.univ.filter (fun j : Fin N => j.val < k) := by
      by_contra hne
      -- Show `posSet` is a downward-closed subset of `Fin N`, hence equals `{j | j.val < k}`!
      have hcard_lt : (Finset.univ.filter (fun j : Fin N => j.val < k)).card = k := by
        have h1 : Finset.univ.filter (fun j : Fin N => j.val < k) =
            Finset.image (fun r : Fin k => (⟨r.val, lt_of_lt_of_le r.isLt hk_le⟩ : Fin N)) Finset.univ := by
          ext j; simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hj; exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
          · rintro ⟨r, rfl⟩; exact r.isLt
        have hinj : Function.Injective (fun r : Fin k => (⟨r.val, lt_of_lt_of_le r.isLt hk_le⟩ : Fin N)) :=
          fun x y h => Fin.ext (by simpa using congrArg Fin.val h)
        rw [h1, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
      -- If `posSet ≠ {j | j.val < k}`, since both have card `k`, there is `a ∈ posSet` with `a.val ≥ k`!
      have hex : ∃ a ∈ posSet, k ≤ a.val := by
        by_contra! hall
        have hsub : posSet ⊆ Finset.univ.filter (fun j : Fin N => j.val < k) := fun j hj =>
          Finset.mem_filter.mpr ⟨mem_univ j, hall j hj⟩
        exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_lt]))
      obtain ⟨a, ha_mem, ha_ge⟩ := hex
      have ha_pos : 0 < v a := (Finset.mem_filter.mp ha_mem).2
      have hsub2 : Finset.univ.filter (fun j : Fin N => j.val ≤ a.val) ⊆ posSet := fun j hj =>
        Finset.mem_filter.mpr ⟨mem_univ j, hdown j a (Finset.mem_filter.mp hj).2 ha_pos⟩
      have hcard_ge : a.val + 1 ≤ k := by
        have h1 : (Finset.univ.filter (fun j : Fin N => j.val ≤ a.val)).card = a.val + 1 := by
          have h2 : Finset.univ.filter (fun j : Fin N => j.val ≤ a.val) =
              Finset.image (fun r : Fin (a.val + 1) => (⟨r.val, by omega⟩ : Fin N)) Finset.univ := by
            ext j; simp only [Finset.mem_filter, mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hj; exact ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
            · rintro ⟨r, rfl⟩; exact Nat.le_of_lt_succ r.isLt
          have hinj : Function.Injective (fun r : Fin (a.val + 1) => (⟨r.val, by omega⟩ : Fin N)) :=
            fun x y h => Fin.ext (by simpa using congrArg Fin.val h)
          rw [h2, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
        rw [← h1]; exact Finset.card_le_card hsub2
      omega
    have hmem : i ∈ posSet ↔ i ∈ Finset.univ.filter (fun j : Fin N => j.val < k) := by rw [hset_eq]
    simpa [posSet] using hmem
  -- Rotate factor 1 by `QA ⊗ I_M`: rows `r i` are pairwise orthogonal with `‖r i‖² = v i`!
  let Z1 : Fin N × Fin M → ℂ := (QA ⊗ₖ (1 : Sq M))ᴴ *ᵥ Z
  let r (i : Fin N) : Fin M → ℂ := fun j => Z1 (i, j)
  have hTrB_Z1 : TrB (vecMulVec Z1 (star Z1)) = diagonal (fun i => (v i : ℂ)) := by
    have hvv : vecMulVec Z1 (star Z1) = (QA ⊗ₖ (1 : Sq M))ᴴ * vecMulVec Z (star Z) * (QA ⊗ₖ (1 : Sq M)) := by
      ext x y
      simp only [Z1, Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Pi.star_apply,
        conjTranspose_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    have hconj : TrB ((QA ⊗ₖ (1 : Sq M))ᴴ * vecMulVec Z (star Z) * (QA ⊗ₖ (1 : Sq M))) = QAᴴ * ρA * QA := by
      ext a c
      have hL : TrB ((QA ⊗ₖ (1 : Sq M))ᴴ * vecMulVec Z (star Z) * (QA ⊗ₖ (1 : Sq M))) a c =
          ∑ j : Fin M, ∑ l : Fin N, ∑ s : Fin N, star (QA s a) * vecMulVec Z (star Z) (s, j) (l, j) * QA l c := by
        simp only [TrB, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kronecker_apply,
          Matrix.one_apply, apply_ite star, star_zero, mul_ite, mul_one, mul_zero, ite_mul,
          zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]; simp
      have hR : (QAᴴ * ρA * QA) a c =
          ∑ l : Fin N, ∑ s : Fin N, ∑ j : Fin M, star (QA s a) * vecMulVec Z (star Z) (s, j) (l, j) * QA l c := by
        simp only [ρA, TrB, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [hL, hR, Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => ?_; rw [Finset.sum_comm]
    rw [hvv, hconj, hQAconj]
  have hr_dot (i l : Fin N) : star (r i) ⬝ᵥ r l = if l = i then (v i : ℂ) else 0 := by
    have h := congrFun (congrFun hTrB_Z1 l) i
    simp only [TrB, vecMulVec_apply, Pi.star_apply, diagonal_apply] at h
    have h1 : star (r i) ⬝ᵥ r l = ∑ j : Fin M, Z1 (l, j) * star (Z1 (i, j)) := by
      simp only [dotProduct, r, Pi.star_apply]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h1, h]; split_ifs with hli
    · subst hli; rfl
    · rfl
  -- Normalized orthonormal right vectors `b i` for `i < k`:
  let b (i : Fin k) : Fin M → ℂ :=
    (((Real.sqrt (v ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩))⁻¹ : ℝ) : ℂ) •
      r ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩
  have hv_k_pos (i : Fin k) : 0 < v ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩ :=
    (hk_iff ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩).mpr i.isLt
  have hb_dot (a c : Fin k) : star (b a) ⬝ᵥ b c = if a = c then 1 else 0 := by
    dsimp only [b]
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hr_dot]
    by_cases hac : a = c
    · subst hac
      have hpos := hv_k_pos a
      simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      rw [show (((Real.sqrt (v ⟨a.val, lt_of_lt_of_le a.isLt hk_le⟩))⁻¹ : ℝ) : ℂ) *
          ((((Real.sqrt (v ⟨a.val, lt_of_lt_of_le a.isLt hk_le⟩))⁻¹ : ℝ) : ℂ) *
            (v ⟨a.val, lt_of_lt_of_le a.isLt hk_le⟩ : ℂ)) =
          (((Real.sqrt (v ⟨a.val, lt_of_lt_of_le a.isLt hk_le⟩))⁻¹ *
            (Real.sqrt (v ⟨a.val, lt_of_lt_of_le a.isLt hk_le⟩))⁻¹ *
            v ⟨a.val, lt_of_lt_of_le a.isLt hk_le⟩ : ℝ) : ℂ) by push_cast; ring,
        ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
    · have hne : (⟨c.val, lt_of_lt_of_le c.isLt hk_le⟩ : Fin N) ≠ ⟨a.val, lt_of_lt_of_le a.isLt hk_le⟩ :=
        fun h => hac (Fin.ext (congrArg Fin.val h).symm)
      simp [hac, hne]
  -- Build Hermitian matrix `G = ∑_{a : Fin k} (N + 1 - a) • |b a⟩⟨b a|` with strictly distinct eigenvalues!
  let wt (a : Fin k) : ℝ := (N + 1 - a.val : ℕ)
  have hwt_pos (a : Fin k) : 0 < wt a := by
    dsimp only [wt]; have : a.val < N := lt_of_lt_of_le a.isLt hk_le; exact_mod_cast (show 0 < N + 1 - a.val by omega)
  have hwt_strict (a c : Fin k) (hlt : a.val < c.val) : wt c < wt a := by
    dsimp only [wt]; have : c.val < N := lt_of_lt_of_le c.isLt hk_le
    exact_mod_cast (show N + 1 - c.val < N + 1 - a.val by omega)
  let G : Sq M := ∑ a : Fin k, (wt a : ℂ) • vecMulVec (b a) (star (b a))
  have hG_psd : G.PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun a _ =>
      (posSemidef_vecMulVec_self_star (b a)).smul (by exact_mod_cast (hwt_pos a).le)
  have hG_mulVec (x : Fin M → ℂ) : G *ᵥ x = ∑ a : Fin k, ((wt a : ℂ) * (star (b a) ⬝ᵥ x)) • b a := by
    funext j
    simp only [G, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : (vecMulVec (b a) (star (b a)) *ᵥ x) j = b a j * (star (b a) ⬝ᵥ x) := by
      simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h1]; ring
  obtain ⟨UB, μ, hUBhUB, hdiagB, hμ_anti⟩ := exists_cdiag_sorted_desc hG_psd.isHermitian
  have hUBUBh : UB * UBᴴ = 1 := mul_conjTranspose_eq_one_any hUBhUB
  let colB (j : Fin M) : Fin M → ℂ := fun p => UB p j
  have hcolB_dot (a c : Fin M) : star (colB a) ⬝ᵥ colB c = if a = c then 1 else 0 := by
    simpa [colB, Matrix.mul_apply, conjTranspose_apply, dotProduct, Matrix.one_apply] using
      congrFun (congrFun hUBhUB a) c
  have hG_eig (j : Fin M) : G *ᵥ colB j = (μ j : ℂ) • colB j := by
    funext p
    have h1 : G * UB = UB * diagonal (fun s => (μ s : ℂ)) := by
      rw [hdiagB, cdiag, Matrix.mul_assoc, Matrix.mul_assoc, hUBhUB, Matrix.mul_one]
    have h2 := congrFun (congrFun h1 p) j
    rw [Matrix.mul_diagonal] at h2
    simpa [colB, Matrix.mul_apply, mulVec, dotProduct, mul_comm] using h2
  have hμ_nn (j : Fin M) : 0 ≤ μ j := by
    have hpsd := hG_psd.conjTranspose_mul_mul_same UB
    have hconj : UBᴴ * G * UB = diagonal (fun s => (μ s : ℂ)) := by
      rw [hdiagB, cdiag]
      calc UBᴴ * (UB * diagonal (fun s => (μ s : ℂ)) * UBᴴ) * UB
          = (UBᴴ * UB) * diagonal (fun s => (μ s : ℂ)) * (UBᴴ * UB) := by simp only [Matrix.mul_assoc]
        _ = diagonal (fun s => (μ s : ℂ)) := by rw [hUBhUB, Matrix.one_mul, Matrix.mul_one]
    rw [hconj] at hpsd; simpa using (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := j))).1
  -- Show for every `j : Fin M` and `a : Fin k`: `(wt a - μ j) * (star (b a) ⬝ᵥ colB j) = 0`!
  have heig_orth (a : Fin k) (j : Fin M) :
      ((wt a - μ j : ℝ) : ℂ) * (star (b a) ⬝ᵥ colB j) = 0 := by
    have h1 : star (b a) ⬝ᵥ G *ᵥ colB j = (μ j : ℂ) * (star (b a) ⬝ᵥ colB j) := by
      rw [hG_eig j, dotProduct_smul, smul_eq_mul]
    have h2 : star (b a) ⬝ᵥ G *ᵥ colB j = (wt a : ℂ) * (star (b a) ⬝ᵥ colB j) := by
      rw [hG_mulVec, dotProduct_sum]
      simp_rw [dotProduct_smul, hb_dot, smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp
    push_cast; linear_combination h2.symm.trans h1
  -- For each `a : Fin k`, `b a` is a unit vector so `∑_j |⟨b a, colB j⟩|² = 1`, hence `∃ j, μ j = wt a`!
  have hparseval (x : Fin M → ℂ) : ∑ j : Fin M, ‖star x ⬝ᵥ colB j‖ ^ 2 = (star x ⬝ᵥ x).re := by
    have h1 : UBᴴ *ᵥ x = fun j => star (colB j) ⬝ᵥ x := by
      funext j; simp [colB, mulVec, dotProduct, conjTranspose_apply]
    have h2 : (star (UBᴴ *ᵥ x) ⬝ᵥ (UBᴴ *ᵥ x)).re = (star x ⬝ᵥ x).re := by
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, hUBUBh, one_mulVec]
    rw [norm_sq_eq_dot_re, h1] at h2
    rw [← h2]; refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only; rw [dot_conj_symm_any x (colB j), norm_star]
  have hex_eig (a : Fin k) : ∃ j : Fin M, μ j = wt a := by
    have hsum1 : ∑ j : Fin M, ‖star (b a) ⬝ᵥ colB j‖ ^ 2 = 1 := by
      rw [hparseval (b a), hb_dot a a]; simp
    have hne : ∃ j : Fin M, star (b a) ⬝ᵥ colB j ≠ 0 := by
      by_contra! hall0
      have h0 : ∑ j : Fin M, ‖star (b a) ⬝ᵥ colB j‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hall0 j, norm_zero, zero_pow two_ne_zero]
      linarith
    obtain ⟨j, hj⟩ := hne
    have h0 := (mul_eq_zero.mp (heig_orth a j)).resolve_right hj
    have hre := congrArg Complex.re h0
    rw [Complex.ofReal_re, Complex.zero_re] at hre
    exact ⟨j, by linarith⟩
  -- For any `j : Fin M` with `μ j > 0`, `∃ a : Fin k, μ j = wt a` AND `colB j = (star (b a) ⬝ᵥ colB j) • b a`!
  have hpos_eig_col (j : Fin M) (hμp : 0 < μ j) :
      ∃ a : Fin k, μ j = wt a ∧ colB j = (star (b a) ⬝ᵥ colB j) • b a := by
    have hne : ∃ a : Fin k, star (b a) ⬝ᵥ colB j ≠ 0 := by
      by_contra! hall0
      have hG0 : G *ᵥ colB j = 0 := by rw [hG_mulVec]; exact Finset.sum_eq_zero fun a _ => by rw [hall0 a, mul_zero, zero_smul]
      rw [hG_eig j] at hG0
      have h1 : (μ j : ℂ) = 0 := by
        have hdot := congrArg (fun v => star (colB j) ⬝ᵥ v) hG0
        simp only [dotProduct_smul, smul_eq_mul, hcolB_dot j j, ↓reduceIte, mul_one, dotProduct_zero] at hdot
        exact hdot
      have := congrArg Complex.re h1; rw [Complex.ofReal_re, Complex.zero_re] at this; linarith
    obtain ⟨a, ha⟩ := hne
    have hμeq : μ j = wt a := by
      have h0 := (mul_eq_zero.mp (heig_orth a j)).resolve_right ha
      have hre := congrArg Complex.re h0; rw [Complex.ofReal_re, Complex.zero_re] at hre; linarith
    have hother0 (c : Fin k) (hc : c ≠ a) : star (b c) ⬝ᵥ colB j = 0 := by
      have hne_wt : wt c ≠ μ j := by
        rw [hμeq]
        rcases lt_or_gt_of_ne (fun h => hc (Fin.ext h)) with hlt | hgt
        · exact (hwt_strict c a hlt).ne'
        · exact (hwt_strict a c hgt).ne
      exact (mul_eq_zero.mp (heig_orth c j)).resolve_left (by exact_mod_cast sub_ne_zero.mpr hne_wt)
    have hGe : G *ᵥ colB j = ((wt a : ℂ) * (star (b a) ⬝ᵥ colB j)) • b a := by
      rw [hG_mulVec, Finset.sum_eq_single a (fun c _ hca => by rw [hother0 c hca, mul_zero, zero_smul])
        (fun h => absurd (mem_univ a) h)]
    rw [hG_eig j, hμeq] at hGe
    have hwt_ne : (wt a : ℂ) ≠ 0 := by exact_mod_cast (hwt_pos a).ne'
    have hcol : colB j = (star (b a) ⬝ᵥ colB j) • b a := by
      funext p
      have hp := congrFun hGe p
      simp only [Pi.smul_apply, smul_eq_mul] at hp
      change colB j p = (star (b a) ⬝ᵥ colB j) * b a p
      exact mul_left_cancel₀ hwt_ne (by linear_combination hp)
    exact ⟨a, hμeq, hcol⟩
  -- Uniqueness of `j` for each `wt a` (orthogonal eigenvectors cannot both be multiples of `b a`!):
  have huniq_eig (j₁ j₂ : Fin M) (a : Fin k) (h1 : μ j₁ = wt a) (h2 : μ j₂ = wt a) : j₁ = j₂ := by
    by_contra hne
    obtain ⟨a1, hμ1, hc1⟩ := hpos_eig_col j₁ (by rw [h1]; exact hwt_pos a)
    obtain ⟨a2, hμ2, hc2⟩ := hpos_eig_col j₂ (by rw [h2]; exact hwt_pos a)
    have ha1 : a1 = a := by
      by_contra h
      rcases lt_or_gt_of_ne (fun e => h (Fin.ext e)) with hlt | hgt
      · linarith [hwt_strict a1 a hlt]
      · linarith [hwt_strict a a1 hgt]
    have ha2 : a2 = a := by
      by_contra h
      rcases lt_or_gt_of_ne (fun e => h (Fin.ext e)) with hlt | hgt
      · linarith [hwt_strict a2 a hlt]
      · linarith [hwt_strict a a2 hgt]
    rw [ha1] at hc1; rw [ha2] at hc2
    have h0 : star (colB j₁) ⬝ᵥ colB j₂ = 0 := by rw [hcolB_dot]; simp [hne]
    rw [hc1, hc2, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hb_dot a a] at h0
    simp only [↓reduceIte, mul_one] at h0
    have hn1 : star (b a) ⬝ᵥ colB j₁ ≠ 0 := by
      intro hz; have : colB j₁ = 0 := by rw [hc1, hz, zero_smul]
      have hdot := hcolB_dot j₁ j₁; simp only [this, dotProduct_zero, ↓reduceIte] at hdot; exact zero_ne_one hdot
    have hn2 : star (b a) ⬝ᵥ colB j₂ ≠ 0 := by
      intro hz; have : colB j₂ = 0 := by rw [hc2, hz, zero_smul]
      have hdot := hcolB_dot j₂ j₂; simp only [this, dotProduct_zero, ↓reduceIte] at hdot; exact zero_ne_one hdot
    exact (mul_ne_zero (star_ne_zero.mpr hn1) hn2) h0
  -- Hence the `k` positive eigenvalues occupy indices `0, 1, ..., k - 1` in order: `μ ⟨a, _⟩ = wt a`!
  have hμ_exact (a : Fin k) : μ ⟨a.val, lt_of_lt_of_le a.isLt (hk_le.trans hNM)⟩ = wt a := by
    suffices haux : ∀ m (hm : m < k), μ ⟨m, lt_of_lt_of_le hm (hk_le.trans hNM)⟩ = wt ⟨m, hm⟩ by
      exact haux a.val a.isLt
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      let am : Fin k := ⟨m, hm⟩
      obtain ⟨j0, hj0⟩ := hex_eig am
      have hle_j0 : m ≤ j0.val := by
        by_contra! hlt
        have hcount : ∀ r : Fin m, ∃ j : Fin M, j.val < j0.val ∧ μ j = wt ⟨r.val, by omega⟩ := by
          intro r
          obtain ⟨jr, hjr⟩ := hex_eig ⟨r.val, by omega⟩
          refine ⟨jr, ?_, hjr⟩
          by_contra! hge
          have h1 : μ jr ≤ μ j0 := hμ_anti hge
          have h2 : wt am < wt ⟨r.val, by omega⟩ := hwt_strict ⟨r.val, by omega⟩ am (by dsimp only [am]; omega)
          linarith only [h1, h2, hjr, hj0]
        choose f hf_lt hf_eq using hcount
        have hf_inj : Function.Injective f := fun r1 r2 heq => by
          have h1 : wt ⟨r1.val, by omega⟩ = wt ⟨r2.val, by omega⟩ := (hf_eq r1).symm.trans (heq ▸ hf_eq r2)
          by_contra hne
          rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt' | hgt'
          · linarith only [hwt_strict ⟨r1.val, by omega⟩ ⟨r2.val, by omega⟩ hlt', h1]
          · linarith only [hwt_strict ⟨r2.val, by omega⟩ ⟨r1.val, by omega⟩ hgt', h1]
        have hinj2 : Function.Injective (fun r : Fin m => (⟨(f r).val, hf_lt r⟩ : Fin j0.val)) :=
          fun x y h => hf_inj (Fin.ext (by simpa using congrArg Fin.val h))
        have hcard1 : (Finset.image (fun r : Fin m => (⟨(f r).val, hf_lt r⟩ : Fin j0.val)) Finset.univ).card = m := by
          rw [Finset.card_image_of_injective Finset.univ hinj2, Finset.card_univ, Fintype.card_fin]
        have hcard2 : (Finset.image (fun r : Fin m => (⟨(f r).val, hf_lt r⟩ : Fin j0.val)) Finset.univ).card ≤ j0.val :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin j0.val)
        omega
      have hge_j0 : j0.val ≤ m := by
        by_contra! hgt
        have hμm_ge : wt am ≤ μ ⟨m, lt_of_lt_of_le hm (hk_le.trans hNM)⟩ := by
          rw [← hj0]; exact hμ_anti (le_of_lt hgt)
        obtain ⟨a', hμm_eq, _⟩ := hpos_eig_col ⟨m, lt_of_lt_of_le hm (hk_le.trans hNM)⟩ (lt_of_lt_of_le (hwt_pos am) hμm_ge)
        have ha'_le : a'.val ≤ m := by
          by_contra! hgt'
          linarith only [hwt_strict am a' (by dsimp only [am]; omega), hμm_ge, hμm_eq]
        rcases lt_or_eq_of_le ha'_le with hlt' | heq'
        · have hprev := ih a'.val hlt' a'.isLt
          have hsame := huniq_eig ⟨a'.val, by omega⟩ ⟨m, lt_of_lt_of_le hm (hk_le.trans hNM)⟩ a' hprev hμm_eq
          have : a'.val = m := congrArg Fin.val hsame
          omega
        · have ha_eq : a' = am := Fin.ext heq'
          rw [ha_eq] at hμm_eq
          have hsame := huniq_eig ⟨m, lt_of_lt_of_le hm (hk_le.trans hNM)⟩ j0 am hμm_eq hj0
          have : m = j0.val := congrArg Fin.val hsame
          omega
      have hj0_eq : j0 = ⟨m, lt_of_lt_of_le hm (hk_le.trans hNM)⟩ := Fin.ext (le_antisymm hge_j0 hle_j0)
      rwa [← hj0_eq]
  -- Phase-adjust columns `0 .. k-1` of `UB` so `col_i(QB) = b i` EXACTLY!
  let ph (j : Fin M) : ℂ :=
    if hj : j.val < k then star (star (b ⟨j.val, hj⟩) ⬝ᵥ colB j) else 1
  have hph_norm (j : Fin M) : star (ph j) * ph j = 1 := by
    dsimp only [ph]; split_ifs with hj
    · obtain ⟨a', hμ', hcol'⟩ := hpos_eig_col j (by
        rw [show j = ⟨j.val, lt_of_lt_of_le hj (hk_le.trans hNM)⟩ from Fin.ext rfl,
          hμ_exact ⟨j.val, hj⟩]
        exact hwt_pos ⟨j.val, hj⟩)
      have ha' : a' = ⟨j.val, hj⟩ := by
        have h := hμ_exact ⟨j.val, hj⟩
        have heq : wt a' = wt ⟨j.val, hj⟩ := hμ'.symm.trans h
        by_contra hne
        rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
        · linarith only [hwt_strict a' ⟨j.val, hj⟩ hlt, heq]
        · linarith only [hwt_strict ⟨j.val, hj⟩ a' hgt, heq]
      rw [ha'] at hcol'
      have hdot := hcolB_dot j j
      rw [hcol', star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hb_dot ⟨j.val, hj⟩ ⟨j.val, hj⟩] at hdot
      simp only [↓reduceIte, mul_one] at hdot
      rw [star_star, mul_comm]; exact hdot
    · simp
  let QB : Sq M := UB * diagonal ph
  have hQBhQB : QBᴴ * QB = 1 := by
    dsimp only [QB]; rw [conjTranspose_mul, diagonal_conjTranspose]
    calc diagonal (star ph) * UBᴴ * (UB * diagonal ph)
        = diagonal (star ph) * (UBᴴ * UB) * diagonal ph := by simp only [Matrix.mul_assoc]
      _ = diagonal (star ph) * diagonal ph := by rw [hUBhUB, Matrix.mul_one]
      _ = diagonal (fun j => star (ph j) * ph j) := diagonal_mul_diagonal _ _
      _ = 1 := by
          ext a c; simp only [diagonal_apply, Matrix.one_apply]
          split_ifs with h
          · exact hph_norm a
          · rfl
  have hQB_col (a : Fin k) : (fun p => QB p ⟨a.val, lt_of_lt_of_le a.isLt (hk_le.trans hNM)⟩) = b a := by
    let j : Fin M := ⟨a.val, lt_of_lt_of_le a.isLt (hk_le.trans hNM)⟩
    obtain ⟨a', hμ', hcol'⟩ := hpos_eig_col j (by rw [hμ_exact a]; exact hwt_pos a)
    have ha' : a' = a := by
      have heq : wt a' = wt a := hμ'.symm.trans (hμ_exact a)
      by_contra hne
      rcases lt_or_gt_of_ne (fun e => hne (Fin.ext e)) with hlt | hgt
      · linarith only [hwt_strict a' a hlt, heq]
      · linarith only [hwt_strict a a' hgt, heq]
    rw [ha'] at hcol'
    have hnorm := hph_norm j
    dsimp only [ph] at hnorm
    have hjlt : j.val < k := a.isLt
    simp only [hjlt, ↓reduceDIte] at hnorm
    funext p
    have h1 : QB p j = colB j p * ph j := by
      dsimp only [QB, colB]; rw [Matrix.mul_diagonal]
    rw [h1, hcol', Pi.smul_apply, smul_eq_mul]
    dsimp only [ph]; simp only [hjlt, ↓reduceDIte]
    have h2 : (star (b a) ⬝ᵥ colB j) * star (star (b a) ⬝ᵥ colB j) = 1 := by
      simpa [star_star] using hnorm
    calc (star (b a) ⬝ᵥ colB j) * b a p * star (star (b a) ⬝ᵥ colB j)
        = ((star (b a) ⬝ᵥ colB j) * star (star (b a) ⬝ᵥ colB j)) * b a p := by ring
      _ = b a p := by rw [h2, one_mul]
  -- Verify `((QA ⊗ QB)ᴴ *ᵥ Z) (i, j) = if i.val = j.val ∧ i.val < k then √(v i) else 0`!
  refine ⟨QA, QB, v, k, hQAu, mem_unitaryGroup_iff'.mpr hQBhQB, hv_anti, hv_nn, hv_sum, hk_le, hk_iff, ?_⟩
  intro i j
  have hsplit : ((QA ⊗ₖ QB)ᴴ *ᵥ Z) (i, j) = star (fun p => QB p j) ⬝ᵥ r i := by
    have hfact : (QA ⊗ₖ QB)ᴴ = ((1 : Sq N) ⊗ₖ QBᴴ) * (QAᴴ ⊗ₖ (1 : Sq M)) := by
      rw [conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have h1 : (QA ⊗ₖ QB)ᴴ *ᵥ Z = ((1 : Sq N) ⊗ₖ QBᴴ) *ᵥ Z1 := by
      dsimp only [Z1]; rw [hfact, ← mulVec_mulVec, conjTranspose_kronecker, conjTranspose_one]
    rw [h1, mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [kronecker_apply, Matrix.one_apply, conjTranspose_apply, ite_mul, one_mul, zero_mul,
      r, dotProduct, Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => by simp
  rw [hsplit]
  by_cases hi : i.val < k
  · let ai : Fin k := ⟨i.val, hi⟩
    have hri_eq : r i = (Real.sqrt (v i) : ℂ) • b ai := by
      dsimp only [b, ai]
      have hpos : 0 < v i := (hk_iff i).mpr hi
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne',
        Complex.ofReal_one, one_smul]
    rw [hri_eq, dotProduct_smul, smul_eq_mul, ← hQB_col ai]
    have hcolQ_dot : star (fun p => QB p j) ⬝ᵥ (fun p => QB p ⟨ai.val, lt_of_lt_of_le ai.isLt (hk_le.trans hNM)⟩) =
        if j = ⟨ai.val, lt_of_lt_of_le ai.isLt (hk_le.trans hNM)⟩ then 1 else 0 := by
      simpa [Matrix.mul_apply, conjTranspose_apply, dotProduct, Matrix.one_apply] using
        congrFun (congrFun hQBhQB j) ⟨ai.val, lt_of_lt_of_le ai.isLt (hk_le.trans hNM)⟩
    rw [hcolQ_dot]
    by_cases hij : i.val = j.val
    · have hjeq : j = ⟨ai.val, lt_of_lt_of_le ai.isLt (hk_le.trans hNM)⟩ := Fin.ext hij.symm
      simp [hij, hjeq]
    · have hjne : j ≠ ⟨ai.val, lt_of_lt_of_le ai.isLt (hk_le.trans hNM)⟩ :=
        fun h => hij (congrArg Fin.val h).symm
      simp [hij, hjne]
  · have hvi0 : v i = 0 := le_antisymm (not_lt.mp (fun h => hi ((hk_iff i).mp h))) (hv_nn i)
    have hri0 : r i = 0 := by
      apply vec_eq_zero_of_dot_re_eq_zero
      rw [hr_dot i i]; simp [hvi0]
    simp [hi, hri0]

/-! ## Section 4: `2 × 2` PPT Positivity of `X = I - a P + b P_Z` (`PROOF_v149 §2`) -/

/-- Helper: `2 × 2` test matrix `X = I - (1 - t²) P + (2 t + t² - 1) |Z⟩⟨Z|` is PPT for `t ∈ [√2 - 1, 1]`. -/
private lemma ppt_2x2_X_isPPT {t : ℝ} (htlo : Real.sqrt 2 - 1 ≤ t) (hthi : t ≤ 1)
    {Z : Fin 2 × Fin 2 → ℂ} (hZ : (star Z ⬝ᵥ Z).re = 1)
    {P : State 2 2} (hPh : P.IsHermitian) (hPid : P * P = P) (hPtr : P.trace = 2) :
    IsPPT ((1 : State 2 2) - ((1 - t ^ 2 : ℝ) : ℂ) • P +
      ((2 * t + t ^ 2 - 1 : ℝ) : ℂ) • vecMulVec Z (star Z)) := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ht_pos : 0 < t := by linarith only [htlo, hs2_gt1]
  have ha_nn : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht_pos, hthi]
  have hb_nn : 0 ≤ 2 * t + t ^ 2 - 1 := by
    have h1 : (Real.sqrt 2 - 1) ^ 2 ≤ t ^ 2 := by nlinarith only [htlo, hs2_gt1]
    nlinarith only [h1, hs2, htlo]
  let a : ℝ := 1 - t ^ 2
  let b : ℝ := 2 * t + t ^ 2 - 1
  let PZ : State 2 2 := vecMulVec Z (star Z)
  let X : State 2 2 := (1 : State 2 2) - (a : ℂ) • P + (b : ℂ) • PZ
  have h1mP_psd : (1 - P).PosSemidef := posSemidef_of_herm_idem (isHermitian_one.sub hPh) (by simp [sub_mul, mul_sub, hPid])
  have hX_decomp : X = ((t ^ 2 : ℝ) : ℂ) • (1 : State 2 2) + (a : ℂ) • (1 - P) + (b : ℂ) • PZ := by
    dsimp only [X, a]; ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  have hX_psd : X.PosSemidef := by
    rw [hX_decomp]
    exact ((PosSemidef.one.smul (by exact_mod_cast sq_nonneg t)).add
      (h1mP_psd.smul (by exact_mod_cast ha_nn))).add
      ((posSemidef_vecMulVec_self_star Z).smul (by exact_mod_cast hb_nn))
  have hXh : (partialTranspose X).IsHermitian := by
    ext p q; rw [conjTranspose_apply]
    have h := congrFun (congrFun hX_psd.isHermitian.eq (p.1, q.2)) (q.1, p.2)
    simpa [partialTranspose, conjTranspose_apply] using h
  unfold IsPPT; change (partialTranspose X).PosSemidef
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hXh, fun x => ?_⟩
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · by_cases hx0 : (star x ⬝ᵥ x).re = 0
    · rw [vec_eq_zero_of_dot_re_eq_zero hx0, mulVec_zero, dotProduct_zero, Complex.zero_re]
    · have hx_pos : 0 < (star x ⬝ᵥ x).re := lt_of_le_of_ne (norm_sq_re_nonneg x) (Ne.symm hx0)
      let x1 : Fin 2 × Fin 2 → ℂ := (((Real.sqrt (star x ⬝ᵥ x).re)⁻¹ : ℝ) : ℂ) • x
      have hx1_n : (star x1 ⬝ᵥ x1).re = 1 := by
        dsimp only [x1]
        rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt hx_pos.le, Complex.re_ofReal_mul, inv_mul_cancel₀ hx_pos.ne']
      suffices hunit : 0 ≤ (star x1 ⬝ᵥ partialTranspose X *ᵥ x1).re by
        dsimp only [x1] at hunit
        rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt hx_pos.le, Complex.re_ofReal_mul] at hunit
        have := mul_nonneg hx_pos.le hunit
        rwa [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul] at this
      obtain ⟨UA, UB, v, k, hUAu, hUBu, hv_anti, hv_nn, hv_sum, _hk_le, hk_iff, hx_sch⟩ :=
        schmidt_decomp_unitary le_rfl hx1_n
      let α : ℝ := Real.sqrt (v 0)
      let β : ℝ := Real.sqrt (v 1)
      have hα0 : 0 ≤ α := Real.sqrt_nonneg _
      have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
      have hβα : β ≤ α := Real.sqrt_le_sqrt (hv_anti (by decide : (0 : Fin 2) ≤ 1))
      have hUAh_UA : UAᴴ * UA = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hUAu
      have hUBh_UB : UBᴴ * UB = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hUBu
      have hUA_UAh : UA * UAᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hUAu
      have hUB_UBh : UB * UBᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hUBu
      let M : State 2 2 := partialTranspose (vecMulVec x1 (star x1))
      have hpt_duality : (star x1 ⬝ᵥ partialTranspose X *ᵥ x1).re = (X * M).trace.re := by
        have h1 : star x1 ⬝ᵥ partialTranspose X *ᵥ x1 = (X * M).trace := by
          have hL : star x1 ⬝ᵥ partialTranspose X *ᵥ x1 =
              ∑ i : Fin 2, ∑ j : Fin 2, ∑ r : Fin 2, ∑ s : Fin 2,
                X (i, s) (r, j) * x1 (r, s) * star (x1 (i, j)) := by
            simp only [dotProduct, mulVec, partialTranspose, Pi.star_apply, Fintype.sum_prod_type, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
          have hR : (X * M).trace =
              ∑ i : Fin 2, ∑ s : Fin 2, ∑ r : Fin 2, ∑ j : Fin 2,
                X (i, s) (r, j) * x1 (r, s) * star (x1 (i, j)) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, M, partialTranspose, vecMulVec_apply,
              Pi.star_apply, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ =>
              Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => by ring
          rw [hL, hR]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]; conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
        exact congrArg Complex.re h1
      let UB_conj : Sq 2 := fun r s => star (UB r s)
      have hUBch_UBc : UB_conjᴴ * UB_conj = 1 := by
        ext r s; rw [Matrix.mul_apply, Matrix.one_apply]
        have h := congrArg star (congrFun (congrFun hUBh_UB r) s)
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, star_sum, star_mul,
          star_star, apply_ite star, star_one, star_zero] at h
        refine (Finset.sum_congr rfl fun x _ => ?_).trans h
        rw [Matrix.conjTranspose_apply]; simp [UB_conj, mul_comm]
      let Vloc : State 2 2 := UA ⊗ₖ UB_conj
      have hVloch_Vloc : Vlocᴴ * Vloc = 1 := by
        dsimp only [Vloc]
        rw [conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUAh_UA, hUBch_UBc, one_kronecker_one]
      have hVloc_Vloch : Vloc * Vlocᴴ = 1 := mul_conjTranspose_eq_one_any hVloch_Vloc
      let x0 : Fin 2 × Fin 2 → ℂ := (UA ⊗ₖ UB)ᴴ *ᵥ x1
      have hx0_vals : x0 (0, 0) = (α : ℂ) ∧ x0 (0, 1) = 0 ∧ x0 (1, 0) = 0 ∧ x0 (1, 1) = (β : ℂ) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h := hx_sch 0 0; dsimp only [x0]; rw [h]
          by_cases h0 : (0 : ℕ) < k
          · simp [h0, α]
          · have hv0 : v 0 = 0 := le_antisymm (not_lt.mp fun hp => h0 ((hk_iff 0).mp hp)) (hv_nn 0)
            simp [h0, α, hv0]
        · have h := hx_sch 0 1; dsimp only [x0]; rw [h]; simp
        · have h := hx_sch 1 0; dsimp only [x0]; rw [h]; simp
        · have h := hx_sch 1 1; dsimp only [x0]; rw [h]
          by_cases h1 : (1 : ℕ) < k
          · simp [h1, β]
          · have hv1 : v 1 = 0 := le_antisymm (not_lt.mp fun hp => h1 ((hk_iff 1).mp hp)) (hv_nn 1)
            simp [h1, β, hv1]
      have hx1_eq : x1 = (UA ⊗ₖ UB) *ᵥ x0 := by
        dsimp only [x0]
        rw [mulVec_mulVec, conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
          hUA_UAh, hUB_UBh, one_kronecker_one, one_mulVec]
      let s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      have hs2_sq : s2 * s2 = (1 / 2 : ℂ) := by
        dsimp only [s2]; rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hs2_star : star s2 = s2 := by dsimp only [s2]; rw [Complex.star_def, Complex.conj_ofReal]
      let f0 : Fin 2 × Fin 2 → ℂ := Pi.single (0, 0) 1
      let f1 : Fin 2 × Fin 2 → ℂ := Pi.single (1, 1) 1
      let f2 : Fin 2 × Fin 2 → ℂ := s2 • Pi.single (0, 1) 1 + s2 • Pi.single (1, 0) 1
      let f3 : Fin 2 × Fin 2 → ℂ := s2 • Pi.single (0, 1) 1 - s2 • Pi.single (1, 0) 1
      let M0 : State 2 2 := partialTranspose (vecMulVec x0 (star x0))
      have hM0_decomp : M0 = ((α ^ 2 : ℝ) : ℂ) • vecMulVec f0 (star f0) +
          ((β ^ 2 : ℝ) : ℂ) • vecMulVec f1 (star f1) +
          ((α * β : ℝ) : ℂ) • vecMulVec f2 (star f2) +
          ((-(α * β) : ℝ) : ℂ) • vecMulVec f3 (star f3) := by
        ext ⟨i1, j1⟩ ⟨i2, j2⟩
        fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;>
          simp [M0, partialTranspose, vecMulVec_apply, f0, f1, f2, f3, hx0_vals.1, hx0_vals.2.1,
            hx0_vals.2.2.1, hx0_vals.2.2.2, hs2_star, hs2_sq] <;>
          ring
      have hM_conj : M = Vloc * M0 * Vlocᴴ := by
        have hvv : vecMulVec x1 (star x1) = (UA ⊗ₖ UB) * vecMulVec x0 (star x0) * (UA ⊗ₖ UB)ᴴ := by
          rw [hx1_eq]; ext p q
          simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Pi.star_apply,
            conjTranspose_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
        ext ⟨i1, j1⟩ ⟨i2, j2⟩
        simp only [M, M0, hvv, partialTranspose, Matrix.mul_apply, Fintype.sum_prod_type,
          Matrix.conjTranspose_apply, vecMulVec_apply, Pi.star_apply]
        simp only [Vloc, kroneckerMap_apply, Fin.sum_univ_two]
        simp only [UB_conj, star_mul, star_star]
        ring
      let u0 := Vloc *ᵥ f0; let u1 := Vloc *ᵥ f1; let u2 := Vloc *ᵥ f2; let u3 := Vloc *ᵥ f3
      have hvv_u (f : Fin 2 × Fin 2 → ℂ) : Vloc * vecMulVec f (star f) * Vlocᴴ = vecMulVec (Vloc *ᵥ f) (star (Vloc *ᵥ f)) := by
        ext p q
        simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Pi.star_apply,
          conjTranspose_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      have hM_spec : M = ((α ^ 2 : ℝ) : ℂ) • vecMulVec u0 (star u0) +
          ((β ^ 2 : ℝ) : ℂ) • vecMulVec u1 (star u1) +
          ((α * β : ℝ) : ℂ) • vecMulVec u2 (star u2) +
          ((-(α * β) : ℝ) : ℂ) • vecMulVec u3 (star u3) := by
        rw [hM_conj, hM0_decomp]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hvv_u]; rfl
      have hVdot (p q : Fin 2 × Fin 2 → ℂ) : star (Vloc *ᵥ p) ⬝ᵥ (Vloc *ᵥ q) = star p ⬝ᵥ q := by
        rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hVloch_Vloc, one_mulVec]
      have hf_onb : (star f0 ⬝ᵥ f0 = 1) ∧ (star f1 ⬝ᵥ f1 = 1) ∧ (star f2 ⬝ᵥ f2 = 1) ∧ (star f3 ⬝ᵥ f3 = 1) := by
        refine ⟨by simp [f0, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two],
          by simp [f1, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two], ?_, ?_⟩
        · simp [f2, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hs2_star]
          linear_combination 2 * hs2_sq
        · simp [f3, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hs2_star]
          linear_combination 2 * hs2_sq
      have hI_onb : vecMulVec u0 (star u0) + vecMulVec u1 (star u1) +
          vecMulVec u2 (star u2) + vecMulVec u3 (star u3) = (1 : State 2 2) := by
        have hf_sum : vecMulVec f0 (star f0) + vecMulVec f1 (star f1) +
            vecMulVec f2 (star f2) + vecMulVec f3 (star f3) = (1 : State 2 2) := by
          ext ⟨i1, j1⟩ ⟨i2, j2⟩
          fin_cases i1 <;> fin_cases j1 <;> fin_cases i2 <;> fin_cases j2 <;>
            simp [vecMulVec_apply, f0, f1, f2, f3, hs2_star, hs2_sq] <;>
            norm_num
        calc vecMulVec u0 (star u0) + vecMulVec u1 (star u1) + vecMulVec u2 (star u2) + vecMulVec u3 (star u3)
            = Vloc * (vecMulVec f0 (star f0) + vecMulVec f1 (star f1) +
                vecMulVec f2 (star f2) + vecMulVec f3 (star f3)) * Vlocᴴ := by
              simp only [Matrix.mul_add, Matrix.add_mul, hvv_u]; rfl
          _ = 1 := by rw [hf_sum, Matrix.mul_one, hVloc_Vloch]
      rw [hpt_duality, hX_decomp, add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.one_mul, trace_add, trace_add, trace_smul, trace_smul, trace_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.add_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      have htr_M : M.trace.re = α ^ 2 + β ^ 2 := by
        rw [hM_spec]
        simp only [trace_add, trace_smul, trace_vecMulVec, smul_eq_mul, dotProduct_comm u0,
          dotProduct_comm u1, dotProduct_comm u2, dotProduct_comm u3, Complex.add_re]
        dsimp only [u0, u1, u2, u3]
        rw [hVdot, hVdot, hVdot, hVdot, hf_onb.1, hf_onb.2.1, hf_onb.2.2.1, hf_onb.2.2.2]
        simp only [mul_one, Complex.ofReal_re]; ring
      have htr_1mP_M : ((1 - P) * M).trace.re ≥ β ^ 2 - α * β := by
        let p0 := (star u0 ⬝ᵥ (1 - P) *ᵥ u0).re
        let p1 := (star u1 ⬝ᵥ (1 - P) *ᵥ u1).re
        let p2 := (star u2 ⬝ᵥ (1 - P) *ᵥ u2).re
        let p3 := (star u3 ⬝ᵥ (1 - P) *ᵥ u3).re
        have hp_nn (u : Fin 2 × Fin 2 → ℂ) : 0 ≤ (star u ⬝ᵥ (1 - P) *ᵥ u).re :=
          (Complex.nonneg_iff.mp (h1mP_psd.dotProduct_mulVec_nonneg u)).1
        have hP_psd : P.PosSemidef := posSemidef_of_herm_idem hPh hPid
        have hp_le1 (u : Fin 2 × Fin 2 → ℂ) (hu : star u ⬝ᵥ u = 1) : (star u ⬝ᵥ (1 - P) *ᵥ u).re ≤ 1 := by
          have hnn := (Complex.nonneg_iff.mp (hP_psd.dotProduct_mulVec_nonneg u)).1
          rw [Matrix.sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re, hu, Complex.one_re]; linarith only [hnn]
        have hp0_b : 0 ≤ p0 ∧ p0 ≤ 1 := ⟨hp_nn u0, hp_le1 u0 (by dsimp only [u0]; rw [hVdot, hf_onb.1])⟩
        have hp1_b : 0 ≤ p1 ∧ p1 ≤ 1 := ⟨hp_nn u1, hp_le1 u1 (by dsimp only [u1]; rw [hVdot, hf_onb.2.1])⟩
        have hp2_b : 0 ≤ p2 ∧ p2 ≤ 1 := ⟨hp_nn u2, hp_le1 u2 (by dsimp only [u2]; rw [hVdot, hf_onb.2.2.1])⟩
        have hp3_b : 0 ≤ p3 ∧ p3 ≤ 1 := ⟨hp_nn u3, hp_le1 u3 (by dsimp only [u3]; rw [hVdot, hf_onb.2.2.2])⟩
        have hpsum : p0 + p1 + p2 + p3 = 2 := by
          have h1 : ((1 - P) * (vecMulVec u0 (star u0) + vecMulVec u1 (star u1) +
              vecMulVec u2 (star u2) + vecMulVec u3 (star u3))).trace.re = 2 := by
            rw [hI_onb, Matrix.mul_one, trace_sub, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin,
              hPtr, Complex.sub_re]; norm_num
          rw [mul_add, mul_add, mul_add, trace_add, trace_add, trace_add,
            mul_vecMulVec, mul_vecMulVec, mul_vecMulVec, mul_vecMulVec,
            trace_vecMulVec, trace_vecMulVec, trace_vecMulVec, trace_vecMulVec,
            dotProduct_comm ((1 - P) *ᵥ u0), dotProduct_comm ((1 - P) *ᵥ u1),
            dotProduct_comm ((1 - P) *ᵥ u2), dotProduct_comm ((1 - P) *ᵥ u3),
            Complex.add_re, Complex.add_re, Complex.add_re] at h1
          exact h1
        have hval : ((1 - P) * M).trace.re = α ^ 2 * p0 + β ^ 2 * p1 + α * β * p2 - α * β * p3 := by
          rw [hM_spec]
          simp only [mul_add, Matrix.mul_smul, trace_add, trace_smul, mul_vecMulVec, trace_vecMulVec,
            smul_eq_mul, dotProduct_comm ((1 - P) *ᵥ u0), dotProduct_comm ((1 - P) *ᵥ u1),
            dotProduct_comm ((1 - P) *ᵥ u2), dotProduct_comm ((1 - P) *ᵥ u3),
            Complex.add_re, Complex.re_ofReal_mul]
          dsimp only [p0, p1, p2, p3]; ring
        rw [hval]
        have hα2_ge : β ^ 2 ≤ α ^ 2 := by nlinarith only [hα0, hβ0, hβα]
        have hαβ_ge : β ^ 2 ≤ α * β := by nlinarith only [hα0, hβ0, hβα]
        nlinarith only [mul_le_mul_of_nonneg_right hα2_ge hp0_b.1, mul_le_mul_of_nonneg_right hαβ_ge hp2_b.1,
          mul_le_mul_of_nonneg_left hp3_b.2 (show 0 ≤ β ^ 2 + α * β by nlinarith only [mul_nonneg hα0 hβ0, sq_nonneg β]),
          hpsum]
      have htr_PZ_M : (PZ * M).trace.re ≥ -(α * β) := by
        let q0 := (star u0 ⬝ᵥ PZ *ᵥ u0).re
        let q1 := (star u1 ⬝ᵥ PZ *ᵥ u1).re
        let q2 := (star u2 ⬝ᵥ PZ *ᵥ u2).re
        let q3 := (star u3 ⬝ᵥ PZ *ᵥ u3).re
        have hq_nn (u : Fin 2 × Fin 2 → ℂ) : 0 ≤ (star u ⬝ᵥ PZ *ᵥ u).re :=
          (Complex.nonneg_iff.mp ((posSemidef_vecMulVec_self_star Z).dotProduct_mulVec_nonneg u)).1
        have hqsum : q0 + q1 + q2 + q3 = 1 := by
          have h1 : (PZ * (vecMulVec u0 (star u0) + vecMulVec u1 (star u1) +
              vecMulVec u2 (star u2) + vecMulVec u3 (star u3))).trace.re = 1 := by
            rw [hI_onb, Matrix.mul_one]; dsimp only [PZ]; rw [trace_vecMulVec, dotProduct_comm, hZ]
          rw [mul_add, mul_add, mul_add, trace_add, trace_add, trace_add,
            mul_vecMulVec, mul_vecMulVec, mul_vecMulVec, mul_vecMulVec,
            trace_vecMulVec, trace_vecMulVec, trace_vecMulVec, trace_vecMulVec,
            dotProduct_comm (PZ *ᵥ u0), dotProduct_comm (PZ *ᵥ u1),
            dotProduct_comm (PZ *ᵥ u2), dotProduct_comm (PZ *ᵥ u3),
            Complex.add_re, Complex.add_re, Complex.add_re] at h1
          exact h1
        have hval : (PZ * M).trace.re = α ^ 2 * q0 + β ^ 2 * q1 + α * β * q2 - α * β * q3 := by
          rw [hM_spec]
          simp only [mul_add, Matrix.mul_smul, trace_add, trace_smul, mul_vecMulVec, trace_vecMulVec,
            smul_eq_mul, dotProduct_comm (PZ *ᵥ u0), dotProduct_comm (PZ *ᵥ u1),
            dotProduct_comm (PZ *ᵥ u2), dotProduct_comm (PZ *ᵥ u3),
            Complex.add_re, Complex.re_ofReal_mul]
          dsimp only [q0, q1, q2, q3]; ring
        rw [hval]
        have hnn0 : 0 ≤ (α ^ 2 + α * β) * q0 := mul_nonneg (by nlinarith only [mul_nonneg hα0 hβ0, sq_nonneg α]) (hq_nn u0)
        have hnn1 : 0 ≤ (β ^ 2 + α * β) * q1 := mul_nonneg (by nlinarith only [mul_nonneg hα0 hβ0, sq_nonneg β]) (hq_nn u1)
        have hnn2 : 0 ≤ (2 * α * β) * q2 := mul_nonneg (by nlinarith only [mul_nonneg hα0 hβ0]) (hq_nn u2)
        linarith only [hnn0, hnn1, hnn2, congrArg (fun s => α * β * s) hqsum]
      rw [htr_M]; dsimp only [a, b]
      have h1 : (1 - t ^ 2) * (β ^ 2 - α * β) ≤ (1 - t ^ 2) * ((1 - P) * M).trace.re :=
        mul_le_mul_of_nonneg_left htr_1mP_M ha_nn
      have h2 : (2 * t + t ^ 2 - 1) * (-(α * β)) ≤ (2 * t + t ^ 2 - 1) * (PZ * M).trace.re :=
        mul_le_mul_of_nonneg_left htr_PZ_M hb_nn
      have hsq : 0 ≤ (α * t - β) ^ 2 := sq_nonneg _
      nlinarith only [h1, h2, hsq]
  · have hst := congrArg Complex.im (herm_dot_comm_any hXh x x)
    simp only [Complex.star_def, Complex.conj_im] at hst; linarith only [hst]

/-- For every `t ∈ [√2 - 1, 1]`, any BP `W : State 2 2`, any unit `Z : Fin 2 × Fin 2 → ℂ`,
and any rank-2 orthogonal projector `P` with `P *ᵥ Z = 0`, the test matrix
`X = I - (1 - t²) P + (2 t + t² - 1) |Z⟩⟨Z|` satisfies `0 ≤ Re Tr(W X)` (via `2 × 2` PPT + `ppt_two_three`). -/
theorem ppt_2x2_X_cost_nonneg {W : State 2 2} (hW : IsProductPositive W)
    {t : ℝ} (htlo : Real.sqrt 2 - 1 ≤ t) (hthi : t ≤ 1)
    {Z : Fin 2 × Fin 2 → ℂ} (hZ : (star Z ⬝ᵥ Z).re = 1)
    {P : State 2 2} (hPh : P.IsHermitian) (hPid : P * P = P) (hPtr : P.trace = 2)
    (_hPZ : P *ᵥ Z = 0) :
    0 ≤ (W * ((1 : State 2 2) - ((1 - t ^ 2 : ℝ) : ℂ) • P +
      ((2 * t + t ^ 2 - 1 : ℝ) : ℂ) • vecMulVec Z (star Z))).trace.re := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ht_pos : 0 < t := by linarith only [htlo, hs2_gt1]
  have ha_nn : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht_pos, hthi]
  have hb_nn : 0 ≤ 2 * t + t ^ 2 - 1 := by
    have h1 : (Real.sqrt 2 - 1) ^ 2 ≤ t ^ 2 := by nlinarith only [htlo, hs2_gt1]
    nlinarith only [h1, hs2, htlo]
  let a : ℝ := 1 - t ^ 2
  let b : ℝ := 2 * t + t ^ 2 - 1
  let PZ : State 2 2 := vecMulVec Z (star Z)
  let X : State 2 2 := (1 : State 2 2) - (a : ℂ) • P + (b : ℂ) • PZ
  have h1mP_psd : (1 - P).PosSemidef := posSemidef_of_herm_idem (isHermitian_one.sub hPh) (by simp [sub_mul, mul_sub, hPid])
  have hX_decomp : X = ((t ^ 2 : ℝ) : ℂ) • (1 : State 2 2) + (a : ℂ) • (1 - P) + (b : ℂ) • PZ := by
    dsimp only [X, a]; ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
  have hX_psd : X.PosSemidef := by
    rw [hX_decomp]
    exact ((PosSemidef.one.smul (by exact_mod_cast sq_nonneg t)).add
      (h1mP_psd.smul (by exact_mod_cast ha_nn))).add
      ((posSemidef_vecMulVec_self_star Z).smul (by exact_mod_cast hb_nn))
  have hX_ppt : IsPPT X := ppt_2x2_X_isPPT htlo hthi hZ hPh hPid hPtr
  -- Step 2: Embed `X / Tr X` into `2 × 3`, apply `ppt_two_three`, and pair with padded `W`!
  have hXtr_pos : 0 < X.trace.re := by
    have htr : X.trace.re = 2 + 2 * t ^ 2 + b := by
      dsimp only [X, a, b, PZ]
      rw [trace_add, trace_sub, trace_smul, trace_smul, Matrix.trace_one, Fintype.card_prod,
        Fintype.card_fin, hPtr, trace_vecMulVec, dotProduct_comm]
      simp only [smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, hZ]
      norm_num; ring
    rw [htr]; nlinarith [sq_nonneg t, hb_nn]
  let Xn : State 2 2 := ((X.trace.re⁻¹ : ℝ) : ℂ) • X
  let emb3 (p : Fin 2 × Fin 3) : Option (Fin 2 × Fin 2) :=
    if h : p.2.val < 2 then some (p.1, ⟨p.2.val, h⟩) else none
  let X3 : State 2 3 := fun p q =>
    match emb3 p, emb3 q with
    | some p', some q' => Xn p' q'
    | _, _ => 0
  let W3 : State 2 3 := fun p q =>
    match emb3 p, emb3 q with
    | some p', some q' => W p' q'
    | _, _ => 0
  have hX3_dm : IsDensityMatrix X3 := by
    constructor
    · rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext p q; rw [conjTranspose_apply]; dsimp only [X3]
        cases hp : emb3 p <;> cases hq : emb3 q
        · simp
        · simp
        · simp
        · simp only [← conjTranspose_apply]
          have hXn_h : Xn.IsHermitian := by
            dsimp only [Xn]; rw [IsHermitian, conjTranspose_smul, hX_psd.isHermitian.eq,
              Complex.star_def, Complex.conj_ofReal]
          exact congrFun (congrFun hXn_h.eq _) _
      · let v2 : Fin 2 × Fin 2 → ℂ := fun p => v (p.1, ⟨p.2.val, by omega⟩)
        have hq_eq : star v ⬝ᵥ X3 *ᵥ v = star v2 ⬝ᵥ Xn *ᵥ v2 := by
          simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
            X3, emb3, v2, Pi.star_apply]
          simp
        rw [hq_eq]
        exact (hX_psd.smul (by exact_mod_cast (inv_pos.mpr hXtr_pos).le)).dotProduct_mulVec_nonneg v2
    · have htr_eq : X3.trace = Xn.trace := by
        simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_three,
          Fin.sum_univ_two, X3, emb3]
        simp
      rw [htr_eq]; dsimp only [Xn]
      rw [trace_smul, smul_eq_mul]
      have hX_im : X.trace.im = 0 := by
        have h := congrArg Complex.im (congrArg Matrix.trace hX_psd.isHermitian.eq)
        rw [trace_conjTranspose, Complex.star_def, Complex.conj_im] at h; linarith
      have hX_eq : X.trace = (X.trace.re : ℂ) := Complex.ext rfl (by simp [hX_im])
      calc (((X.trace.re⁻¹ : ℝ) : ℂ) * X.trace)
          = ((X.trace.re⁻¹ : ℝ) : ℂ) * (X.trace.re : ℂ) := by conv_lhs => arg 2; rw [hX_eq]
        _ = 1 := by rw [← Complex.ofReal_mul, inv_mul_cancel₀ hXtr_pos.ne', Complex.ofReal_one]
  have hX3_ppt : IsPPT X3 := by
    unfold IsPPT
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext p q; rw [conjTranspose_apply]; dsimp only [partialTranspose, X3]
      cases h1 : emb3 (q.1, p.2) <;> cases h2 : emb3 (p.1, q.2)
      · simp
      · simp
      · simp
      · rename_i a1 a2
        simp only [← conjTranspose_apply]
        have hXn_h : Xn.IsHermitian := by
          dsimp only [Xn]; rw [IsHermitian, conjTranspose_smul, hX_psd.isHermitian.eq,
            Complex.star_def, Complex.conj_ofReal]
        exact congrFun (congrFun hXn_h.eq a2) a1
    · let v2 : Fin 2 × Fin 2 → ℂ := fun p => v (p.1, ⟨p.2.val, by omega⟩)
      have hq_eq : star v ⬝ᵥ partialTranspose X3 *ᵥ v = star v2 ⬝ᵥ partialTranspose Xn *ᵥ v2 := by
        simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
          partialTranspose, X3, emb3, v2, Pi.star_apply]
        simp
      rw [hq_eq]
      have hpt_Xn : partialTranspose Xn = ((X.trace.re⁻¹ : ℝ) : ℂ) • partialTranspose X := by
        ext p q; simp [Xn, partialTranspose]
      rw [hpt_Xn]
      exact (hX_ppt.smul (by exact_mod_cast (inv_pos.mpr hXtr_pos).le)).dotProduct_mulVec_nonneg v2
  have hX3_sep : IsSeparable X3 := ppt_two_three X3 hX3_dm hX3_ppt
  have hW3_bp : IsProductPositive W3 := by
    refine ⟨?_, fun a b => ?_⟩
    · ext p q; rw [conjTranspose_apply]; dsimp only [W3]
      cases hp : emb3 p <;> cases hq : emb3 q
      · simp
      · simp
      · simp
      · exact congrFun (congrFun hW.1.eq _) _
    · let b2 : Fin 2 → ℂ := fun j => b ⟨j.val, by omega⟩
      have hq : (star (fun p : Fin 2 × Fin 3 => a p.1 * b p.2) ⬝ᵥ W3 *ᵥ
          fun p : Fin 2 × Fin 3 => a p.1 * b p.2) =
          star (fun p : Fin 2 × Fin 2 => a p.1 * b2 p.2) ⬝ᵥ W *ᵥ
          fun p : Fin 2 × Fin 2 => a p.1 * b2 p.2 := by
        simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two,
          W3, emb3, b2, Pi.star_apply]
        simp
      rw [hq]; exact hW.2 a b2
  have hW3X3_nn : 0 ≤ (W3 * X3).trace.re := by
    obtain ⟨m, p, ρA, ρB, hp_nn, _hp_sum, hρA_dm, hρB_dm, hX3_eq⟩ := hX3_sep
    rw [hX3_eq, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    refine mul_nonneg (hp_nn k) ?_
    obtain ⟨rA, vA, hvA⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (hρA_dm k).1
    obtain ⟨rB, vB, hvB⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (hρB_dm k).1
    have hkron_sum : (∑ i : Fin rA, vecMulVec (vA i) (star (vA i))) ⊗ₖ
        (∑ j : Fin rB, vecMulVec (vB j) (star (vB j))) =
        ∑ i : Fin rA, ∑ j : Fin rB, vecMulVec (vA i) (star (vA i)) ⊗ₖ vecMulVec (vB j) (star (vB j)) := by
      ext p q; simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hvA, hvB, hkron_sum, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    have hkron : vecMulVec (vA i) (star (vA i)) ⊗ₖ vecMulVec (vB j) (star (vB j)) =
        vecMulVec (fun p : Fin 2 × Fin 3 => vA i p.1 * vB j p.2)
          (star fun p : Fin 2 × Fin 3 => vA i p.1 * vB j p.2) := by
      ext p q; simp [kroneckerMap_apply, vecMulVec_apply, star_mul]; ring
    rw [hkron, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    exact hW3_bp.2 (vA i) (vB j)
  have htr_eq : (W3 * X3).trace.re = X.trace.re⁻¹ * (W * X).trace.re := by
    have h1 : (W3 * X3).trace = (W * Xn).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [W3, X3, emb3, Fin.sum_univ_three, Fin.sum_univ_two]
      simp
    rw [h1]; dsimp only [Xn]
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [htr_eq] at hW3X3_nn
  have := mul_nonneg hXtr_pos.le hW3X3_nn
  rwa [← mul_assoc, mul_inv_cancel₀ hXtr_pos.ne', one_mul] at this

/-! ## Section 5: Ky Fan Rank-2 Tail Bound on `H = Z'^⊥` (`PROOF_v149 §2`) -/

/-- Existence of a unit vector orthogonal to 1 or 2 vectors in `ℂ^ι` when `Fintype.card ι ≥ 3`. -/
lemma exists_unit_orth_one {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 2 ≤ Fintype.card ι)
    (a : ι → ℂ) : ∃ u : ι → ℂ, (star u ⬝ᵥ u).re = 1 ∧ star a ⬝ᵥ u = 0 := by
  have hne1 : (Finset.univ : Finset ι).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨i1, _⟩ := hne1
  have hne2 : (Finset.univ.erase i1 : Finset ι).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (mem_univ i1), Finset.card_univ]; omega
  obtain ⟨i2, hi2⟩ := hne2
  have h12 : i1 ≠ i2 := (Finset.mem_erase.mp hi2).1.symm
  let e1 : ι → ℂ := Pi.single i1 1
  let e2 : ι → ℂ := Pi.single i2 1
  let c1 : ℂ := star a ⬝ᵥ e1
  let c2 : ℂ := star a ⬝ᵥ e2
  obtain ⟨w, hwnz, hworth⟩ : ∃ w : ι → ℂ, w ≠ 0 ∧ star a ⬝ᵥ w = 0 := by
    by_cases h0 : c1 = 0 ∧ c2 = 0
    · refine ⟨e1, fun h => by have := congrFun h i1; simp [e1] at this, h0.1⟩
    · push Not at h0
      refine ⟨c2 • e1 - c1 • e2, ?_, ?_⟩
      · intro hw0
        have h1 := congrFun hw0 i1; have h2 := congrFun hw0 i2
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, e1, e2, Pi.single_apply,
          ↓reduceIte, h12, h12.symm, smul_eq_mul, mul_one, mul_zero, sub_zero, zero_sub,
          neg_eq_zero] at h1 h2
        exact h0 h2 h1
      · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        change c2 * c1 - c1 * c2 = 0; ring
  have hpos : 0 < (star w ⬝ᵥ w).re :=
    lt_of_le_of_ne (norm_sq_re_nonneg w) fun h => hwnz (vec_eq_zero_of_dot_re_eq_zero h.symm)
  let u := (((Real.sqrt (star w ⬝ᵥ w).re)⁻¹ : ℝ) : ℂ) • w
  refine ⟨u, ?_, ?_⟩
  · dsimp only [u]
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hpos.le, Complex.re_ofReal_mul, inv_mul_cancel₀ hpos.ne']
  · dsimp only [u]; rw [dotProduct_smul, hworth, smul_zero]

/-- Clean determinant-free construction of a nonzero vector in `ker(⟨a, ·⟩) ∩ ker(⟨b, ·⟩)` on 3 basis vectors. -/
private lemma exists_nonzero_orth_two {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 3 ≤ Fintype.card ι)
    (a b : ι → ℂ) : ∃ w : ι → ℂ, w ≠ 0 ∧ star a ⬝ᵥ w = 0 ∧ star b ⬝ᵥ w = 0 := by
  have hne1 : (Finset.univ : Finset ι).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨i1, _⟩ := hne1
  have hne2 : (Finset.univ.erase i1 : Finset ι).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (mem_univ i1), Finset.card_univ]; omega
  obtain ⟨i2, hi2⟩ := hne2
  have hne3 : ((Finset.univ.erase i1).erase i2 : Finset ι).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi2, Finset.card_erase_of_mem (mem_univ i1),
      Finset.card_univ]; omega
  obtain ⟨i3, hi3⟩ := hne3
  have h21 : i2 ≠ i1 := (Finset.mem_erase.mp hi2).1
  have h32 : i3 ≠ i2 := (Finset.mem_erase.mp hi3).1
  have h31 : i3 ≠ i1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi3)).1
  let e1 : ι → ℂ := Pi.single i1 1
  let e2 : ι → ℂ := Pi.single i2 1
  let e3 : ι → ℂ := Pi.single i3 1
  let a1 : ℂ := star a ⬝ᵥ e1; let a2 : ℂ := star a ⬝ᵥ e2; let a3 : ℂ := star a ⬝ᵥ e3
  let b1 : ℂ := star b ⬝ᵥ e1; let b2 : ℂ := star b ⬝ᵥ e2; let b3 : ℂ := star b ⬝ᵥ e3
  -- Cross product `(a1, a2, a3) × (b1, b2, b3)`!
  let x1 : ℂ := a2 * b3 - a3 * b2
  let x2 : ℂ := a3 * b1 - a1 * b3
  let x3 : ℂ := a1 * b2 - a2 * b1
  by_cases hcross : x1 = 0 ∧ x2 = 0 ∧ x3 = 0
  · -- Then `(a1,a2,a3)` and `(b1,b2,b3)` are linearly dependent on `{i1,i2,i3}`: pick a nonzero vector orthogonal to both!
    by_cases ha : a1 = 0 ∧ a2 = 0 ∧ a3 = 0
    · by_cases hb : b1 = 0 ∧ b2 = 0
      · exact ⟨e1, fun h => by have := congrFun h i1; simp [e1] at this, ha.1, hb.1⟩
      · push Not at hb
        refine ⟨b2 • e1 - b1 • e2, ?_, ?_, ?_⟩
        · intro h
          have h1 := congrFun h i1; have h2 := congrFun h i2
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, e1, e2, Pi.single_apply,
            ↓reduceIte, h21, h21.symm, smul_eq_mul, mul_one, mul_zero, sub_zero, zero_sub,
            neg_eq_zero] at h1 h2
          exact hb h2 h1
        · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          change b2 * a1 - b1 * a2 = 0; rw [ha.1, ha.2.1]; ring
        · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          change b2 * b1 - b1 * b2 = 0; ring
    · -- Some `a_r ≠ 0`: every `w ∈ span{e1,e2,e3}` with `a · w = 0` also has `b · w = 0` (since cross = 0)!
      by_cases ha1 : a1 ≠ 0
      · refine ⟨a2 • e1 - a1 • e2, ?_, ?_, ?_⟩
        · intro h
          have h2 := congrFun h i2
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, e1, e2, Pi.single_apply,
            ↓reduceIte, h21, smul_eq_mul, mul_one, mul_zero, zero_sub, neg_eq_zero] at h2
          exact ha1 h2
        · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          change a2 * a1 - a1 * a2 = 0; ring
        · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          change a2 * b1 - a1 * b2 = 0; linear_combination -hcross.2.2
      · push Not at ha1
        by_cases ha2 : a2 ≠ 0
        · refine ⟨a3 • e2 - a2 • e3, ?_, ?_, ?_⟩
          · intro h
            have h3 := congrFun h i3
            simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, e2, e3, Pi.single_apply,
              ↓reduceIte, h32, smul_eq_mul, mul_one, mul_zero, zero_sub, neg_eq_zero] at h3
            exact ha2 h3
          · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            change a3 * a2 - a2 * a3 = 0; ring
          · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            change a3 * b2 - a2 * b3 = 0; linear_combination -hcross.1
        · push Not at ha2
          have ha3 : a3 ≠ 0 := fun h3 => ha ⟨ha1, ha2, h3⟩
          refine ⟨a1 • e3 - a3 • e1, ?_, ?_, ?_⟩
          · intro h
            have h1 := congrFun h i1
            simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, e1, e3, Pi.single_apply,
              ↓reduceIte, h31.symm, smul_eq_mul, mul_one, mul_zero, zero_sub, neg_eq_zero] at h1
            exact ha3 h1
          · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            change a1 * a3 - a3 * a1 = 0; ring
          · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            change a1 * b3 - a3 * b1 = 0; linear_combination -hcross.2.1
  · refine ⟨x1 • e1 + x2 • e2 + x3 • e3, ?_, ?_, ?_⟩
    · intro h
      have h1 := congrFun h i1; have h2 := congrFun h i2; have h3 := congrFun h i3
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, e1, e2, e3, Pi.single_apply,
        ↓reduceIte, h21, h21.symm, h32, h32.symm, h31, h31.symm, smul_eq_mul, mul_one, mul_zero,
        add_zero, zero_add] at h1 h2 h3
      exact hcross ⟨h1, h2, h3⟩
    · rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      change x1 * a1 + x2 * a2 + x3 * a3 = 0; dsimp only [x1, x2, x3]; ring
    · rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      change x1 * b1 + x2 * b2 + x3 * b3 = 0; dsimp only [x1, x2, x3]; ring

/-- Ky Fan rank-2 tail bound on `H = Z'^⊥` (`PROOF_v149 §2`):
given `R, Q : Matrix ι ι ℂ` PSD with `R = Q + r |u⟩⟨u| + s |v⟩⟨v|` (`r, s ≥ 0`), a unit vector `z`,
and `Fintype.card ι ≥ 4`, there exists a rank-2 orthogonal projector `P` with `P *ᵥ z = 0` such that
`Re Tr((Π R Π) (Π - P)) ≤ Re Tr Q` (where `Π = 1 - |z⟩⟨z|`). -/
theorem ky_fan_rank2_tail {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : 4 ≤ Fintype.card ι)
    {R Q : Matrix ι ι ℂ} (hR : R.PosSemidef) (hQ : Q.PosSemidef)
    {r s : ℝ} (_hr0 : 0 ≤ r) (_hs0 : 0 ≤ s) {u v z : ι → ℂ} (hz : (star z ⬝ᵥ z).re = 1)
    (hRQ : R = Q + (r : ℂ) • vecMulVec u (star u) + (s : ℂ) • vecMulVec v (star v)) :
    let PiH : Matrix ι ι ℂ := 1 - vecMulVec z (star z)
    ∃ P : Matrix ι ι ℂ,
      P.IsHermitian ∧ P * P = P ∧ P.trace = 2 ∧ P *ᵥ z = 0 ∧
      ((PiH * R * PiH) * (PiH - P)).trace.re ≤ Q.trace.re := by
  intro PiH
  have hzz : star z ⬝ᵥ z = 1 := by rw [dot_self_eq_re, hz, Complex.ofReal_one]
  have hPz_h : (vecMulVec z (star z)).IsHermitian := (posSemidef_vecMulVec_self_star z).isHermitian
  have hPz_id : vecMulVec z (star z) * vecMulVec z (star z) = vecMulVec z (star z) := by
    ext p q; simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
    have hsum : ∑ k, z p * star (z k) * (z k * star (z q)) = (z p * star (z q)) * (star z ⬝ᵥ z) := by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [Pi.star_apply]; ring
    rw [hsum, hzz, mul_one]
  have hPiHh : PiH.IsHermitian := isHermitian_one.sub hPz_h
  have hPiHid : PiH * PiH = PiH := by dsimp only [PiH]; simp [sub_mul, mul_sub, hPz_id]
  have hPiHz : PiH *ᵥ z = 0 := by
    funext p; dsimp only [PiH]
    rw [Matrix.sub_mulVec, one_mulVec, Pi.sub_apply]
    simp only [mulVec, dotProduct, Pi.zero_apply, vecMulVec_apply, Pi.star_apply]
    have h1 : ∑ k, z p * star (z k) * z k = z p * (star z ⬝ᵥ z) := by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [Pi.star_apply]; ring
    rw [h1, hzz, mul_one, sub_self]
  let RH : Matrix ι ι ℂ := PiH * R * PiH
  have hRH_psd : RH.PosSemidef := by
    have h1 : RH = PiHᴴ * R * PiH := by dsimp only [RH]; rw [hPiHh.eq]
    rw [h1]; exact hR.conjTranspose_mul_mul_same PiH
  have hRH_z : RH *ᵥ z = 0 := by dsimp only [RH]; rw [← mulVec_mulVec, hPiHz, mulVec_zero]
  -- Diagonalize `RH = U diag(lam) Uᴴ`!
  obtain ⟨U, lam, hUhU, hUdiag⟩ := exists_cdiag_of_isHermitian hRH_psd.isHermitian
  have hUUh : U * Uᴴ = 1 := mul_conjTranspose_eq_one_any hUhU
  have hcol_dot (a c : ι) : star (fun p => U p a) ⬝ᵥ (fun p => U p c) = if a = c then 1 else 0 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, dotProduct, Matrix.one_apply] using
      congrFun (congrFun hUhU a) c
  have heig (k : ι) : RH *ᵥ (fun p => U p k) = (lam k : ℂ) • (fun p => U p k) := by
    funext p
    have h1 : RH * U = U * diagonal (fun i => (lam i : ℂ)) := by
      rw [hUdiag, cdiag, Matrix.mul_assoc, Matrix.mul_assoc, hUhU, Matrix.mul_one]
    have h2 := congrFun (congrFun h1 p) k
    rw [Matrix.mul_diagonal] at h2
    simpa [Matrix.mul_apply, mulVec, dotProduct, mul_comm] using h2
  have hlam_nn (k : ι) : 0 ≤ lam k := by
    have hpsd := hRH_psd.conjTranspose_mul_mul_same U
    have hconj : Uᴴ * RH * U = diagonal (fun i => (lam i : ℂ)) := by
      rw [hUdiag, cdiag]
      calc Uᴴ * (U * diagonal (fun i => (lam i : ℂ)) * Uᴴ) * U
          = (Uᴴ * U) * diagonal (fun i => (lam i : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = diagonal (fun i => (lam i : ℂ)) := by rw [hUhU, Matrix.one_mul, Matrix.mul_one]
    rw [hconj] at hpsd; simpa using (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := k))).1
  have heig_orth_z (k : ι) (hk : 0 < lam k) : star z ⬝ᵥ (fun p => U p k) = 0 := by
    have h1 : star z ⬝ᵥ RH *ᵥ (fun p => U p k) = (lam k : ℂ) * (star z ⬝ᵥ (fun p => U p k)) := by
      rw [heig k, dotProduct_smul, smul_eq_mul]
    have h2 : star z ⬝ᵥ RH *ᵥ (fun p => U p k) = 0 := by
      rw [dotProduct_mulVec, ← hRH_psd.isHermitian.eq, ← star_mulVec, hRH_z, star_zero, zero_dotProduct]
    exact (mul_eq_zero.mp (h1.symm.trans h2)).resolve_left (by exact_mod_cast hk.ne')
  -- Pick two largest eigenvalues `k1 ≠ k2` of `RH`!
  have hne1 : (Finset.univ : Finset ι).Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
  obtain ⟨k1, _, hk1_max⟩ := Finset.exists_max_image Finset.univ lam hne1
  have hne2 : (Finset.univ.erase k1 : Finset ι).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (mem_univ k1), Finset.card_univ]; omega
  obtain ⟨k2, hk2_mem, hk2_max⟩ := Finset.exists_max_image (Finset.univ.erase k1) lam hne2
  have hk2_ne : k2 ≠ k1 := (Finset.mem_erase.mp hk2_mem).1
  -- Helper: build orthonormal `w1, w2 ⊥ z` spanning the top-2 eigenvectors (or covering `im RH` if rank ≤ 1)!
  have hproj_from_pair (w1 w2 : ι → ℂ) (hw1 : (star w1 ⬝ᵥ w1).re = 1) (hw2 : (star w2 ⬝ᵥ w2).re = 1)
      (hw12 : star w1 ⬝ᵥ w2 = 0) (hw1z : star z ⬝ᵥ w1 = 0) (hw2z : star z ⬝ᵥ w2 = 0) :
      let P : Matrix ι ι ℂ := vecMulVec w1 (star w1) + vecMulVec w2 (star w2)
      P.IsHermitian ∧ P * P = P ∧ P.trace = 2 ∧ P *ᵥ z = 0 := by
    intro P
    have h11 : star w1 ⬝ᵥ w1 = 1 := by rw [dot_self_eq_re, hw1, Complex.ofReal_one]
    have h22 : star w2 ⬝ᵥ w2 = 1 := by rw [dot_self_eq_re, hw2, Complex.ofReal_one]
    have h21 : star w2 ⬝ᵥ w1 = 0 := by rw [dot_conj_symm_any, hw12, star_zero]
    have hvv (a b c d : ι → ℂ) : vecMulVec a (star b) * vecMulVec c (star d) =
        (star b ⬝ᵥ c) • vecMulVec a (star d) := by
      ext p q; simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
        smul_eq_mul, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
    refine ⟨(posSemidef_vecMulVec_self_star w1).isHermitian.add (posSemidef_vecMulVec_self_star w2).isHermitian,
      ?_, ?_, ?_⟩
    · dsimp only [P]
      rw [add_mul, mul_add, mul_add, hvv, hvv, hvv, hvv, h11, h22, hw12, h21]; simp
    · dsimp only [P]
      rw [trace_add, trace_vecMulVec, trace_vecMulVec, dotProduct_comm w1, dotProduct_comm w2, h11, h22]; norm_num
    · funext p; dsimp only [P]
      rw [Matrix.add_mulVec, Pi.add_apply, mulVec, mulVec]
      have hdot (w : ι → ℂ) : (fun j => vecMulVec w (star w) p j) ⬝ᵥ z = w p * (star w ⬝ᵥ z) := by
        simp only [dotProduct, vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      simp only [hdot w1, hdot w2, dot_conj_symm_any z w1, dot_conj_symm_any z w2, hw1z, hw2z,
        star_zero, mul_zero, add_zero]; rfl
  by_cases hpos2 : 0 < lam k2
  · have hpos1 : 0 < lam k1 := lt_of_lt_of_le hpos2 (hk1_max k2 (mem_univ k2))
    let w1 : ι → ℂ := fun p => U p k1
    let w2 : ι → ℂ := fun p => U p k2
    have hw1 : (star w1 ⬝ᵥ w1).re = 1 := by rw [show star w1 ⬝ᵥ w1 = 1 by simpa [w1] using hcol_dot k1 k1, Complex.one_re]
    have hw2 : (star w2 ⬝ᵥ w2).re = 1 := by rw [show star w2 ⬝ᵥ w2 = 1 by simpa [w2] using hcol_dot k2 k2, Complex.one_re]
    have hw12 : star w1 ⬝ᵥ w2 = 0 := by simpa [w1, w2, hk2_ne.symm] using hcol_dot k1 k2
    have hw1z : star z ⬝ᵥ w1 = 0 := heig_orth_z k1 hpos1
    have hw2z : star z ⬝ᵥ w2 = 0 := heig_orth_z k2 hpos2
    let P : Matrix ι ι ℂ := vecMulVec w1 (star w1) + vecMulVec w2 (star w2)
    have hPprops := hproj_from_pair w1 w2 hw1 hw2 hw12 hw1z hw2z
    refine ⟨P, hPprops.1, hPprops.2.1, hPprops.2.2.1, hPprops.2.2.2, ?_⟩
    -- Build orthonormal pair `e1, e2 ⊥ z` spanning `{Π u, Π v}`!
    let uH : ι → ℂ := PiH *ᵥ u
    let vH : ι → ℂ := PiH *ᵥ v
    have huH_z : star z ⬝ᵥ uH = 0 := by
      dsimp only [uH]; rw [dotProduct_mulVec, ← hPiHh.eq, ← star_mulVec, hPiHz, star_zero, zero_dotProduct]
    have hvH_z : star z ⬝ᵥ vH = 0 := by
      dsimp only [vH]; rw [dotProduct_mulVec, ← hPiHh.eq, ← star_mulVec, hPiHz, star_zero, zero_dotProduct]
    obtain ⟨e1, he1_n, he1_z, he1_span⟩ : ∃ e1 : ι → ℂ, (star e1 ⬝ᵥ e1).re = 1 ∧
        star z ⬝ᵥ e1 = 0 ∧ uH = (star e1 ⬝ᵥ uH) • e1 := by
      by_cases hu0 : (star uH ⬝ᵥ uH).re = 0
      · obtain ⟨e1, he1, he1z⟩ := exists_unit_orth_one (by omega) z
        have h0 := vec_eq_zero_of_dot_re_eq_zero hu0
        exact ⟨e1, he1, he1z, by rw [h0, dotProduct_zero, zero_smul]⟩
      · have hpos : 0 < (star uH ⬝ᵥ uH).re := lt_of_le_of_ne (norm_sq_re_nonneg uH) (Ne.symm hu0)
        let e1 := (((Real.sqrt (star uH ⬝ᵥ uH).re)⁻¹ : ℝ) : ℂ) • uH
        refine ⟨e1, ?_, ?_, ?_⟩
        · dsimp only [e1]
          rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
            Real.mul_self_sqrt hpos.le, Complex.re_ofReal_mul, inv_mul_cancel₀ hpos.ne']
        · dsimp only [e1]; rw [dotProduct_smul, huH_z, smul_zero]
        · dsimp only [e1]
          rw [star_smul, smul_dotProduct, smul_eq_mul, smul_smul, dot_self_eq_re uH,
            Complex.star_def, Complex.conj_ofReal]
          have h1 : (((Real.sqrt (star uH ⬝ᵥ uH).re)⁻¹ : ℝ) : ℂ) * ((star uH ⬝ᵥ uH).re : ℂ) *
              (((Real.sqrt (star uH ⬝ᵥ uH).re)⁻¹ : ℝ) : ℂ) = 1 := by
            rw [show (((Real.sqrt (star uH ⬝ᵥ uH).re)⁻¹ : ℝ) : ℂ) * ((star uH ⬝ᵥ uH).re : ℂ) *
                (((Real.sqrt (star uH ⬝ᵥ uH).re)⁻¹ : ℝ) : ℂ) =
              (((Real.sqrt (star uH ⬝ᵥ uH).re)⁻¹ * (Real.sqrt (star uH ⬝ᵥ uH).re)⁻¹ *
                (star uH ⬝ᵥ uH).re : ℝ) : ℂ) by push_cast; ring,
              ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
          simp only [Complex.ofReal_re]
          rw [h1, one_smul]
    let vRem : ι → ℂ := vH - (star e1 ⬝ᵥ vH) • e1
    have hvRem_z : star z ⬝ᵥ vRem = 0 := by
      dsimp only [vRem]; rw [dotProduct_sub, dotProduct_smul, hvH_z, he1_z, smul_zero, sub_zero]
    have hvRem_e1 : star e1 ⬝ᵥ vRem = 0 := by
      dsimp only [vRem]; rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, dot_self_eq_re e1,
        he1_n, Complex.ofReal_one, mul_one, sub_self]
    obtain ⟨e2, he2_n, he2_z, he2_e1, he2_span⟩ : ∃ e2 : ι → ℂ, (star e2 ⬝ᵥ e2).re = 1 ∧
        star z ⬝ᵥ e2 = 0 ∧ star e1 ⬝ᵥ e2 = 0 ∧ vRem = (star e2 ⬝ᵥ vRem) • e2 := by
      by_cases hv0 : (star vRem ⬝ᵥ vRem).re = 0
      · obtain ⟨w, hwnz, hwz, hwe1⟩ := exists_nonzero_orth_two (by omega) z e1
        have hpos : 0 < (star w ⬝ᵥ w).re :=
          lt_of_le_of_ne (norm_sq_re_nonneg w) fun h => hwnz (vec_eq_zero_of_dot_re_eq_zero h.symm)
        let e2 := (((Real.sqrt (star w ⬝ᵥ w).re)⁻¹ : ℝ) : ℂ) • w
        refine ⟨e2, ?_, ?_, ?_, ?_⟩
        · dsimp only [e2]
          rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
            Real.mul_self_sqrt hpos.le, Complex.re_ofReal_mul, inv_mul_cancel₀ hpos.ne']
        · dsimp only [e2]; rw [dotProduct_smul, hwz, smul_zero]
        · dsimp only [e2]; rw [dotProduct_smul, hwe1, smul_zero]
        · rw [vec_eq_zero_of_dot_re_eq_zero hv0, dotProduct_zero, zero_smul]
      · have hpos : 0 < (star vRem ⬝ᵥ vRem).re := lt_of_le_of_ne (norm_sq_re_nonneg vRem) (Ne.symm hv0)
        let e2 := (((Real.sqrt (star vRem ⬝ᵥ vRem).re)⁻¹ : ℝ) : ℂ) • vRem
        refine ⟨e2, ?_, ?_, ?_, ?_⟩
        · dsimp only [e2]
          rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
            Real.mul_self_sqrt hpos.le, Complex.re_ofReal_mul, inv_mul_cancel₀ hpos.ne']
        · dsimp only [e2]; rw [dotProduct_smul, hvRem_z, smul_zero]
        · dsimp only [e2]; rw [dotProduct_smul, hvRem_e1, smul_zero]
        · dsimp only [e2]
          rw [star_smul, smul_dotProduct, smul_eq_mul, smul_smul, dot_self_eq_re vRem,
            Complex.star_def, Complex.conj_ofReal]
          have h1 : (((Real.sqrt (star vRem ⬝ᵥ vRem).re)⁻¹ : ℝ) : ℂ) * ((star vRem ⬝ᵥ vRem).re : ℂ) *
              (((Real.sqrt (star vRem ⬝ᵥ vRem).re)⁻¹ : ℝ) : ℂ) = 1 := by
            rw [show (((Real.sqrt (star vRem ⬝ᵥ vRem).re)⁻¹ : ℝ) : ℂ) * ((star vRem ⬝ᵥ vRem).re : ℂ) *
                (((Real.sqrt (star vRem ⬝ᵥ vRem).re)⁻¹ : ℝ) : ℂ) =
              (((Real.sqrt (star vRem ⬝ᵥ vRem).re)⁻¹ * (Real.sqrt (star vRem ⬝ᵥ vRem).re)⁻¹ *
                (star vRem ⬝ᵥ vRem).re : ℝ) : ℂ) by push_cast; ring,
              ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
          simp only [Complex.ofReal_re]
          rw [h1, one_smul]
    let P' : Matrix ι ι ℂ := vecMulVec e1 (star e1) + vecMulVec e2 (star e2)
    have hP'props := hproj_from_pair e1 e2 he1_n he2_n he2_e1 he1_z he2_z
    -- Step A: `Re Tr(RH * P') ≤ Re Tr(RH * P)` (since `w1, w2` are top-2 eigenvectors of `RH`)!
    have htop2 : (RH * P').trace.re ≤ (RH * P).trace.re := by
      have hRH_P : (RH * P).trace.re = lam k1 + lam k2 := by
        dsimp only [P]
        rw [mul_add, trace_add, mul_vecMulVec, mul_vecMulVec, trace_vecMulVec, trace_vecMulVec,
          dotProduct_comm (RH *ᵥ w1), dotProduct_comm (RH *ᵥ w2), heig k1, heig k2,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, dot_self_eq_re w1,
          dot_self_eq_re w2, hw1, hw2, Complex.ofReal_one, mul_one, mul_one,
          Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
      have hform (p : ι → ℂ) : (star p ⬝ᵥ RH *ᵥ p).re = ∑ k, lam k * ‖(Uᴴ *ᵥ p) k‖ ^ 2 := by
        rw [hUdiag, cdiag]
        have h1 : star p ⬝ᵥ (U * diagonal (fun i => (lam i : ℂ)) * Uᴴ) *ᵥ p =
            star (Uᴴ *ᵥ p) ⬝ᵥ diagonal (fun i => (lam i : ℂ)) *ᵥ (Uᴴ *ᵥ p) := by
          rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
            show star p ᵥ* U = star (Uᴴ *ᵥ p) by rw [star_mulVec, conjTranspose_conjTranspose]]
        rw [h1]; simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show star ((Uᴴ *ᵥ p) k) * ((lam k : ℂ) * (Uᴴ *ᵥ p) k) =
          (lam k : ℂ) * (star ((Uᴴ *ᵥ p) k) * (Uᴴ *ᵥ p) k) by ring, Complex.re_ofReal_mul,
          Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hRH_P]; dsimp only [P']
      rw [mul_add, trace_add, mul_vecMulVec, mul_vecMulVec, trace_vecMulVec, trace_vecMulVec,
        dotProduct_comm (RH *ᵥ e1), dotProduct_comm (RH *ᵥ e2), Complex.add_re, hform e1, hform e2]
      let x := Uᴴ *ᵥ e1; let y := Uᴴ *ᵥ e2
      have hdot_U (a c : ι → ℂ) : star (Uᴴ *ᵥ a) ⬝ᵥ (Uᴴ *ᵥ c) = star a ⬝ᵥ c := by
        rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, hUUh, one_mulVec]
      have hx_n : (star x ⬝ᵥ x).re = 1 := by rw [hdot_U]; exact he1_n
      have hy_n : (star y ⬝ᵥ y).re = 1 := by rw [hdot_U]; exact he2_n
      have hxy : star x ⬝ᵥ y = 0 := by rw [hdot_U]; exact he2_e1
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
          have hex : star ek ⬝ᵥ x = star (star x ⬝ᵥ ek) := dot_conj_symm_any x ek
          have hey : star ek ⬝ᵥ y = star (star y ⬝ᵥ ek) := dot_conj_symm_any y ek
          simp only [rem, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
            dotProduct_smul, smul_eq_mul, hxx, hyy, hxy, hyx, hee, hex, hey, hxe, hye, star_star]
          ring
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
        have h2 := Finset.add_sum_erase (Finset.univ.erase k1) f hk2_mem
        linarith only [h1, h2]
      have hsp_p := hsp p; have hsp_lp := hsp (fun k => lam k * p k)
      have hrem_le : ∑ k ∈ Rset, (lam k - lam k2) * p k ≤ 0 :=
        Finset.sum_nonpos fun k hk =>
          mul_nonpos_of_nonpos_of_nonneg (by linarith [hk2_max k (Finset.mem_of_mem_erase hk)]) (by dsimp only [p]; positivity)
      have ht1 : (lam k1 - lam k2) * (p k1 - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [hk1_max k2 (mem_univ k2)]) (by linarith [hp_le1 k1])
      have hsub : ∑ k ∈ Rset, (lam k - lam k2) * p k = (∑ k ∈ Rset, lam k * p k) - lam k2 * ∑ k ∈ Rset, p k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
      have hid : (∑ k, lam k * p k) - (lam k1 + lam k2) =
          (lam k1 - lam k2) * (p k1 - 1) + ∑ k ∈ Rset, (lam k - lam k2) * p k := by
        linear_combination hsp_lp + lam k2 * (hp_sum - hsp_p) - hsub
      linarith only [hid, ht1, hrem_le]
    -- Step B: `Re Tr(RH * (Π - P')) ≤ Re Tr Q` since `(Π - P') uH = 0`, `(Π - P') vH = 0`, `0 ⪯ Π - P' ⪯ 1`!
    have hP'_kill_u : (PiH - P') *ᵥ uH = 0 := by
      have hPiH_uH : PiH *ᵥ uH = uH := by dsimp only [uH]; rw [mulVec_mulVec, hPiHid]
      have hP'_uH : P' *ᵥ uH = uH := by
        have h1 : P' *ᵥ e1 = e1 := by
          dsimp only [P']; rw [Matrix.add_mulVec]
          have ha : vecMulVec e1 (star e1) *ᵥ e1 = e1 := by
            funext p; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply]
            have h : ∑ k, e1 p * star (e1 k) * e1 k = e1 p * (star e1 ⬝ᵥ e1) := by
              rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [Pi.star_apply]; ring
            rw [h, dot_self_eq_re e1, he1_n, Complex.ofReal_one, mul_one]
          have hb : vecMulVec e2 (star e2) *ᵥ e1 = 0 := by
            funext p; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Pi.zero_apply]
            have h : ∑ k, e2 p * star (e2 k) * e1 k = e2 p * (star e2 ⬝ᵥ e1) := by
              rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [Pi.star_apply]; ring
            rw [h, dot_conj_symm_any e1 e2, he2_e1, star_zero, mul_zero]
          rw [ha, hb, add_zero]
        conv_lhs => rw [he1_span]
        rw [Matrix.mulVec_smul, h1, ← he1_span]
      rw [Matrix.sub_mulVec, hPiH_uH, hP'_uH, sub_self]
    have hP'_kill_v : (PiH - P') *ᵥ vH = 0 := by
      have hPiH_vH : PiH *ᵥ vH = vH := by dsimp only [vH]; rw [mulVec_mulVec, hPiHid]
      have hP'_e1 : P' *ᵥ e1 = e1 := by
        dsimp only [P']; rw [Matrix.add_mulVec]
        have ha : vecMulVec e1 (star e1) *ᵥ e1 = e1 := by
          funext p; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply]
          have h : ∑ k, e1 p * star (e1 k) * e1 k = e1 p * (star e1 ⬝ᵥ e1) := by
            rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [Pi.star_apply]; ring
          rw [h, dot_self_eq_re e1, he1_n, Complex.ofReal_one, mul_one]
        have hb : vecMulVec e2 (star e2) *ᵥ e1 = 0 := by
          funext p; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Pi.zero_apply]
          have h : ∑ k, e2 p * star (e2 k) * e1 k = e2 p * (star e2 ⬝ᵥ e1) := by
            rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [Pi.star_apply]; ring
          rw [h, dot_conj_symm_any e1 e2, he2_e1, star_zero, mul_zero]
        rw [ha, hb, add_zero]
      have hP'_e2 : P' *ᵥ e2 = e2 := by
        dsimp only [P']; rw [Matrix.add_mulVec]
        have ha : vecMulVec e1 (star e1) *ᵥ e2 = 0 := by
          funext p; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply, Pi.zero_apply]
          have h : ∑ k, e1 p * star (e1 k) * e2 k = e1 p * (star e1 ⬝ᵥ e2) := by
            rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [Pi.star_apply]; ring
          rw [h, he2_e1, mul_zero]
        have hb : vecMulVec e2 (star e2) *ᵥ e2 = e2 := by
          funext p; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply]
          have h : ∑ k, e2 p * star (e2 k) * e2 k = e2 p * (star e2 ⬝ᵥ e2) := by
            rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [Pi.star_apply]; ring
          rw [h, dot_self_eq_re e2, he2_n, Complex.ofReal_one, mul_one]
        rw [ha, hb, zero_add]
      have hvH_eq : vH = (star e1 ⬝ᵥ vH) • e1 + (star e2 ⬝ᵥ vRem) • e2 := by
        rw [← he2_span]; dsimp only [vRem]; abel
      have hP'_vH : P' *ᵥ vH = vH := by
        conv_lhs => rw [hvH_eq]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hP'_e1, hP'_e2, ← hvH_eq]
      rw [Matrix.sub_mulVec, hPiH_vH, hP'_vH, sub_self]
    have hPiH_P' : PiH * P' = P' := by
      have hPzP' : vecMulVec z (star z) * P' = 0 := by
        have h1 : P' * vecMulVec z (star z) = 0 := by ext p q; rw [mul_vecMulVec, hP'props.2.2.2]; simp [vecMulVec_apply]
        have := congrArg conjTranspose h1
        rwa [conjTranspose_mul, hPz_h.eq, hP'props.1.eq, conjTranspose_zero] at this
      dsimp only [PiH]; rw [sub_mul, Matrix.one_mul, hPzP', sub_zero]
    have hP'_PiH : P' * PiH = P' := by
      have := congrArg conjTranspose hPiH_P'
      rwa [conjTranspose_mul, hP'props.1.eq, hPiHh.eq] at this
    have hM_id : (PiH - P') * (PiH - P') = PiH - P' := by
      have hP'id : P' * P' = P' := hP'props.2.1
      calc (PiH - P') * (PiH - P')
          = PiH * PiH - PiH * P' - P' * PiH + P' * P' := by noncomm_ring
        _ = PiH - P' := by rw [hPiHid, hPiH_P', hP'_PiH, hP'id]; abel
    have hM_le1 : (1 - (PiH - P')).PosSemidef := by
      have hid : (1 - (PiH - P')) * (1 - (PiH - P')) = 1 - (PiH - P') := by
        calc (1 - (PiH - P')) * (1 - (PiH - P'))
            = 1 - (PiH - P') - (PiH - P') + (PiH - P') * (PiH - P') := by noncomm_ring
          _ = 1 - (PiH - P') := by rw [hM_id]; abel
      exact posSemidef_of_herm_idem (isHermitian_one.sub (hPiHh.sub hP'props.1)) hid
    have hRH_sub : (RH * (PiH - P)).trace.re ≤ (RH * (PiH - P')).trace.re := by
      rw [Matrix.mul_sub RH PiH P, Matrix.mul_sub RH PiH P', trace_sub, trace_sub,
        Complex.sub_re, Complex.sub_re]
      linarith only [htop2]
    have hRH_P'_eq : (RH * (PiH - P')).trace.re = (Q * (PiH - P')).trace.re := by
      have h1 : RH * (PiH - P') = PiH * R * (PiH - P') := by
        dsimp only [RH]
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_sub PiH PiH P', hPiHid, hPiH_P', ← Matrix.mul_assoc]
      have h2 : (PiH * R * (PiH - P')).trace = (R * (PiH - P')).trace := by
        have hMP : (PiH - P') * PiH = PiH - P' := by rw [Matrix.sub_mul, hPiHid, hP'_PiH]
        rw [Matrix.trace_mul_cycle, hMP, Matrix.trace_mul_comm]
      have h3 : R * (PiH - P') = Q * (PiH - P') + (r : ℂ) • (vecMulVec u (star u) * (PiH - P')) +
          (s : ℂ) • (vecMulVec v (star v) * (PiH - P')) := by
        rw [hRQ, add_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul]
      have hkill (x : ι → ℂ) (hx : (PiH - P') *ᵥ (PiH *ᵥ x) = 0) :
          (vecMulVec x (star x) * (PiH - P')).trace = 0 := by
        rw [Matrix.trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
        have hMPiH : (PiH - P') * PiH = PiH - P' := by rw [sub_mul, hPiHid, hP'_PiH]
        rw [← hMPiH, ← mulVec_mulVec, hx, dotProduct_zero]
      rw [h1, h2, h3, trace_add, trace_add, trace_smul, trace_smul, hkill u hP'_kill_u,
        hkill v hP'_kill_v, smul_zero, smul_zero, add_zero, add_zero]
    have hQ_le : (Q * (PiH - P')).trace.re ≤ Q.trace.re := by
      have hnn := posSemidef_trace_mul_nonneg hQ hM_le1
      rw [mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re] at hnn; linarith
    linarith
  · -- Rank of `RH` is `≤ 1` (`lam k2 = 0` ⇒ `lam k = 0` for all `k ≠ k1`)!
    have hlam2_0 : lam k2 = 0 := le_antisymm (not_lt.mp hpos2) (hlam_nn k2)
    have hother0 (k : ι) (hk : k ≠ k1) : lam k = 0 :=
      le_antisymm ((hk2_max k (Finset.mem_erase.mpr ⟨hk, mem_univ k⟩)).trans hlam2_0.le) (hlam_nn k)
    by_cases hpos1 : 0 < lam k1
    · let w1 : ι → ℂ := fun p => U p k1
      have hw1 : (star w1 ⬝ᵥ w1).re = 1 := by rw [show star w1 ⬝ᵥ w1 = 1 by simpa [w1] using hcol_dot k1 k1, Complex.one_re]
      have hw1z : star z ⬝ᵥ w1 = 0 := heig_orth_z k1 hpos1
      obtain ⟨w, hwnz, hwz, hww1⟩ := exists_nonzero_orth_two (by omega) z w1
      have hpos : 0 < (star w ⬝ᵥ w).re :=
        lt_of_le_of_ne (norm_sq_re_nonneg w) fun h => hwnz (vec_eq_zero_of_dot_re_eq_zero h.symm)
      let w2 := (((Real.sqrt (star w ⬝ᵥ w).re)⁻¹ : ℝ) : ℂ) • w
      have hw2 : (star w2 ⬝ᵥ w2).re = 1 := by
        dsimp only [w2]
        rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt hpos.le, Complex.re_ofReal_mul, inv_mul_cancel₀ hpos.ne']
      have hw2z : star z ⬝ᵥ w2 = 0 := by dsimp only [w2]; rw [dotProduct_smul, hwz, smul_zero]
      have hw12 : star w1 ⬝ᵥ w2 = 0 := by dsimp only [w2]; rw [dotProduct_smul, hww1, smul_zero]
      let P : Matrix ι ι ℂ := vecMulVec w1 (star w1) + vecMulVec w2 (star w2)
      have hPprops := hproj_from_pair w1 w2 hw1 hw2 hw12 hw1z hw2z
      refine ⟨P, hPprops.1, hPprops.2.1, hPprops.2.2.1, hPprops.2.2.2, ?_⟩
      have hRH_eq : RH = (lam k1 : ℂ) • vecMulVec w1 (star w1) := by
        rw [hUdiag, cdiag]; ext a c
        rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
        rw [Finset.sum_eq_single k1 (fun k _ hk => by rw [hother0 k hk]; simp) (fun h => absurd (mem_univ k1) h)]
        simp [w1, vecMulVec_apply, conjTranspose_apply]; ring
      have htr_zero : (RH * (PiH - P)).trace.re = 0 := by
        have h1 : (RH * PiH).trace = (lam k1 : ℂ) := by
          rw [hRH_eq, Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.trace_mul_comm,
            mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
          have hPiHw1 : PiH *ᵥ w1 = w1 := by
            funext p; dsimp only [PiH]; rw [Matrix.sub_mulVec, one_mulVec, Pi.sub_apply]
            simp only [mulVec, dotProduct, vecMulVec_apply, Pi.star_apply]
            have h : ∑ k, z p * star (z k) * w1 k = z p * (star z ⬝ᵥ w1) := by
              rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [Pi.star_apply]; ring
            rw [h, hw1z, mul_zero, sub_zero]
          rw [hPiHw1, dot_self_eq_re w1, hw1, Complex.ofReal_one, mul_one]
        have h2 : (RH * P).trace = (lam k1 : ℂ) := by
          dsimp only [P]
          rw [mul_add, trace_add, mul_vecMulVec, mul_vecMulVec, trace_vecMulVec, trace_vecMulVec,
            dotProduct_comm (RH *ᵥ w1), dotProduct_comm (RH *ᵥ w2), heig k1, dotProduct_smul,
            smul_eq_mul, dot_self_eq_re w1, hw1, Complex.ofReal_one, mul_one]
          have hRHw2 : RH *ᵥ w2 = 0 := by
            rw [hRH_eq, Matrix.smul_mulVec]; funext p
            simp only [Pi.smul_apply, Pi.zero_apply, mulVec, dotProduct, vecMulVec_apply, Pi.star_apply]
            have h : ∑ k, w1 p * star (w1 k) * w2 k = w1 p * (star w1 ⬝ᵥ w2) := by
              rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [Pi.star_apply]; ring
            rw [h, hw12, mul_zero, smul_zero]
          rw [hRHw2, dotProduct_zero, add_zero]
        rw [mul_sub, trace_sub, h1, h2, sub_self, Complex.zero_re]
      rw [htr_zero]
      have hQ_nn : 0 ≤ Q.trace.re := by
        simpa [Matrix.mul_one] using posSemidef_trace_mul_nonneg hQ PosSemidef.one
      exact hQ_nn
    · -- `RH = 0`!
      have hRH0 : RH = 0 := by
        rw [hUdiag, cdiag]
        have hall0 (k : ι) : lam k = 0 := by
          by_cases hk : k = k1
          · subst hk; exact le_antisymm (not_lt.mp hpos1) (hlam_nn k)
          · exact hother0 k hk
        simp [hall0]
      obtain ⟨w1, hw1, hw1z⟩ := exists_unit_orth_one (by omega) z
      obtain ⟨w, hwnz, hwz, hww1⟩ := exists_nonzero_orth_two (by omega) z w1
      have hpos : 0 < (star w ⬝ᵥ w).re :=
        lt_of_le_of_ne (norm_sq_re_nonneg w) fun h => hwnz (vec_eq_zero_of_dot_re_eq_zero h.symm)
      let w2 := (((Real.sqrt (star w ⬝ᵥ w).re)⁻¹ : ℝ) : ℂ) • w
      have hw2 : (star w2 ⬝ᵥ w2).re = 1 := by
        dsimp only [w2]
        rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt hpos.le, Complex.re_ofReal_mul, inv_mul_cancel₀ hpos.ne']
      have hw2z : star z ⬝ᵥ w2 = 0 := by dsimp only [w2]; rw [dotProduct_smul, hwz, smul_zero]
      have hw12 : star w1 ⬝ᵥ w2 = 0 := by dsimp only [w2]; rw [dotProduct_smul, hww1, smul_zero]
      let P : Matrix ι ι ℂ := vecMulVec w1 (star w1) + vecMulVec w2 (star w2)
      have hPprops := hproj_from_pair w1 w2 hw1 hw2 hw12 hw1z hw2z
      refine ⟨P, hPprops.1, hPprops.2.1, hPprops.2.2.1, hPprops.2.2.2, ?_⟩
      change (RH * (PiH - P)).trace.re ≤ Q.trace.re
      rw [hRH0, Matrix.zero_mul, trace_zero, Complex.zero_re]
      simpa [Matrix.mul_one] using posSemidef_trace_mul_nonneg hQ PosSemidef.one

/-! ## Section 6: Rectangle Phase Test & Schur Coupling Bound `(1)` (`PROOF_v149 §3`) -/

/-- Exact 4th-root discrete rectangle phase test (`PROOF_v149 §3`):
for any BP `W : State (n + 1) (m + 1)`, deleted row `ik : Fin (n + 1)` and col `jk : Fin (m + 1)`,
with corner `o = (ik, jk)`, `W_L` the submatrix on `L` (via `ik.succAbove × jk.succAbove`),
`f p = W (emb p) o`, `J a c = W (ik.succAbove a, jk) (ik.succAbove c, jk)`,
`K b d = W (ik, jk.succAbove b) (ik, jk.succAbove d)`:
for ALL `u : Fin n → ℂ` and `z : Fin m → ℂ`,
`‖⟨u ⊗ z, f⟩‖ ≤ √(W[o] * W_L[u ⊗ z]) + √(J[u] * K[z])`. -/
theorem rect_phase_test {n m : ℕ} {W : State (n + 1) (m + 1)} (hW : IsProductPositive W)
    (ik : Fin (n + 1)) (jk : Fin (m + 1)) (u : Fin n → ℂ) (z : Fin m → ℂ) :
    let emb : Fin n × Fin m → Fin (n + 1) × Fin (m + 1) := fun p => (ik.succAbove p.1, jk.succAbove p.2)
    let WL : State n m := fun p q => W (emb p) (emb q)
    let f : Fin n × Fin m → ℂ := fun p => W (emb p) (ik, jk)
    let J : Sq n := fun a c => W (ik.succAbove a, jk) (ik.succAbove c, jk)
    let K : Sq m := fun b d => W (ik, jk.succAbove b) (ik, jk.succAbove d)
    let uz : Fin n × Fin m → ℂ := fun p => u p.1 * z p.2
    ‖star uz ⬝ᵥ f‖ ≤
      Real.sqrt ((W (ik, jk) (ik, jk)).re * (star uz ⬝ᵥ WL *ᵥ uz).re) +
      Real.sqrt ((star u ⬝ᵥ J *ᵥ u).re * (star z ⬝ᵥ K *ᵥ z).re) := by
  intro emb WL f J K uz
  -- Zero-padded extensions `uE : Fin (n+1) → ℂ`, `zE : Fin (m+1) → ℂ` via `Fin.insertNth`:
  let uE : Fin (n + 1) → ℂ := ik.insertNth (0 : ℂ) u
  let zE : Fin (m + 1) → ℂ := jk.insertNth (0 : ℂ) z
  have huE_k : uE ik = 0 := by simp [uE]
  have huE_s (a : Fin n) : uE (ik.succAbove a) = u a := by simp [uE]
  have hzE_k : zE jk = 0 := by simp [zE]
  have hzE_s (b : Fin m) : zE (jk.succAbove b) = z b := by simp [zE]
  -- Sum split over `Fin (n + 1)` and `Fin (m + 1)` using `Fin.sum_univ_succAbove`!
  have hWL_eq : star (fun p : Fin (n + 1) × Fin (m + 1) => uE p.1 * zE p.2) ⬝ᵥ
      W *ᵥ (fun p => uE p.1 * zE p.2) = star uz ⬝ᵥ WL *ᵥ uz := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply]
    rw [Fin.sum_univ_succAbove _ ik]
    simp only [huE_k, zero_mul, star_zero, Finset.sum_const_zero, zero_add, huE_s]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_succAbove _ jk]
    simp only [hzE_k, mul_zero, star_zero, zero_mul, zero_add, hzE_s]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [Fin.sum_univ_succAbove _ ik]
    simp only [huE_k, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, huE_s]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fin.sum_univ_succAbove _ jk]
    simp only [hzE_k, mul_zero, zero_add, hzE_s]; rfl
  have hf_eq : star (fun p : Fin (n + 1) × Fin (m + 1) => uE p.1 * zE p.2) ⬝ᵥ
      W *ᵥ Pi.single (ik, jk) 1 = star uz ⬝ᵥ f := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    rw [Fin.sum_univ_succAbove _ ik]
    simp only [huE_k, zero_mul, star_zero, Finset.sum_const_zero, zero_add, huE_s]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_succAbove _ jk]
    simp only [hzE_k, mul_zero, star_zero, zero_mul, zero_add, hzE_s]; rfl
  let ei : Fin (n + 1) → ℂ := Pi.single ik (1 : ℂ)
  let ej : Fin (m + 1) → ℂ := Pi.single jk (1 : ℂ)
  have hK_eq : star (fun p : Fin (n + 1) × Fin (m + 1) => ei p.1 * zE p.2) ⬝ᵥ
      W *ᵥ (fun p : Fin (n + 1) × Fin (m + 1) => ei p.1 * zE p.2) = star z ⬝ᵥ K *ᵥ z := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, ei, Pi.single_apply,
      ite_mul, one_mul, zero_mul, apply_ite star, star_zero, mul_ite, mul_zero]
    rw [Finset.sum_eq_single ik (fun x _ hx => Finset.sum_eq_zero fun _ _ => by simp [hx])
      (fun h => absurd (mem_univ _) h)]
    simp only [↓reduceIte]
    rw [Fin.sum_univ_succAbove _ jk]
    simp only [hzE_k, star_zero, zero_mul, zero_add, hzE_s]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [Finset.sum_eq_single ik (fun x _ hx => Finset.sum_eq_zero fun _ _ => by simp [hx])
      (fun h => absurd (mem_univ _) h)]
    simp only [↓reduceIte]
    rw [Fin.sum_univ_succAbove _ jk]
    simp only [hzE_k, mul_zero, zero_add, hzE_s]; rfl
  have hJ_eq : star (fun p : Fin (n + 1) × Fin (m + 1) => uE p.1 * ej p.2) ⬝ᵥ
      W *ᵥ (fun p : Fin (n + 1) × Fin (m + 1) => uE p.1 * ej p.2) = star u ⬝ᵥ J *ᵥ u := by
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, ej, Pi.single_apply,
      mul_ite, mul_one, mul_zero, apply_ite star, star_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    rw [Fin.sum_univ_succAbove _ ik]
    simp only [huE_k, star_zero, zero_mul, zero_add, huE_s]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1; rw [Fin.sum_univ_succAbove _ ik]
    simp only [huE_k, mul_zero, zero_add, huE_s]; rfl
  -- Main 4th-root average inequality for ANY complex `lam μ : ℂ`!
  have hquad_ineq (lam μ : ℂ) :
      0 ≤ (star uz ⬝ᵥ WL *ᵥ uz).re + ‖lam * μ‖ ^ 2 * (W (ik, jk) (ik, jk)).re +
        2 * ((lam * μ) * (star uz ⬝ᵥ f)).re +
        ‖lam‖ ^ 2 * (star z ⬝ᵥ K *ᵥ z).re + ‖μ‖ ^ 2 * (star u ⬝ᵥ J *ᵥ u).re := by
    let v0 : Fin (n + 1) × Fin (m + 1) → ℂ :=
      (fun p => uE p.1 * zE p.2) + (lam * μ) • Pi.single (ik, jk) 1
    let v1 : Fin (n + 1) × Fin (m + 1) → ℂ :=
      lam • (fun p => ei p.1 * zE p.2)
    let v2 : Fin (n + 1) × Fin (m + 1) → ℂ :=
      μ • (fun p => uE p.1 * ej p.2)
    have hprod_split (q : Fin 4) :
        (fun p : Fin (n + 1) × Fin (m + 1) =>
          (uE p.1 + (lam * zeta4 q) * ei p.1) *
          (zE p.2 + (μ * star (zeta4 q)) * ej p.2)) =
        v0 + (zeta4 q) • v1 + (star (zeta4 q)) • v2 := by
      funext ⟨i, j⟩
      simp only [v0, v1, v2, ei, ej, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Prod.mk.injEq]
      by_cases hi : i = ik <;> by_cases hj : j = jk
      · subst hi; subst hj; fin_cases q <;> simp [zeta4, huE_k, hzE_k] <;>
          linear_combination -(lam * μ) * Complex.I_sq
      · subst hi; simp [huE_k, hj]; ring
      · subst hj; simp [hzE_k, hi]; ring
      · simp [hi, hj]
    have hsum_nn : 0 ≤ ∑ q : Fin 4,
        (star (v0 + (zeta4 q) • v1 + (star (zeta4 q)) • v2) ⬝ᵥ
          W *ᵥ (v0 + (zeta4 q) • v1 + (star (zeta4 q)) • v2)).re := by
      refine Finset.sum_nonneg fun q _ => ?_
      rw [← hprod_split q]
      exact hW.2 (fun i => uE i + (lam * zeta4 q) * ei i)
        (fun j => zE j + (μ * star (zeta4 q)) * ej j)
    have hz1 : ∑ q : Fin 4, zeta4 q = 0 := by rw [Fin.sum_univ_four]; simp [zeta4]
    have hz1s : ∑ q : Fin 4, star (zeta4 q) = 0 := by rw [← star_sum, hz1, star_zero]
    have hz2 : ∑ q : Fin 4, zeta4 q * zeta4 q = 0 := by rw [Fin.sum_univ_four]; simp [zeta4]
    have hz2s : ∑ q : Fin 4, star (zeta4 q) * star (zeta4 q) = 0 := by
      have : (∑ q : Fin 4, star (zeta4 q) * star (zeta4 q)) = star (∑ q : Fin 4, zeta4 q * zeta4 q) := by
        rw [star_sum]; exact Finset.sum_congr rfl fun q _ => by rw [star_mul]
      rw [this, hz2, star_zero]
    have hz_norm (q : Fin 4) : star (zeta4 q) * zeta4 q = 1 := by fin_cases q <;> simp [zeta4]
    have hsum_eq : ∑ q : Fin 4,
        (star (v0 + (zeta4 q) • v1 + (star (zeta4 q)) • v2) ⬝ᵥ
          W *ᵥ (v0 + (zeta4 q) • v1 + (star (zeta4 q)) • v2)) =
        (4 : ℂ) * (star v0 ⬝ᵥ W *ᵥ v0 + star v1 ⬝ᵥ W *ᵥ v1 + star v2 ⬝ᵥ W *ᵥ v2) := by
      have hexp (q : Fin 4) :
          star (v0 + (zeta4 q) • v1 + (star (zeta4 q)) • v2) ⬝ᵥ
            W *ᵥ (v0 + (zeta4 q) • v1 + (star (zeta4 q)) • v2) =
          (star v0 ⬝ᵥ W *ᵥ v0 + star v1 ⬝ᵥ W *ᵥ v1 + star v2 ⬝ᵥ W *ᵥ v2) +
          zeta4 q * (star v0 ⬝ᵥ W *ᵥ v1) + star (zeta4 q) * (star v1 ⬝ᵥ W *ᵥ v0) +
          star (zeta4 q) * (star v0 ⬝ᵥ W *ᵥ v2) + zeta4 q * (star v2 ⬝ᵥ W *ᵥ v0) +
          (star (zeta4 q) * star (zeta4 q)) * (star v1 ⬝ᵥ W *ᵥ v2) +
          (zeta4 q * zeta4 q) * (star v2 ⬝ᵥ W *ᵥ v1) := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul, star_star,
          add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have h1 := hz_norm q
        have h2 : zeta4 q * star (zeta4 q) = 1 := by rw [mul_comm]; exact h1
        linear_combination (star v1 ⬝ᵥ W *ᵥ v1) * h1 + (star v2 ⬝ᵥ W *ᵥ v2) * h2
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, hz1, hz1s, hz2, hz2s, zero_mul,
        add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hre := congrArg Complex.re hsum_eq
    rw [Complex.re_sum] at hre
    have h4 : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
    rw [h4, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re] at hre
    have h3_nn : 0 ≤ (star v0 ⬝ᵥ W *ᵥ v0).re + (star v1 ⬝ᵥ W *ᵥ v1).re + (star v2 ⬝ᵥ W *ᵥ v2).re := by
      linarith
    have hv0_re : (star v0 ⬝ᵥ W *ᵥ v0).re = (star uz ⬝ᵥ WL *ᵥ uz).re +
        ‖lam * μ‖ ^ 2 * (W (ik, jk) (ik, jk)).re + 2 * ((lam * μ) * (star uz ⬝ᵥ f)).re := by
      dsimp only [v0]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, star_add, star_smul, add_dotProduct, dotProduct_add,
        dotProduct_add, smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hWL_eq, hf_eq]
      have hoo : star (Pi.single (ik, jk) (1 : ℂ)) ⬝ᵥ W *ᵥ Pi.single (ik, jk) 1 = W (ik, jk) (ik, jk) := by
        simp [dotProduct, mulVec, Pi.single_apply]
      have hsym : star (Pi.single (ik, jk) (1 : ℂ)) ⬝ᵥ W *ᵥ (fun p => uE p.1 * zE p.2) =
          star (star uz ⬝ᵥ f) := by
        rw [← hf_eq, dotProduct_mulVec, ← hW.1.eq, ← star_mulVec, dot_conj_symm_any, hW.1.eq]
      rw [hoo, hsym]
      have hcross : (star (lam * μ) * star (star uz ⬝ᵥ f)).re = ((lam * μ) * (star uz ⬝ᵥ f)).re := by
        rw [← star_mul, mul_comm, Complex.star_def, Complex.conj_re]
      have hsq : (star (lam * μ) * ((lam * μ) * W (ik, jk) (ik, jk))).re =
          ‖lam * μ‖ ^ 2 * (W (ik, jk) (ik, jk)).re := by
        rw [← mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      simp only [Complex.add_re, hcross, hsq]; ring
    have hv1_re : (star v1 ⬝ᵥ W *ᵥ v1).re = ‖lam‖ ^ 2 * (star z ⬝ᵥ K *ᵥ z).re := by
      dsimp only [v1]
      rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hK_eq, ← mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    have hv2_re : (star v2 ⬝ᵥ W *ᵥ v2).re = ‖μ‖ ^ 2 * (star u ⬝ᵥ J *ᵥ u).re := by
      dsimp only [v2]
      rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hJ_eq, ← mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    linarith
  -- Choose adverse phase `c` (`‖c‖ = 1`) with `c * (star uz ⬝ᵥ f) = -‖star uz ⬝ᵥ f‖`, optimize `|lam|, |μ|`!
  let F : ℝ := ‖star uz ⬝ᵥ f‖
  let a0 : ℝ := (star uz ⬝ᵥ WL *ᵥ uz).re
  let b0 : ℝ := (W (ik, jk) (ik, jk)).re
  let j0 : ℝ := (star u ⬝ᵥ J *ᵥ u).re
  let k0 : ℝ := (star z ⬝ᵥ K *ᵥ z).re
  have ha0 : 0 ≤ a0 := by dsimp only [a0]; rw [← hWL_eq]; exact hW.2 uE zE
  have hb0 : 0 ≤ b0 := by
    have h := hW.2 ei ej
    have heq : (fun p : Fin (n + 1) × Fin (m + 1) => ei p.1 * ej p.2) =
        Pi.single (ik, jk) (1 : ℂ) := by
      funext ⟨i, j⟩; by_cases hi : i = ik <;> by_cases hj : j = jk <;> simp [ei, ej, hi, hj]
    rw [heq] at h; simpa [b0, dotProduct, mulVec, Pi.single_apply] using h
  have hj0 : 0 ≤ j0 := by dsimp only [j0]; rw [← hJ_eq]; exact hW.2 uE ej
  have hk0 : 0 ≤ k0 := by dsimp only [k0]; rw [← hK_eq]; exact hW.2 ei zE
  -- Choose `c : ℂ` with `‖c‖ = 1` and `(c * (star uz ⬝ᵥ f)).re = -F`!
  obtain ⟨c, hc_norm, hc_re⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ (c * (star uz ⬝ᵥ f)).re = -F := by
    by_cases hF : F = 0
    · exact ⟨1, by simp, by
        have h0 : star uz ⬝ᵥ f = 0 := norm_eq_zero.mp hF
        simp [h0, hF]⟩
    · refine ⟨-(star (star uz ⬝ᵥ f) / (F : ℂ)), ?_, ?_⟩
      · rw [norm_neg, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self hF]
      · rw [neg_mul, div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          ← Complex.ofReal_div, sq, mul_div_cancel_right₀ _ hF, Complex.neg_re, Complex.ofReal_re]
  -- For any `δ > 0` and any `s : ℝ`, `0 ≤ a0 + s² b0 + 2 s (√((j0 + δ)(k0 + δ)) - F)`!
  have hdisc (δ : ℝ) (hδ : 0 < δ) : F - Real.sqrt ((j0 + δ) * (k0 + δ)) ≤ Real.sqrt (b0 * a0) := by
    have hq_all (s : ℝ) (hs : 0 ≤ s) :
        0 ≤ a0 + s ^ 2 * b0 + 2 * s * (Real.sqrt ((j0 + δ) * (k0 + δ)) - F) := by
      let rj : ℝ := Real.sqrt (j0 + δ)
      let rk : ℝ := Real.sqrt (k0 + δ)
      have hrj : 0 < rj := Real.sqrt_pos.mpr (by linarith)
      have hrk : 0 < rk := Real.sqrt_pos.mpr (by linarith)
      let lam : ℂ := ((Real.sqrt (s * (rj / rk)) : ℝ) : ℂ) * c
      let μ : ℂ := ((Real.sqrt (s * (rk / rj)) : ℝ) : ℂ)
      have hlam_norm : ‖lam‖ ^ 2 = s * (rj / rk) := by
        dsimp only [lam]
        rw [norm_mul, hc_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (by positivity)]
      have hμ_norm : ‖μ‖ ^ 2 = s * (rk / rj) := by
        dsimp only [μ]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
      have hprod : lam * μ = (s : ℂ) * c := by
        dsimp only [lam, μ]
        have hmul : Real.sqrt (s * (rj / rk)) * Real.sqrt (s * (rk / rj)) = s := by
          rw [← Real.sqrt_mul (by positivity)]
          have h1 : s * (rj / rk) * (s * (rk / rj)) = s ^ 2 := by field_simp [hrj.ne', hrk.ne']
          rw [h1, Real.sqrt_sq hs]
        calc (((Real.sqrt (s * (rj / rk)) : ℝ) : ℂ) * c) * ((Real.sqrt (s * (rk / rj)) : ℝ) : ℂ)
            = (((Real.sqrt (s * (rj / rk)) * Real.sqrt (s * (rk / rj)) : ℝ) : ℂ)) * c := by push_cast; ring
          _ = (s : ℂ) * c := by rw [hmul]
      have h := hquad_ineq lam μ
      rw [hprod, norm_mul, hc_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hs,
        mul_assoc, Complex.re_ofReal_mul, hc_re, hlam_norm, hμ_norm] at h
      have hjk_le : s * (rj / rk) * k0 + s * (rk / rj) * j0 ≤ 2 * s * Real.sqrt ((j0 + δ) * (k0 + δ)) := by
        have h1 : k0 ≤ rk ^ 2 := by rw [Real.sq_sqrt (by linarith)]; linarith
        have h2 : j0 ≤ rj ^ 2 := by rw [Real.sq_sqrt (by linarith)]; linarith
        have h3 : rj * rk = Real.sqrt ((j0 + δ) * (k0 + δ)) := (Real.sqrt_mul (by linarith) _).symm
        have h4 : s * (rj / rk) * k0 ≤ s * (rj * rk) := by
          have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ s * (rj / rk) by positivity)
          have heq : s * (rj / rk) * rk ^ 2 = s * (rj * rk) := by field_simp [hrk.ne']
          linarith only [this, heq]
        have h5 : s * (rk / rj) * j0 ≤ s * (rj * rk) := by
          have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ s * (rk / rj) by positivity)
          have heq : s * (rk / rj) * rj ^ 2 = s * (rj * rk) := by field_simp [hrj.ne']
          linarith only [this, heq]
        rw [← h3]; linarith only [h4, h5]
      linarith
    -- Apply `hq_all` to deduce `F - √((j0+δ)(k0+δ)) ≤ √(b0 * a0)`!
    by_cases hneg : F - Real.sqrt ((j0 + δ) * (k0 + δ)) ≤ 0
    · exact hneg.trans (Real.sqrt_nonneg _)
    · push Not at hneg
      have hsq : (F - Real.sqrt ((j0 + δ) * (k0 + δ))) ^ 2 ≤ b0 * a0 := by
        rcases hb0.eq_or_lt with hb_eq | hb_pos
        · exfalso
          have h := hq_all ((a0 + 1) / (2 * (F - Real.sqrt ((j0 + δ) * (k0 + δ))))) (by positivity)
          rw [← hb_eq, mul_zero, add_zero] at h
          have hcancel : 2 * ((a0 + 1) / (2 * (F - Real.sqrt ((j0 + δ) * (k0 + δ))))) *
              (Real.sqrt ((j0 + δ) * (k0 + δ)) - F) = -(a0 + 1) := by
            field_simp [hneg.ne']; ring
          linarith
        · have h := hq_all ((F - Real.sqrt ((j0 + δ) * (k0 + δ))) / b0) (div_nonneg hneg.le hb_pos.le)
          have hmul := mul_le_mul_of_nonneg_left h hb_pos.le
          have hid : b0 * (a0 + ((F - Real.sqrt ((j0 + δ) * (k0 + δ))) / b0) ^ 2 * b0 +
              2 * ((F - Real.sqrt ((j0 + δ) * (k0 + δ))) / b0) * (Real.sqrt ((j0 + δ) * (k0 + δ)) - F)) =
              b0 * a0 - (F - Real.sqrt ((j0 + δ) * (k0 + δ))) ^ 2 := by
            field_simp [hb_pos.ne']; ring
          linarith
      exact Real.le_sqrt_of_sq_le hsq
  -- Let `δ ↓ 0` using `√((j0 + δ)(k0 + δ)) ≤ √(j0 k0) + √(δ(j0 + k0 + δ))`!
  apply le_of_forall_pos_le_add
  intro ε hε
  let M_lin : ℝ := j0 + k0 + 1
  have hM_pos : 0 < M_lin := by dsimp only [M_lin]; linarith
  let δ : ℝ := min 1 (ε ^ 2 / M_lin)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (sq_pos_of_pos hε) hM_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_err : δ * (j0 + k0 + δ) ≤ ε ^ 2 := by
    have h1 : δ ≤ ε ^ 2 / M_lin := min_le_right _ _
    have h2 : j0 + k0 + δ ≤ M_lin := by dsimp only [M_lin]; linarith
    calc δ * (j0 + k0 + δ) ≤ (ε ^ 2 / M_lin) * M_lin :=
          mul_le_mul h1 h2 (by linarith) (div_nonneg (sq_nonneg ε) hM_pos.le)
      _ = ε ^ 2 := div_mul_cancel₀ _ hM_pos.ne'
  have hsqrt_add : Real.sqrt ((j0 + δ) * (k0 + δ)) ≤ Real.sqrt (j0 * k0) + ε := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h1 : (j0 + δ) * (k0 + δ) = j0 * k0 + δ * (j0 + k0 + δ) := by ring
    have h2 : Real.sqrt (j0 * k0) ^ 2 = j0 * k0 := Real.sq_sqrt (mul_nonneg hj0 hk0)
    nlinarith [h1, h2, hδ_err, mul_nonneg (Real.sqrt_nonneg (j0 * k0)) hε.le]
  linarith [hdisc δ hδ_pos, hsqrt_add]

/-- Kronecker product of two PSD matrices is PSD. -/
lemma kronecker_posSemidef {n m : ℕ} {J : Sq n} {K : Sq m}
    (hJ : J.PosSemidef) (hK : K.PosSemidef) : (J ⊗ₖ K).PosSemidef := by
  obtain ⟨r1, v1, hv1⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hJ
  obtain ⟨r2, v2, hv2⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hK
  have hsum : (∑ i : Fin r1, vecMulVec (v1 i) (star (v1 i))) ⊗ₖ
      (∑ j : Fin r2, vecMulVec (v2 j) (star (v2 j))) =
      ∑ i : Fin r1, ∑ j : Fin r2, vecMulVec (v1 i) (star (v1 i)) ⊗ₖ vecMulVec (v2 j) (star (v2 j)) := by
    ext p q; simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  rw [hv1, hv2, hsum]
  refine Matrix.posSemidef_sum Finset.univ fun i _ => Matrix.posSemidef_sum Finset.univ fun j _ => ?_
  have h1 : vecMulVec (v1 i) (star (v1 i)) ⊗ₖ vecMulVec (v2 j) (star (v2 j)) =
      vecMulVec (fun p : Fin n × Fin m => v1 i p.1 * v2 j p.2)
        (star fun p : Fin n × Fin m => v1 i p.1 * v2 j p.2) := by
    ext p q; simp [kroneckerMap_apply, vecMulVec_apply, star_mul]; ring
  rw [h1]; exact posSemidef_vecMulVec_self_star _

/-- Helper: `√(a + δ) ≤ √a + √δ` for `a ≥ 0, δ ≥ 0`. -/
lemma sqrt_add_le {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) :
    Real.sqrt (a + δ) ≤ Real.sqrt a + Real.sqrt δ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hδ, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg δ)]

/-- Perturbed Schur-complement step for `schur_ineq_149` (`PROOF_v149 §3`): for every `ε, η > 0`,
`Re ⟨f, X f⟩ ≤ (1 + ε) ((n_neg * w + η) * c0) + (1 + ε⁻¹) Re Tr((J ⊗ K) X)`. -/
private lemma schur_pert_149 {n m : ℕ} {W : State (n + 1) (m + 1)} (hW : IsProductPositive W)
    {n_neg v w c0 : ℝ} (hn : 0 < n_neg) (hw0 : 0 ≤ w)
    (ik : Fin (n + 1)) (jk : Fin (m + 1))
    {Z : Fin (n + 1) × Fin (m + 1) → ℂ} (hR_psd : (W + (n_neg : ℂ) • vecMulVec Z (star Z)).PosSemidef)
    {Z' : Fin n × Fin m → ℂ}
    (hZ_L : ∀ p : Fin n × Fin m, Z (ik.succAbove p.1, jk.succAbove p.2) = (Real.sqrt (1 - v) : ℂ) * Z' p)
    (hZ_o : Z (ik, jk) = (Real.sqrt v : ℂ))
    (hWo : (W (ik, jk) (ik, jk)).re = n_neg * w)
    {X : State n m}
    (hc0_eq : c0 = (Matrix.of (fun p q : Fin n × Fin m => W (ik.succAbove p.1, jk.succAbove p.2)
      (ik.succAbove q.1, jk.succAbove q.2)) * X).trace.re)
    (hIH_X : ∀ V : State n m, IsProductPositive V →
      (∃ (m_neg : ℝ) (zV : Fin n × Fin m → ℂ), 0 ≤ m_neg ∧ (V + (m_neg : ℂ) • vecMulVec zV (star zV)).PosSemidef) →
      0 ≤ (V * X).trace.re)
    {J : Sq n} (hJ_eq : J = fun a c => W (ik.succAbove a, jk) (ik.succAbove c, jk)) (hJ_psd : J.PosSemidef)
    {K : Sq m} (hK_eq : K = fun b d => W (ik, jk.succAbove b) (ik, jk.succAbove d)) (hK_psd : K.PosSemidef)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    (star (fun p : Fin n × Fin m => W (ik.succAbove p.1, jk.succAbove p.2) (ik, jk)) ⬝ᵥ
      X *ᵥ (fun p : Fin n × Fin m => W (ik.succAbove p.1, jk.succAbove p.2) (ik, jk))).re ≤
      (1 + ε) * ((n_neg * w + η) * c0) + (1 + ε⁻¹) * ((J ⊗ₖ K) * X).trace.re := by
  subst hJ_eq; subst hK_eq
  let emb : Fin n × Fin m → Fin (n + 1) × Fin (m + 1) := fun p => (ik.succAbove p.1, jk.succAbove p.2)
  let WL : State n m := fun p q => W (emb p) (emb q)
  let f : Fin n × Fin m → ℂ := fun p => W (emb p) (ik, jk)
  let J : Sq n := fun a c => W (ik.succAbove a, jk) (ik.succAbove c, jk)
  let K : Sq m := fun b d => W (ik, jk.succAbove b) (ik, jk.succAbove d)
  have hJK_psd : (J ⊗ₖ K).PosSemidef := kronecker_posSemidef hJ_psd hK_psd
  let A : ℝ := n_neg * w + η
  have hA_pos : 0 < A := by dsimp only [A]; nlinarith only [mul_nonneg hn.le hw0, hη]
  let Wp : State n m := WL + (((ε * A)⁻¹ : ℝ) : ℂ) • (J ⊗ₖ K) -
    ((((1 + ε) * A)⁻¹ : ℝ) : ℂ) • vecMulVec f (star f)
  have hWp_bp : IsProductPositive Wp := by
    refine ⟨?_, fun u z => ?_⟩
    · have hWLh : WL.IsHermitian := by ext p q; rw [conjTranspose_apply]; exact congrFun (congrFun hW.1.eq _) _
      dsimp only [Wp]
      simp only [IsHermitian, conjTranspose_sub, conjTranspose_add, conjTranspose_smul,
        hWLh.eq, hJK_psd.isHermitian.eq, (posSemidef_vecMulVec_self_star f).isHermitian.eq,
        Complex.star_def, Complex.conj_ofReal]
    · let uz : Fin n × Fin m → ℂ := fun p => u p.1 * z p.2
      have hrect := rect_phase_test hW ik jk u z
      dsimp only at hrect; rw [hWo] at hrect
      have hWL_nn : 0 ≤ (star uz ⬝ᵥ WL *ᵥ uz).re := by
        let uE : Fin (n + 1) → ℂ := ik.insertNth (0 : ℂ) u
        let zE : Fin (m + 1) → ℂ := jk.insertNth (0 : ℂ) z
        have heq : (star uz ⬝ᵥ WL *ᵥ uz) = star (fun p => uE p.1 * zE p.2) ⬝ᵥ W *ᵥ (fun p => uE p.1 * zE p.2) := by
          simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, WL, emb, uz]
          symm; rw [Fin.sum_univ_succAbove _ ik]
          simp only [uE, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_mul,
            star_zero, Finset.sum_const_zero, zero_add]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fin.sum_univ_succAbove _ jk]
          simp only [zE, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zero,
            star_zero, zero_mul, zero_add]
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 1; rw [Fin.sum_univ_succAbove _ ik]
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_mul, mul_zero,
            Finset.sum_const_zero, zero_add]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Fin.sum_univ_succAbove _ jk]
          simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zero, zero_add]
        rw [heq]; exact hW.2 uE zE
      have hJ_nn : 0 ≤ (star u ⬝ᵥ J *ᵥ u).re := (Complex.nonneg_iff.mp (hJ_psd.dotProduct_mulVec_nonneg u)).1
      have hK_nn : 0 ≤ (star z ⬝ᵥ K *ᵥ z).re := (Complex.nonneg_iff.mp (hK_psd.dotProduct_mulVec_nonneg z)).1
      have hJK_q : (star uz ⬝ᵥ (J ⊗ₖ K) *ᵥ uz).re = (star u ⬝ᵥ J *ᵥ u).re * (star z ⬝ᵥ K *ᵥ z).re := by
        have h1 : star uz ⬝ᵥ (J ⊗ₖ K) *ᵥ uz = (star u ⬝ᵥ J *ᵥ u) * (star z ⬝ᵥ K *ᵥ z) := by
          have hL : star uz ⬝ᵥ (J ⊗ₖ K) *ᵥ uz =
              ∑ a : Fin n, ∑ b : Fin m, ∑ c : Fin n, ∑ d : Fin m,
                (star (u a) * (J a c * u c)) * (star (z b) * (K b d * z d)) := by
            simp only [uz, dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, star_mul,
              kronecker_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
          have hR : (star u ⬝ᵥ J *ᵥ u) * (star z ⬝ᵥ K *ᵥ z) =
              ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin m, ∑ d : Fin m,
                (star (u a) * (J a c * u c)) * (star (z b) * (K b d * z d)) := by
            calc (star u ⬝ᵥ J *ᵥ u) * (star z ⬝ᵥ K *ᵥ z)
                = (∑ a : Fin n, ∑ c : Fin n, star (u a) * (J a c * u c)) *
                    (∑ b : Fin m, ∑ d : Fin m, star (z b) * (K b d * z d)) := by
                  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
              _ = ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin m, ∑ d : Fin m,
                    (star (u a) * (J a c * u c)) * (star (z b) * (K b d * z d)) := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
          rw [hL, hR]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
        have hJr : star u ⬝ᵥ J *ᵥ u = ((star u ⬝ᵥ J *ᵥ u).re : ℂ) := qform_real hJ_psd.isHermitian u
        have hKr : star z ⬝ᵥ K *ᵥ z = ((star z ⬝ᵥ K *ᵥ z).re : ℂ) := qform_real hK_psd.isHermitian z
        calc (star uz ⬝ᵥ (J ⊗ₖ K) *ᵥ uz).re
            = (((star u ⬝ᵥ J *ᵥ u).re : ℂ) * ((star z ⬝ᵥ K *ᵥ z).re : ℂ)).re := by rw [h1, ← hJr, ← hKr]
          _ = (star u ⬝ᵥ J *ᵥ u).re * (star z ⬝ᵥ K *ᵥ z).re := by rw [← Complex.ofReal_mul, Complex.ofReal_re]
      have hf_q : (star uz ⬝ᵥ vecMulVec f (star f) *ᵥ uz).re = ‖star uz ⬝ᵥ f‖ ^ 2 := by
        have h1 : star uz ⬝ᵥ vecMulVec f (star f) *ᵥ uz = (star uz ⬝ᵥ f) * star (star uz ⬝ᵥ f) := by
          rw [← dot_conj_symm_any uz f]
          simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply]
          calc ∑ p, star (uz p) * ∑ q, f p * star (f q) * uz q
              = ∑ p, ∑ q, (star (uz p) * f p) * (star (f q) * uz q) := by
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
            _ = (∑ p, star (uz p) * f p) * (∑ q, star (f q) * uz q) := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
        rw [h1, mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      change 0 ≤ (star uz ⬝ᵥ Wp *ᵥ uz).re
      dsimp only [Wp]
      rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hJK_q, hf_q]
      let P1 := Real.sqrt (n_neg * w * (star uz ⬝ᵥ WL *ᵥ uz).re)
      let Q1 := Real.sqrt ((star u ⬝ᵥ J *ᵥ u).re * (star z ⬝ᵥ K *ᵥ z).re)
      have hP1sq : P1 ^ 2 = n_neg * w * (star uz ⬝ᵥ WL *ᵥ uz).re := Real.sq_sqrt (mul_nonneg (mul_nonneg hn.le hw0) hWL_nn)
      have hQ1sq : Q1 ^ 2 = (star u ⬝ᵥ J *ᵥ u).re * (star z ⬝ᵥ K *ᵥ z).re := Real.sq_sqrt (mul_nonneg hJ_nn hK_nn)
      have hsq_le : ‖star uz ⬝ᵥ f‖ ^ 2 ≤ (P1 + Q1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hrect 2
      have hwcs : ε * (P1 + Q1) ^ 2 ≤ (1 + ε) * (ε * P1 ^ 2 + Q1 ^ 2) := by
        nlinarith only [sq_nonneg (ε * P1 - Q1)]
      have hP1A : P1 ^ 2 ≤ A * (star uz ⬝ᵥ WL *ᵥ uz).re := by
        rw [hP1sq]; dsimp only [A]; nlinarith only [hWL_nn, hη]
      have hcomb : ε * ‖star uz ⬝ᵥ f‖ ^ 2 ≤ (1 + ε) * (ε * A * (star uz ⬝ᵥ WL *ᵥ uz).re + Q1 ^ 2) := by
        nlinarith only [mul_le_mul_of_nonneg_left hsq_le hε.le, hwcs,
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP1A hε.le) (show 0 ≤ 1 + ε by linarith only [hε])]
      have hdiv := div_le_div_of_nonneg_right hcomb (show 0 ≤ ε * ((1 + ε) * A) by positivity)
      have h1pe_ne : 1 + ε ≠ 0 := by linarith only [hε]
      have hL_eq : ε * ‖star uz ⬝ᵥ f‖ ^ 2 / (ε * ((1 + ε) * A)) = ((1 + ε) * A)⁻¹ * ‖star uz ⬝ᵥ f‖ ^ 2 := by
        field_simp [hε.ne', hA_pos.ne', h1pe_ne]
      have hR_eq : (1 + ε) * (ε * A * (star uz ⬝ᵥ WL *ᵥ uz).re + Q1 ^ 2) / (ε * ((1 + ε) * A)) =
          (star uz ⬝ᵥ WL *ᵥ uz).re + (ε * A)⁻¹ * Q1 ^ 2 := by
        field_simp [hε.ne', hA_pos.ne', h1pe_ne]
      rw [hL_eq, hR_eq, hQ1sq] at hdiv; linarith only [hdiv]
  have hWp_one : ∃ (m_neg : ℝ) (zV : Fin n × Fin m → ℂ),
      0 ≤ m_neg ∧ (Wp + (m_neg : ℂ) • vecMulVec zV (star zV)).PosSemidef := by
    let zS : Fin n × Fin m → ℂ := (Real.sqrt (1 - v) : ℂ) • Z' - (((Real.sqrt v * A⁻¹ : ℝ)) : ℂ) • f
    refine ⟨n_neg, zS, hn.le, ?_⟩
    have hschur_psd : (WL - ((A⁻¹ : ℝ) : ℂ) • vecMulVec f (star f) +
        (n_neg : ℂ) • vecMulVec zS (star zS)).PosSemidef := by
      have hH : (WL - ((A⁻¹ : ℝ) : ℂ) • vecMulVec f (star f) +
          (n_neg : ℂ) • vecMulVec zS (star zS)).IsHermitian := by
        have hWLh : WL.IsHermitian := by ext p q; rw [conjTranspose_apply]; exact congrFun (congrFun hW.1.eq _) _
        simp only [IsHermitian, conjTranspose_add, conjTranspose_sub, conjTranspose_smul,
          hWLh.eq, (posSemidef_vecMulVec_self_star f).isHermitian.eq,
          (posSemidef_vecMulVec_self_star zS).isHermitian.eq, Complex.star_def, Complex.conj_ofReal]
      rw [posSemidef_iff_dotProduct_mulVec]
      refine ⟨hH, fun x => ?_⟩
      let cO : ℂ := -(((A⁻¹ : ℝ) : ℂ) * (star f ⬝ᵥ x))
      let xL : Fin (n + 1) × Fin (m + 1) → ℂ :=
        (∑ p : Fin n × Fin m, (x p) • Pi.single (emb p) 1) + cO • Pi.single (ik, jk) 1
      have hxL_emb (p : Fin n × Fin m) : xL (emb p) = x p := by
        dsimp only [xL]
        have hne : emb p ≠ (ik, jk) := fun h => Fin.succAbove_ne ik p.1 (congrArg Prod.fst h)
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          hne, ↓reduceIte, mul_zero, add_zero]
        rw [Finset.sum_eq_single p (fun q _ hqp => by
          have hq : emb p ≠ emb q := fun h => hqp (Prod.ext
            (Fin.succAbove_right_injective (congrArg Prod.fst h))
            (Fin.succAbove_right_injective (congrArg Prod.snd h))).symm
          simp [hq]) (fun h => absurd (mem_univ p) h)]
        simp
      have hxL_o : xL (ik, jk) = cO := by
        dsimp only [xL]
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          ↓reduceIte, mul_one]
        have h0 : ∑ p : Fin n × Fin m, x p * (if (ik, jk) = emb p then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun p _ => by
            have hne : (ik, jk) ≠ emb p := fun h => Fin.succAbove_ne ik p.1 (congrArg Prod.fst h).symm
            simp [hne]
        rw [h0, zero_add]
      have hxL_row (b : Fin m) : xL (ik, jk.succAbove b) = 0 := by
        dsimp only [xL]
        have hne1 : (ik, jk.succAbove b) ≠ (ik, jk) := fun h => Fin.succAbove_ne jk b (congrArg Prod.snd h)
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          hne1, ↓reduceIte, mul_zero, add_zero]
        exact Finset.sum_eq_zero fun p _ => by
          have hne2 : (ik, jk.succAbove b) ≠ emb p := fun h => Fin.succAbove_ne ik p.1 (congrArg Prod.fst h).symm
          simp [hne2]
      have hxL_col (a : Fin n) : xL (ik.succAbove a, jk) = 0 := by
        dsimp only [xL]
        have hne1 : (ik.succAbove a, jk) ≠ (ik, jk) := fun h => Fin.succAbove_ne ik a (congrArg Prod.fst h)
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          hne1, ↓reduceIte, mul_zero, add_zero]
        exact Finset.sum_eq_zero fun p _ => by
          have hne2 : (ik.succAbove a, jk) ≠ emb p := fun h => Fin.succAbove_ne jk p.2 (congrArg Prod.snd h).symm
          simp [hne2]
      have hsum_xL (g : Fin (n + 1) × Fin (m + 1) → ℂ)
          (hr : ∀ b : Fin m, g (ik, jk.succAbove b) = 0)
          (hc : ∀ a : Fin n, g (ik.succAbove a, jk) = 0) :
          ∑ p : Fin (n + 1) × Fin (m + 1), g p = g (ik, jk) + ∑ p : Fin n × Fin m, g (emb p) := by
        rw [Fintype.sum_prod_type, Fin.sum_univ_succAbove _ ik, Fin.sum_univ_succAbove _ jk]
        have h1 : ∑ b : Fin m, g (ik, jk.succAbove b) = 0 := Finset.sum_eq_zero fun b _ => hr b
        rw [h1, add_zero]; congr 1; rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => by rw [Fin.sum_univ_succAbove _ jk, hc a, zero_add]
      have hZxL : star Z ⬝ᵥ xL = star zS ⬝ᵥ x := by
        rw [dotProduct, hsum_xL _ (fun b => by simp [hxL_row b]) (fun a => by simp [hxL_col a])]
        simp only [Pi.star_apply, hxL_o, hxL_emb, hZ_o, Complex.star_def, Complex.conj_ofReal]
        have hterm1 : (Real.sqrt v : ℂ) * cO =
            ∑ p : Fin n × Fin m, -(((Real.sqrt v * A⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (f p) * x p)) := by
          dsimp only [cO]; rw [dotProduct, mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun p _ => by simp only [Pi.star_apply, Complex.star_def]; push_cast; ring
        have hterm2 : ∑ p : Fin n × Fin m, (starRingEnd ℂ) (Z (emb p)) * x p =
            ∑ p : Fin n × Fin m, ((Real.sqrt (1 - v) : ℝ) : ℂ) * ((starRingEnd ℂ) (Z' p) * x p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          have hZL : Z (emb p) = (Real.sqrt (1 - v) : ℂ) * Z' p := hZ_L p
          rw [hZL, map_mul, Complex.conj_ofReal]; ring
        rw [hterm1, hterm2, ← Finset.sum_add_distrib]
        dsimp only [zS]; rw [dotProduct]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [Pi.star_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def,
          map_sub, map_mul, Complex.conj_ofReal]; push_cast; ring
      have hWxL : star xL ⬝ᵥ (W + (η : ℂ) • vecMulVec (Pi.single (ik, jk) 1) (star (Pi.single (ik, jk) 1))) *ᵥ xL =
          star x ⬝ᵥ (WL - ((A⁻¹ : ℝ) : ℂ) • vecMulVec f (star f)) *ᵥ x := by
        have hW_exp : star xL ⬝ᵥ W *ᵥ xL = star x ⬝ᵥ WL *ᵥ x +
            star cO * cO * W (ik, jk) (ik, jk) +
            cO * (star x ⬝ᵥ f) + star cO * (star f ⬝ᵥ x) := by
          rw [dotProduct, hsum_xL _ (fun b => by simp [hxL_row b]) (fun a => by simp [hxL_col a])]
          have hmul_row (q : Fin (n + 1) × Fin (m + 1)) :
              (W *ᵥ xL) q = W q (ik, jk) * cO + ∑ p : Fin n × Fin m, W q (emb p) * x p := by
            rw [mulVec, dotProduct, hsum_xL _ (fun b => by simp [hxL_row b]) (fun a => by simp [hxL_col a])]
            simp only [hxL_o, hxL_emb]
          simp only [Pi.star_apply, hxL_o, hxL_emb, hmul_row, mul_add, Finset.sum_add_distrib]
          have h1 : ∑ p : Fin n × Fin m, star (x p) * (W (emb p) (ik, jk) * cO) = cO * (star x ⬝ᵥ f) := by
            rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by simp only [f, Pi.star_apply]; ring
          have h2 : ∑ p : Fin n × Fin m, star cO * (W (ik, jk) (emb p) * x p) = star cO * (star f ⬝ᵥ x) := by
            rw [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
            have hsym : W (ik, jk) (emb p) = star (f p) := by
              have := congrFun (congrFun hW.1.eq (ik, jk)) (emb p); simpa [f, conjTranspose_apply] using this.symm
            rw [hsym]; simp only [Pi.star_apply]
          rw [Finset.mul_sum, h1, h2]
          have h3 : ∑ p : Fin n × Fin m, star (x p) * ∑ q : Fin n × Fin m, W (emb p) (emb q) * x q =
              star x ⬝ᵥ WL *ᵥ x := rfl
          rw [h3]; ring
        have hη_exp : star xL ⬝ᵥ ((η : ℂ) • vecMulVec (Pi.single (ik, jk) 1) (star (Pi.single (ik, jk) 1))) *ᵥ xL =
            (η : ℂ) * (star cO * cO) := by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
          congr 1; simp [dotProduct, mulVec, vecMulVec_apply, Pi.single_apply, hxL_o]
        have hWo_c : W (ik, jk) (ik, jk) = ((n_neg * w : ℝ) : ℂ) := by
          have him : (W (ik, jk) (ik, jk)).im = 0 := by
            have h := congrArg Complex.im (congrFun (congrFun hW.1.eq (ik, jk)) (ik, jk))
            simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith only [h]
          exact Complex.ext (by simp [hWo]) (by simp [him])
        have hf_q : star x ⬝ᵥ vecMulVec f (star f) *ᵥ x = (star x ⬝ᵥ f) * (star f ⬝ᵥ x) := by
          simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply]
          calc ∑ p, star (x p) * ∑ q, f p * star (f q) * x q
              = ∑ p, ∑ q, (star (x p) * f p) * (star (f q) * x q) := by
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
            _ = (∑ p, star (x p) * f p) * (∑ q, star (f q) * x q) := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
        rw [Matrix.add_mulVec, dotProduct_add, hW_exp, hη_exp, hWo_c, Matrix.sub_mulVec,
          Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hf_q]
        have hcO_s : star cO = -(((A⁻¹ : ℝ) : ℂ) * (star x ⬝ᵥ f)) := by
          dsimp only [cO]
          rw [star_neg, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
            dot_conj_symm_any x f, star_star, mul_comm]
        have hA_inv : ((A⁻¹ : ℝ) : ℂ) * ((n_neg * w : ℝ) : ℂ) + ((A⁻¹ : ℝ) : ℂ) * (η : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← mul_add]
          change ((A⁻¹ * A : ℝ) : ℂ) = 1
          rw [inv_mul_cancel₀ hA_pos.ne', Complex.ofReal_one]
        rw [hcO_s]; dsimp only [cO]
        linear_combination ((A⁻¹ : ℝ) : ℂ) * (star x ⬝ᵥ f) * (star f ⬝ᵥ x) * hA_inv
      have htot_eq : star x ⬝ᵥ (WL - ((A⁻¹ : ℝ) : ℂ) • vecMulVec f (star f) +
          (n_neg : ℂ) • vecMulVec zS (star zS)) *ᵥ x =
          star xL ⬝ᵥ (W + (n_neg : ℂ) • vecMulVec Z (star Z) +
            (η : ℂ) • vecMulVec (Pi.single (ik, jk) 1) (star (Pi.single (ik, jk) 1))) *ᵥ xL := by
        have hv1 : star x ⬝ᵥ vecMulVec zS (star zS) *ᵥ x = star (star zS ⬝ᵥ x) * (star zS ⬝ᵥ x) := by
          rw [← dot_conj_symm_any zS x]
          simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply]
          calc ∑ p, star (x p) * ∑ q, zS p * star (zS q) * x q
              = ∑ p, ∑ q, (star (x p) * zS p) * (star (zS q) * x q) := by
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
            _ = (∑ p, star (x p) * zS p) * (∑ q, star (zS q) * x q) := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
        have hv2 : star xL ⬝ᵥ vecMulVec Z (star Z) *ᵥ xL = star (star Z ⬝ᵥ xL) * (star Z ⬝ᵥ xL) := by
          rw [← dot_conj_symm_any Z xL]
          simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply]
          calc ∑ p, star (xL p) * ∑ q, Z p * star (Z q) * xL q
              = ∑ p, ∑ q, (star (xL p) * Z p) * (star (Z q) * xL q) := by
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
            _ = (∑ p, star (xL p) * Z p) * (∑ q, star (Z q) * xL q) := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
        rw [Matrix.add_mulVec, dotProduct_add, ← hWxL, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul, hv1, ← hZxL, ← hv2]
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      rw [htot_eq]
      have htot_psd : (W + (n_neg : ℂ) • vecMulVec Z (star Z) +
          (η : ℂ) • vecMulVec (Pi.single (ik, jk) 1) (star (Pi.single (ik, jk) 1))).PosSemidef :=
        hR_psd.add ((posSemidef_vecMulVec_self_star _).smul (by exact_mod_cast hη.le))
      exact htot_psd.dotProduct_mulVec_nonneg xL
    have hdiff_eq : Wp + (n_neg : ℂ) • vecMulVec zS (star zS) =
        (WL - ((A⁻¹ : ℝ) : ℂ) • vecMulVec f (star f) + (n_neg : ℂ) • vecMulVec zS (star zS)) +
        (((ε * A)⁻¹ : ℝ) : ℂ) • (J ⊗ₖ K) +
        (((A⁻¹ - ((1 + ε) * A)⁻¹ : ℝ)) : ℂ) • vecMulVec f (star f) := by
      dsimp only [Wp]; ext p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    have hcoef_nn : 0 ≤ A⁻¹ - ((1 + ε) * A)⁻¹ := by
      have : A ≤ (1 + ε) * A := by nlinarith only [hA_pos, hε]
      exact sub_nonneg.mpr (inv_anti₀ hA_pos this)
    rw [hdiff_eq]
    exact (hschur_psd.add (hJK_psd.smul (by exact_mod_cast (inv_pos.mpr (mul_pos hε hA_pos)).le))).add
      ((posSemidef_vecMulVec_self_star f).smul (by exact_mod_cast hcoef_nn))
  have hnn := hIH_X Wp hWp_bp hWp_one
  dsimp only [Wp] at hnn
  have hWL_tr : (WL * X).trace.re = c0 := hc0_eq.symm
  rw [sub_mul, add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_sub, trace_add, trace_smul,
    trace_smul, smul_eq_mul, smul_eq_mul, Complex.sub_re, Complex.add_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, hWL_tr] at hnn
  have hfX : (vecMulVec f (star f) * X).trace.re = (star f ⬝ᵥ X *ᵥ f).re := by
    rw [Matrix.trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rw [hfX] at hnn
  have hmul := mul_le_mul_of_nonneg_left hnn (show 0 ≤ (1 + ε) * A by positivity)
  have h1 : (1 + ε) * A * (((1 + ε) * A)⁻¹ * (star f ⬝ᵥ X *ᵥ f).re) = (star f ⬝ᵥ X *ᵥ f).re := by
    rw [← mul_assoc, mul_inv_cancel₀ (show (1 + ε) * A ≠ 0 by positivity), one_mul]
  have h2 : (1 + ε) * A * ((ε * A)⁻¹ * ((J ⊗ₖ K) * X).trace.re) = (1 + ε⁻¹) * ((J ⊗ₖ K) * X).trace.re := by
    have : (1 + ε) * A * (ε * A)⁻¹ = 1 + ε⁻¹ := by field_simp [hε.ne', hA_pos.ne']; ring
    rw [← mul_assoc, this]
  have h3 : (1 + ε) * A * (c0 + (ε * A)⁻¹ * ((J ⊗ₖ K) * X).trace.re - ((1 + ε) * A)⁻¹ * (star f ⬝ᵥ X *ᵥ f).re) =
      (1 + ε) * (A * c0) + (1 + ε⁻¹) * ((J ⊗ₖ K) * X).trace.re - (star f ⬝ᵥ X *ᵥ f).re := by
    linear_combination h2 - h1
  linarith only [hmul, h3]

/-- Schur-complement inequality `(1)` (`PROOF_v149 §3`): given `c_0 = Re Tr(W_L X)` and nonnegativity
of `Re Tr(V X)` for every at-most-one-neg BP `V` on `L`, derives the exact corner coupling inequality `(1)`. -/
theorem schur_ineq_149 {n m : ℕ} {W : State (n + 1) (m + 1)} (hW : IsProductPositive W)
    {n_neg t v w d c0 : ℝ} (hn : 0 < n_neg) (ht : 0 < t) (hv0 : 0 < v) (hv1 : v < 1)
    (hw0 : 0 ≤ w) (hd0 : 0 ≤ d) (hc0 : 0 ≤ c0)
    (hC_def : 0 < t ^ 2 + 2 * t)
    (ik : Fin (n + 1)) (jk : Fin (m + 1))
    {Z : Fin (n + 1) × Fin (m + 1) → ℂ} (hR_psd : (W + (n_neg : ℂ) • vecMulVec Z (star Z)).PosSemidef)
    {Z' : Fin n × Fin m → ℂ}
    (hZ_L : ∀ p : Fin n × Fin m, Z (ik.succAbove p.1, jk.succAbove p.2) = (Real.sqrt (1 - v) : ℂ) * Z' p)
    (hZ_o : Z (ik, jk) = (Real.sqrt v : ℂ))
    (hWo : (W (ik, jk) (ik, jk)).re = n_neg * w)
    {X : State n m} (hX_ge : (X - ((t ^ 2 + 2 * t : ℝ) : ℂ) • vecMulVec Z' (star Z')).PosSemidef)
    (hX_le : (((t ^ 2 + 2 * t : ℝ) : ℂ) • (1 : State n m) - X).PosSemidef)
    (hJ_tr : (∑ a : Fin n, (W (ik.succAbove a, jk) (ik.succAbove a, jk)).re) ≤ n_neg * d / t ^ 2)
    (hK_tr : (∑ b : Fin m, (W (ik, jk.succAbove b) (ik, jk.succAbove b)).re) ≤ n_neg * d / t ^ 2)
    (hc0_eq : c0 = (Matrix.of (fun p q : Fin n × Fin m => W (ik.succAbove p.1, jk.succAbove p.2)
      (ik.succAbove q.1, jk.succAbove q.2)) * X).trace.re)
    (hf_dot : ‖star Z' ⬝ᵥ (fun p : Fin n × Fin m => W (ik.succAbove p.1, jk.succAbove p.2) (ik, jk))‖ =
      n_neg * Real.sqrt (v / (1 - v)) * (1 + w))
    (hc0_ub : c0 / n_neg + d ≤ 2 * t * v * (w + v) / (1 - v))
    (hIH_X : ∀ V : State n m, IsProductPositive V →
      (∃ (m_neg : ℝ) (zV : Fin n × Fin m → ℂ), 0 ≤ m_neg ∧ (V + (m_neg : ℂ) • vecMulVec zV (star zV)).PosSemidef) →
      0 ≤ (V * X).trace.re) :
    1 + w ≤ Real.sqrt ((1 - v) / v) *
      (Real.sqrt (w * (2 * t * v * (w + v) / (1 - v) - d) / (t ^ 2 + 2 * t)) + d / t ^ 2) := by
  let emb : Fin n × Fin m → Fin (n + 1) × Fin (m + 1) := fun p => (ik.succAbove p.1, jk.succAbove p.2)
  let f : Fin n × Fin m → ℂ := fun p => W (emb p) (ik, jk)
  let J : Sq n := fun a c => W (ik.succAbove a, jk) (ik.succAbove c, jk)
  let K : Sq m := fun b d => W (ik, jk.succAbove b) (ik, jk.succAbove d)
  let C : ℝ := t ^ 2 + 2 * t
  have hJ_psd : J.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun u => ?_⟩
    · ext a c; rw [conjTranspose_apply]; exact congrFun (congrFun hW.1.eq _) _
    · let uE : Fin (n + 1) → ℂ := ik.insertNth (0 : ℂ) u
      let ej : Fin (m + 1) → ℂ := Pi.single jk (1 : ℂ)
      have hq : star u ⬝ᵥ J *ᵥ u = star (fun p : Fin (n + 1) × Fin (m + 1) => uE p.1 * ej p.2) ⬝ᵥ
          W *ᵥ (fun p => uE p.1 * ej p.2) := by
        simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, ej, Pi.single_apply,
          mul_ite, mul_one, mul_zero, apply_ite star, star_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq', mem_univ, ↓reduceIte]
        rw [Fin.sum_univ_succAbove _ ik]
        simp only [uE, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, star_zero,
          zero_mul, zero_add]
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1; rw [Fin.sum_univ_succAbove _ ik]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zero, zero_add]; rfl
      rw [hq, Complex.nonneg_iff]
      refine ⟨hW.2 uE ej, ?_⟩
      have hst := congrArg Complex.im (herm_dot_comm_any hW.1 (fun p => uE p.1 * ej p.2) (fun p => uE p.1 * ej p.2))
      simp only [Complex.star_def, Complex.conj_im] at hst; linarith only [hst]
  have hK_psd : K.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z => ?_⟩
    · ext b d; rw [conjTranspose_apply]; exact congrFun (congrFun hW.1.eq _) _
    · let zE : Fin (m + 1) → ℂ := jk.insertNth (0 : ℂ) z
      let ei : Fin (n + 1) → ℂ := Pi.single ik (1 : ℂ)
      have hq : star z ⬝ᵥ K *ᵥ z = star (fun p : Fin (n + 1) × Fin (m + 1) => ei p.1 * zE p.2) ⬝ᵥ
          W *ᵥ (fun p => ei p.1 * zE p.2) := by
        simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, ei, Pi.single_apply,
          ite_mul, one_mul, zero_mul, apply_ite star, star_zero, mul_ite, mul_zero]
        symm
        rw [Finset.sum_eq_single ik (fun x _ hx => Finset.sum_eq_zero fun _ _ => by simp [hx])
          (fun h => absurd (mem_univ _) h)]
        simp only [↓reduceIte]
        rw [Fin.sum_univ_succAbove _ jk]
        simp only [zE, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, star_zero,
          zero_mul, zero_add]
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 1
        rw [Finset.sum_eq_single ik (fun x _ hx => Finset.sum_eq_zero fun _ _ => by simp [hx])
          (fun h => absurd (mem_univ _) h)]
        simp only [↓reduceIte]
        rw [Fin.sum_univ_succAbove _ jk]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zero, zero_add]; rfl
      rw [hq, Complex.nonneg_iff]
      refine ⟨hW.2 ei zE, ?_⟩
      have hst := congrArg Complex.im (herm_dot_comm_any hW.1 (fun p => ei p.1 * zE p.2) (fun p => ei p.1 * zE p.2))
      simp only [Complex.star_def, Complex.conj_im] at hst; linarith only [hst]
  have hJK_psd : (J ⊗ₖ K).PosSemidef := kronecker_posSemidef hJ_psd hK_psd
  have hJKX_nn : 0 ≤ ((J ⊗ₖ K) * X).trace.re := by
    have hX_psd : X.PosSemidef := by
      have h1 : X = (X - (C : ℂ) • vecMulVec Z' (star Z')) + (C : ℂ) • vecMulVec Z' (star Z') := by abel
      rw [h1]; exact hX_ge.add ((posSemidef_vecMulVec_self_star Z').smul (by exact_mod_cast hC_def.le))
    exact posSemidef_trace_mul_nonneg hJK_psd hX_psd
  have hsqrt_bound : Real.sqrt (star f ⬝ᵥ X *ᵥ f).re ≤
      Real.sqrt (n_neg * w * c0) + Real.sqrt ((J ⊗ₖ K) * X).trace.re := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    let δ1 : ℝ := (δ / 2) ^ 2
    have hδ1 : 0 < δ1 := sq_pos_of_pos (by linarith only [hδ])
    let P1 : ℝ := n_neg * w * c0 + δ1
    let Q1 : ℝ := ((J ⊗ₖ K) * X).trace.re + δ1
    have hP1 : 0 < P1 := by dsimp only [P1]; nlinarith only [mul_nonneg hn.le hw0, hc0, hδ1]
    have hQ1 : 0 < Q1 := by dsimp only [Q1]; linarith only [hJKX_nn, hδ1]
    let η : ℝ := δ1 / (c0 + 1)
    have hη : 0 < η := div_pos hδ1 (by linarith only [hc0])
    have hη_c0 : (n_neg * w + η) * c0 ≤ P1 := by
      have h1 : η * c0 ≤ δ1 := by
        dsimp only [η]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hc0] : 0 < c0 + 1)]
        nlinarith only [hc0, hδ1]
      dsimp only [P1]; linarith only [h1]
    let ε : ℝ := Real.sqrt (Q1 / P1)
    have hε : 0 < ε := Real.sqrt_pos.mpr (div_pos hQ1 hP1)
    have h1 := schur_pert_149 hW hn hw0 ik jk hR_psd hZ_L hZ_o hWo hc0_eq hIH_X rfl hJ_psd rfl hK_psd hε hη
    have h2 : (1 + ε) * ((n_neg * w + η) * c0) + (1 + ε⁻¹) * ((J ⊗ₖ K) * X).trace.re ≤
        (Real.sqrt P1 + Real.sqrt Q1) ^ 2 := by
      have h3 : (1 + ε) * ((n_neg * w + η) * c0) ≤ (1 + ε) * P1 :=
        mul_le_mul_of_nonneg_left hη_c0 (by linarith only [hε])
      have h4 : (1 + ε⁻¹) * ((J ⊗ₖ K) * X).trace.re ≤ (1 + ε⁻¹) * Q1 :=
        mul_le_mul_of_nonneg_left (by dsimp only [Q1]; linarith only [hδ1]) (by positivity)
      have hε_eq : ε = Real.sqrt Q1 / Real.sqrt P1 := Real.sqrt_div hQ1.le P1
      have h5 : (1 + ε) * P1 + (1 + ε⁻¹) * Q1 = (Real.sqrt P1 + Real.sqrt Q1) ^ 2 := by
        rw [hε_eq]
        have hp : Real.sqrt P1 ^ 2 = P1 := Real.sq_sqrt hP1.le
        have hq : Real.sqrt Q1 ^ 2 = Q1 := Real.sq_sqrt hQ1.le
        have hsp : Real.sqrt P1 ≠ 0 := (Real.sqrt_pos.mpr hP1).ne'
        have hsq : Real.sqrt Q1 ≠ 0 := (Real.sqrt_pos.mpr hQ1).ne'
        field_simp [hsp, hsq]; nlinarith only [hp, hq]
      linarith only [h3, h4, h5]
    have h3 : Real.sqrt (star f ⬝ᵥ X *ᵥ f).re ≤ Real.sqrt P1 + Real.sqrt Q1 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, h1.trans h2⟩
    have h4 : Real.sqrt P1 ≤ Real.sqrt (n_neg * w * c0) + Real.sqrt δ1 :=
      sqrt_add_le (mul_nonneg (mul_nonneg hn.le hw0) hc0) hδ1.le
    have h5 : Real.sqrt Q1 ≤ Real.sqrt ((J ⊗ₖ K) * X).trace.re + Real.sqrt δ1 :=
      sqrt_add_le hJKX_nn hδ1.le
    have h6 : Real.sqrt δ1 = δ / 2 := Real.sqrt_sq (by linarith only [hδ])
    linarith only [h3, h4, h5, h6]
  -- Bound LHS below by `√C * ‖⟨Z', f⟩‖` and RHS above using `c0_ub` and `X ≤ C • I`!
  have hLHS_ge : Real.sqrt C * (n_neg * Real.sqrt (v / (1 - v)) * (1 + w)) ≤
      Real.sqrt (star f ⬝ᵥ X *ᵥ f).re := by
    have h1 : C * ‖star Z' ⬝ᵥ f‖ ^ 2 ≤ (star f ⬝ᵥ X *ᵥ f).re := by
      have hnn := (Complex.nonneg_iff.mp (hX_ge.dotProduct_mulVec_nonneg f)).1
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        Complex.sub_re, Complex.re_ofReal_mul] at hnn
      have hv : (star f ⬝ᵥ vecMulVec Z' (star Z') *ᵥ f).re = ‖star Z' ⬝ᵥ f‖ ^ 2 := by
        have h2 : star f ⬝ᵥ vecMulVec Z' (star Z') *ᵥ f = star (star Z' ⬝ᵥ f) * (star Z' ⬝ᵥ f) := by
          rw [← dot_conj_symm_any Z' f]
          simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply]
          calc ∑ p, star (f p) * ∑ q, Z' p * star (Z' q) * f q
              = ∑ p, ∑ q, (star (f p) * Z' p) * (star (Z' q) * f q) := by
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
            _ = (∑ p, star (f p) * Z' p) * (∑ q, star (Z' q) * f q) := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
        rw [h2, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hv] at hnn; linarith
    rw [← hf_dot]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt hC_def.le]; exact h1
  have hRHS1_le : Real.sqrt (n_neg * w * c0) ≤
      Real.sqrt C * n_neg * Real.sqrt (w * (2 * t * v * (w + v) / (1 - v) - d) / C) := by
    have hsq : n_neg * w * c0 ≤ (Real.sqrt C * n_neg * Real.sqrt (w * (2 * t * v * (w + v) / (1 - v) - d) / C)) ^ 2 := by
      have hc0_le : c0 ≤ n_neg * (2 * t * v * (w + v) / (1 - v) - d) := by
        have := mul_le_mul_of_nonneg_left hc0_ub hn.le
        rw [mul_add, mul_div_cancel₀ _ hn.ne'] at this; linarith
      have harg_nn : 0 ≤ w * (2 * t * v * (w + v) / (1 - v) - d) / C :=
        div_nonneg (mul_nonneg hw0 (by nlinarith [hc0_le, hc0, hn])) hC_def.le
      rw [mul_pow, mul_pow, Real.sq_sqrt hC_def.le, Real.sq_sqrt harg_nn]
      have hrew : C * n_neg ^ 2 * (w * (2 * t * v * (w + v) / (1 - v) - d) / C) =
          n_neg * w * (n_neg * (2 * t * v * (w + v) / (1 - v) - d)) := by
        have hC_ne : C ≠ 0 := hC_def.ne'
        field_simp [hC_ne]
      rw [hrew]; exact mul_le_mul_of_nonneg_left hc0_le (mul_nonneg hn.le hw0)
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hRHS2_le : Real.sqrt ((J ⊗ₖ K) * X).trace.re ≤ Real.sqrt C * n_neg * (d / t ^ 2) := by
    have htr_le : ((J ⊗ₖ K) * X).trace.re ≤ C * (n_neg * d / t ^ 2) ^ 2 := by
      have h1 : ((J ⊗ₖ K) * X).trace.re ≤ C * (J ⊗ₖ K).trace.re := by
        have hnn := posSemidef_trace_mul_nonneg hJK_psd hX_le
        rw [mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul, smul_eq_mul,
          Complex.sub_re, Complex.re_ofReal_mul] at hnn
        linarith only [hnn]
      have htr_JK : (J ⊗ₖ K).trace.re = J.trace.re * K.trace.re := by
        have hJ_im : J.trace.im = 0 := by
          have h := congrArg Complex.im (congrArg Matrix.trace hJ_psd.isHermitian.eq)
          rw [trace_conjTranspose, Complex.star_def, Complex.conj_im] at h; linarith only [h]
        have hK_im : K.trace.im = 0 := by
          have h := congrArg Complex.im (congrArg Matrix.trace hK_psd.isHermitian.eq)
          rw [trace_conjTranspose, Complex.star_def, Complex.conj_im] at h; linarith only [h]
        have htr : (J ⊗ₖ K).trace = J.trace * K.trace := by
          simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, kronecker_apply,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [htr, Complex.mul_re, hJ_im, hK_im, mul_zero, sub_zero]
      have hJ_nn : 0 ≤ J.trace.re := by simpa [Matrix.mul_one] using posSemidef_trace_mul_nonneg hJ_psd PosSemidef.one
      have hK_nn : 0 ≤ K.trace.re := by simpa [Matrix.mul_one] using posSemidef_trace_mul_nonneg hK_psd PosSemidef.one
      have hJ_le : J.trace.re ≤ n_neg * d / t ^ 2 := by simpa [J, Matrix.trace, Matrix.diag, Complex.re_sum] using hJ_tr
      have hK_le : K.trace.re ≤ n_neg * d / t ^ 2 := by simpa [K, Matrix.trace, Matrix.diag, Complex.re_sum] using hK_tr
      have hprod : J.trace.re * K.trace.re ≤ (n_neg * d / t ^ 2) ^ 2 := by
        rw [sq]; exact mul_le_mul hJ_le hK_le hK_nn (by positivity)
      rw [htr_JK] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hprod hC_def.le)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hC_def.le]
    have heq : C * n_neg ^ 2 * (d / t ^ 2) ^ 2 = C * (n_neg * d / t ^ 2) ^ 2 := by ring
    rwa [heq]
  -- Cancel `√C * n_neg > 0` and multiply by `√((1 - v) / v)`!
  have hcomb : Real.sqrt (v / (1 - v)) * (1 + w) ≤
      Real.sqrt (w * (2 * t * v * (w + v) / (1 - v) - d) / C) + d / t ^ 2 := by
    have hfac : 0 < Real.sqrt C * n_neg := mul_pos (Real.sqrt_pos.mpr hC_def) hn
    have htot : Real.sqrt C * n_neg * (Real.sqrt (v / (1 - v)) * (1 + w)) ≤
        Real.sqrt C * n_neg * (Real.sqrt (w * (2 * t * v * (w + v) / (1 - v) - d) / C) + d / t ^ 2) := by
      linarith [hLHS_ge, hsqrt_bound, hRHS1_le, hRHS2_le]
    exact le_of_mul_le_mul_left htot hfac
  have hmul := mul_le_mul_of_nonneg_left hcomb (Real.sqrt_nonneg ((1 - v) / v))
  have hinv : Real.sqrt ((1 - v) / v) * Real.sqrt (v / (1 - v)) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg (sub_nonneg.mpr hv1.le) hv0.le)]
    have h1 : (1 - v) / v * (v / (1 - v)) = 1 := by field_simp [hv0.ne', (sub_pos.mpr hv1).ne']
    rw [h1, Real.sqrt_one]
  rw [← mul_assoc, hinv, one_mul] at hmul
  exact hmul

/-! ## Section 7: Fourth-Root Phase Averaging Inequality `h2` + `hA` (`PROOF_v149 §4`) -/

/-- Fourth-root phase averaging scalar derivation (`PROOF_v149 §4`):
given `v 0 ≥ v 1 ≥ v > 0`, `v 0 + v 1 + v ≤ 1`, `n_neg * (t + 1 / t) > 1`, `c0 / n + d ≤ 2 t v (w + v) / (1 - v)`,
and `n_neg ≤ √(v 0 * v) * M_edge + √(v 0 * v 1) * M_L` with `M_edge ≥ n_neg * d`, `n_neg * w + M_edge + M_L = 1`,
derives BOTH `0 < t + 1 / t - 2 / (1 - v)` AND `h2` (`w + k * d ≤ A`)! -/
theorem fourth_root_scalar_149 {t n_neg v0 v1 v w d c0 M_edge M_L : ℝ}
    (ht : 0 < t) (hn : 0 < n_neg) (hv : 0 < v) (hv1 : v ≤ v1) (hv0 : v1 ≤ v0)
    (hsum : v0 + v1 + v ≤ 1) (hw0 : 0 ≤ w) (hd0 : 0 ≤ d) (hc0 : 0 ≤ c0)
    (hn_ub : 1 < n_neg * (t + 1 / t))
    (hc0_ub : c0 / n_neg + d ≤ 2 * t * v * (w + v) / (1 - v))
    (hM_edge : n_neg * d ≤ M_edge) (hM_tot : n_neg * w + M_edge + M_L = 1)
    (havg : n_neg ≤ Real.sqrt (v0 * v) * M_edge + Real.sqrt (v0 * v1) * M_L) :
    0 < t + 1 / t - 2 / (1 - v) ∧
    w + (1 - Real.sqrt (2 * v / (1 - v)) -
      t * v * (t + 1 / t - 2 / (1 - v) + v) / (2 * (1 + Real.sqrt (2 * v / (1 - v))) ^ 2)) * d ≤
      t + 1 / t - 2 / (1 - v) := by
  have hv_lt1 : v < 1 := by linarith
  have h1mv_pos : 0 < 1 - v := sub_pos.mpr hv_lt1
  have hv1_pos : 0 < v1 := lt_of_lt_of_le hv hv1
  have hv0_pos : 0 < v0 := lt_of_lt_of_le hv1_pos hv0
  -- Step 1: Derive `w + 1 / √(v0 * v1) + (1 - √(v / v1)) * d < t + 1 / t`!
  have hmain : w + 1 / Real.sqrt (v0 * v1) + (1 - Real.sqrt (v / v1)) * d < t + 1 / t := by
    have hdiff_nn : 0 ≤ Real.sqrt (v0 * v1) - Real.sqrt (v0 * v) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv1 hv0_pos.le))
    have hstep1 : n_neg ≤ Real.sqrt (v0 * v1) * (1 - n_neg * w) -
        (Real.sqrt (v0 * v1) - Real.sqrt (v0 * v)) * (n_neg * d) := by
      have h1 : Real.sqrt (v0 * v) * M_edge + Real.sqrt (v0 * v1) * M_L =
          Real.sqrt (v0 * v1) * (1 - n_neg * w) - (Real.sqrt (v0 * v1) - Real.sqrt (v0 * v)) * M_edge := by
        linear_combination Real.sqrt (v0 * v1) * hM_tot
      linarith [havg, h1, mul_le_mul_of_nonneg_left hM_edge hdiff_nn]
    have hden_pos : 0 < n_neg * Real.sqrt (v0 * v1) := mul_pos hn (Real.sqrt_pos.mpr (mul_pos hv0_pos hv1_pos))
    have hrat : Real.sqrt (v0 * v) / Real.sqrt (v0 * v1) = Real.sqrt (v / v1) := by
      rw [Real.sqrt_mul hv0_pos.le, Real.sqrt_mul hv0_pos.le,
        mul_div_mul_left _ _ (Real.sqrt_pos.mpr hv0_pos).ne', Real.sqrt_div hv.le]
    have hdiv := div_le_div_of_nonneg_right hstep1 hden_pos.le
    have hL : n_neg / (n_neg * Real.sqrt (v0 * v1)) = 1 / Real.sqrt (v0 * v1) := by
      field_simp [hn.ne', (Real.sqrt_pos.mpr (mul_pos hv0_pos hv1_pos)).ne']
    have hR : (Real.sqrt (v0 * v1) * (1 - n_neg * w) -
        (Real.sqrt (v0 * v1) - Real.sqrt (v0 * v)) * (n_neg * d)) / (n_neg * Real.sqrt (v0 * v1)) =
        1 / n_neg - w - (1 - Real.sqrt (v / v1)) * d := by
      rw [← hrat]
      field_simp [hn.ne', (Real.sqrt_pos.mpr (mul_pos hv0_pos hv1_pos)).ne']
    rw [hL, hR] at hdiv
    have hinv_lt : 1 / n_neg < t + 1 / t := (div_lt_iff₀ hn).mpr (by linarith)
    linarith
  -- Step 2: Parameterize `z = 1 - 2 v1 / (1 - v) ∈ [0, 1)` and `lam = √(2 v / (1 - v))`!
  let z : ℝ := 1 - 2 * v1 / (1 - v)
  let lam : ℝ := Real.sqrt (2 * v / (1 - v))
  have hz0 : 0 ≤ z := by
    dsimp only [z]; rw [sub_nonneg, div_le_iff₀ h1mv_pos]; linarith
  have hz1 : z < 1 := by
    dsimp only [z]; linarith [div_pos (show 0 < 2 * v1 by linarith) h1mv_pos]
  have hv1_eq : v1 = (1 - v) * (1 - z) / 2 := by
    dsimp only [z]; field_simp [h1mv_pos.ne']; ring
  have hv0_le : v0 ≤ (1 - v) * (1 + z) / 2 := by linarith [hsum, hv1_eq]
  have h1mz_pos : 0 < 1 - z := sub_pos.mpr hz1
  -- Lower bound `1 / √(v0 * v1) ≥ (2 + z²) / (1 - v)`!
  have hinv_ge : (2 + z ^ 2) / (1 - v) ≤ 1 / Real.sqrt (v0 * v1) := by
    rw [div_le_div_iff₀ h1mv_pos (Real.sqrt_pos.mpr (mul_pos hv0_pos hv1_pos)), one_mul]
    have hprod : v0 * v1 ≤ ((1 - v) ^ 2 / 4) * (1 - z ^ 2) := by
      have h1 : v0 * v1 ≤ ((1 - v) * (1 + z) / 2) * v1 := mul_le_mul_of_nonneg_right hv0_le hv1_pos.le
      conv_rhs at h1 => rw [hv1_eq]
      linarith only [h1, show ((1 - v) * (1 + z) / 2) * ((1 - v) * (1 - z) / 2) =
        ((1 - v) ^ 2 / 4) * (1 - z ^ 2) by ring]
    have hsq : ((2 + z ^ 2) * Real.sqrt (v0 * v1)) ^ 2 ≤ (1 - v) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_pos hv0_pos hv1_pos).le]
      have h1 : (2 + z ^ 2) ^ 2 * (v0 * v1) ≤ (2 + z ^ 2) ^ 2 * (((1 - v) ^ 2 / 4) * (1 - z ^ 2)) :=
        mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
      have h2 : (2 + z ^ 2) ^ 2 * (1 - z ^ 2) ≤ 4 := by
        nlinarith only [sq_nonneg (z ^ 2), sq_nonneg (z ^ 3)]
      have h3 : (2 + z ^ 2) ^ 2 * (((1 - v) ^ 2 / 4) * (1 - z ^ 2)) =
          ((1 - v) ^ 2 / 4) * ((2 + z ^ 2) ^ 2 * (1 - z ^ 2)) := by ring
      nlinarith only [h1, h2, h3, sq_nonneg (1 - v)]
    exact le_of_sq_le_sq hsq h1mv_pos.le
  -- Bound `A = t + 1 / t - 2 / (1 - v) > 0` and `w < A`!
  let A : ℝ := t + 1 / t - 2 / (1 - v)
  have h1m_nn : 0 ≤ 1 - Real.sqrt (v / v1) := by
    have : Real.sqrt (v / v1) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by rw [one_pow]; exact (div_le_one hv1_pos).mpr hv1⟩
    linarith only [this]
  have hw_lt_A : w < A := by
    have h2v : 2 / (1 - v) ≤ (2 + z ^ 2) / (1 - v) :=
      div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg z]) h1mv_pos.le
    have hd_nn : 0 ≤ (1 - Real.sqrt (v / v1)) * d := mul_nonneg h1m_nn hd0
    dsimp only [A]; linarith only [hmain, hinv_ge, h2v, hd_nn]
  have hA_pos : 0 < A := lt_of_le_of_lt hw0 hw_lt_A
  refine ⟨hA_pos, ?_⟩
  -- Upper bound `√(v / v1) = lam / √(1 - z) ≤ lam + z / (1 + lam)`!
  have hlam_nn : 0 ≤ lam := Real.sqrt_nonneg _
  have hlam_le_s : lam ≤ Real.sqrt (1 - z) := by
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ h1mv_pos]; linarith only [hv1, hv1_eq]
  have hratio_le : Real.sqrt (v / v1) ≤ lam + z / (1 + lam) := by
    have hs_pos : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.mpr h1mz_pos
    have hrat_eq : Real.sqrt (v / v1) = lam / Real.sqrt (1 - z) := by
      rw [hv1_eq, ← Real.sqrt_div (div_nonneg (by positivity) h1mv_pos.le)]
      congr 1; field_simp [h1mv_pos.ne', h1mz_pos.ne']
    rw [hrat_eq]
    have hdiff : lam / Real.sqrt (1 - z) - lam =
        lam * z / (Real.sqrt (1 - z) * (1 + Real.sqrt (1 - z))) := by
      have h1p : 1 + Real.sqrt (1 - z) ≠ 0 := by linarith only [hs_pos]
      have hsq : Real.sqrt (1 - z) ^ 2 = 1 - z := Real.sq_sqrt h1mz_pos.le
      field_simp [hs_pos.ne', h1p]; linear_combination -lam * hsq
    have hle_frac : lam * z / (Real.sqrt (1 - z) * (1 + Real.sqrt (1 - z))) ≤ z / (1 + lam) := by
      rw [div_le_div_iff₀ (mul_pos hs_pos (by linarith only [hs_pos])) (by linarith only [hlam_nn])]
      have h1 : lam * (1 + lam) ≤ Real.sqrt (1 - z) * (1 + Real.sqrt (1 - z)) :=
        mul_le_mul hlam_le_s (by linarith only [hlam_le_s]) (by linarith only [hlam_nn]) hs_pos.le
      have h2 := mul_le_mul_of_nonneg_right h1 hz0
      linarith only [h2]
    linarith only [hdiff, hle_frac]
  -- Bound `d ≤ T * (A + v)` and complete the square in `z`!
  have hd_ub : d ≤ (2 * t * v / (1 - v)) * (A + v) := by
    have hd_w : d ≤ 2 * t * v * (w + v) / (1 - v) := by
      have : 0 ≤ c0 / n_neg := div_nonneg hc0 hn.le; linarith only [hc0_ub, this]
    have h1 : 2 * t * v * (w + v) / (1 - v) = (2 * t * v / (1 - v)) * (w + v) := by ring
    rw [h1] at hd_w
    exact hd_w.trans (mul_le_mul_of_nonneg_left (by linarith only [hw_lt_A]) (by positivity))
  have hquad_z : z ^ 2 / (1 - v) - (d / (1 + lam)) * z ≥
      -(t * v * (A + v) / (2 * (1 + lam) ^ 2)) * d := by
    have h1l : 1 + lam ≠ 0 := by linarith only [hlam_nn]
    have hsq_ge : -((1 - v) * d ^ 2 / (4 * (1 + lam) ^ 2)) ≤ z ^ 2 / (1 - v) - (d / (1 + lam)) * z := by
      have h0 : 0 ≤ (z / Real.sqrt (1 - v) - d * Real.sqrt (1 - v) / (2 * (1 + lam))) ^ 2 := sq_nonneg _
      have hid : (z / Real.sqrt (1 - v) - d * Real.sqrt (1 - v) / (2 * (1 + lam))) ^ 2 =
          z ^ 2 / (1 - v) - (d / (1 + lam)) * z + (1 - v) * d ^ 2 / (4 * (1 + lam) ^ 2) := by
        have hsr : Real.sqrt (1 - v) ≠ 0 := (Real.sqrt_pos.mpr h1mv_pos).ne'
        have hsq : Real.sqrt (1 - v) ^ 2 = 1 - v := Real.sq_sqrt h1mv_pos.le
        field_simp [hsr, h1l]; rw [hsq]; ring
      linarith only [h0, hid]
    have hd2_le : (1 - v) * d ^ 2 / (4 * (1 + lam) ^ 2) ≤ (t * v * (A + v) / (2 * (1 + lam) ^ 2)) * d := by
      have h1 : (1 - v) * d ^ 2 ≤ (1 - v) * ((2 * t * v / (1 - v)) * (A + v) * d) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd_ub hd0) h1mv_pos.le
      have h2 : (1 - v) * ((2 * t * v / (1 - v)) * (A + v) * d) = 2 * t * v * (A + v) * d := by
        field_simp [h1mv_pos.ne']
      rw [h2] at h1
      have hdiv := div_le_div_of_nonneg_right h1 (show 0 ≤ 4 * (1 + lam) ^ 2 by positivity)
      have heq : 2 * t * v * (A + v) * d / (4 * (1 + lam) ^ 2) =
          (t * v * (A + v) / (2 * (1 + lam) ^ 2)) * d := by
        field_simp [h1l]; ring
      linarith only [hdiv, heq]
    have hneg : -(t * v * (A + v) / (2 * (1 + lam) ^ 2)) * d =
        -((t * v * (A + v) / (2 * (1 + lam) ^ 2)) * d) := by ring
    linarith only [hsq_ge, hd2_le, hneg]
  -- Combine `hmain`, `hinv_ge`, `hratio_le`, `hquad_z`!
  have h1 : (1 - (lam + z / (1 + lam))) * d ≤ (1 - Real.sqrt (v / v1)) * d :=
    mul_le_mul_of_nonneg_right (by linarith only [hratio_le]) hd0
  have h2 : (2 + z ^ 2) / (1 - v) = 2 / (1 - v) + z ^ 2 / (1 - v) := by ring
  have hexp : (1 - (lam + z / (1 + lam))) * d = (1 - lam) * d - (d / (1 + lam)) * z := by ring
  have hfin : (1 - lam - t * v * (A + v) / (2 * (1 + lam) ^ 2)) * d =
      (1 - lam) * d + (-(t * v * (A + v) / (2 * (1 + lam) ^ 2)) * d) := by ring
  have hgoal : w + (1 - lam - t * v * (A + v) / (2 * (1 + lam) ^ 2)) * d ≤ A := by
    dsimp only [A] at hquad_z hfin ⊢
    linarith only [hmain, hinv_ge, h1, h2, hexp, hfin, hquad_z]
  exact hgoal

end SingleNegHelpers
end OpenQuantumProblem15
