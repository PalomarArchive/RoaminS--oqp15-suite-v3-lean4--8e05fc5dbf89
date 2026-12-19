module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.TwoLargest2x3

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix Finset

namespace OpenQuantumProblem15
namespace TwoLargestFold

open PurityContact Blocks NeutralLines TwoLargest2x3 GurvitsBarnum.Contr

/-! ## Filtered Aggregation from `2 × 3` to `2 × m` (`PROOF_v148`) -/

private lemma dot_self_eq_re {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((star v ⬝ᵥ v).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp only [dotProduct, Complex.im_sum, Complex.star_def, Pi.star_apply, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    exact Finset.sum_eq_zero fun x _ => by ring

/-- Helper: local unitary on the second factor `(1 ⊗ Q)` preserves `IsProductPositive`, `TrB`,
and rank-2 projector structure. -/
private lemma bp_conj_second {n m : ℕ} {Y : State n m} (hY : IsProductPositive Y)
    (Q : Sq m) : IsProductPositive (((1 : Sq n) ⊗ₖ Q)ᴴ * Y * ((1 : Sq n) ⊗ₖ Q)) := by
  let V : State n m := (1 : Sq n) ⊗ₖ Q
  refine ⟨?_, fun a b => ?_⟩
  · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hY.1.eq, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  · let x := GurvitsBarnum.kroneckerVec a b
    have hVx : V *ᵥ x = GurvitsBarnum.kroneckerVec a (Q *ᵥ b) := by
      funext ⟨i, j⟩
      simp only [V, x, GurvitsBarnum.kroneckerVec, mulVec, dotProduct, Fintype.sum_prod_type,
        kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, mem_univ, ↓reduceIte, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    change 0 ≤ (star x ⬝ᵥ (Vᴴ * Y * V) *ᵥ x).re
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, hVx]
    exact hY.2 a (Q *ᵥ b)

/-- Operator norm `Bdd 1` of any `2 × 2` unitary matrix. -/
private lemma unitary_bdd_one {k : ℕ} {U : Sq k} (hU : U ∈ unitaryGroup (Fin k) ℂ) : Bdd 1 U := by
  intro u v
  have hUs : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hnorm_Uv : vn (U *ᵥ v) = vn v := by
    have hsq : vn (U *ᵥ v) ^ 2 = vn v ^ 2 := by
      rw [vn_sq, vn_sq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hUs, one_mulVec]
    have := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (vn_nonneg _), Real.sqrt_sq (vn_nonneg _)] at this
  have htri : ‖star u ⬝ᵥ U *ᵥ v‖ ≤ ∑ i : Fin k, ‖u i‖ * ‖(U *ᵥ v) i‖ := by
    simpa [dotProduct, norm_mul, norm_star] using
      norm_sum_le Finset.univ (fun i => star (u i) * (U *ᵥ v) i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖(U *ᵥ v) i‖)
  have hsq : ‖star u ⬝ᵥ U *ᵥ v‖ ^ 2 ≤ (vn u * vn (U *ᵥ v)) ^ 2 := by
    rw [mul_pow, vn_sq, vn_sq, norm_sq_eq_dot, norm_sq_eq_dot]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
  have hle := le_of_sq_le_sq hsq (mul_nonneg (vn_nonneg u) (vn_nonneg _))
  rw [hnorm_Uv] at hle
  rw [one_mul]
  exact hle

/-- Filtered aggregation (`PROOF_v148`): for ALL `m ≥ 2`, `d ∈ [0, 1]`, `b ∈ [0, 1/2]`, every
rank-2 orthogonal projector `K = |u₁⟩⟨u₁| + |u₂⟩⟨u₂|` on `ℂ^2 ⊗ ℂ^m` with `TrB K = diag(1+d, 1-d)`,
and every block-positive `Y` on `ℂ^2 ⊗ ℂ^m`:
`Re Tr(Y K) ≤ Re Tr(Y ((aOpt b d • I₂ + b d Z₂) ⊗ I_m))`. -/
theorem bp_interp_2xm {m : ℕ} (hm : 2 ≤ m) {d b : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2)
    {u1 u2 : Fin 2 × Fin m → ℂ}
    (hu1 : (star u1 ⬝ᵥ u1).re = 1) (hu2 : (star u2 ⬝ᵥ u2).re = 1) (hu12 : star u1 ⬝ᵥ u2 = 0)
    (hK00 : (TrB (vecMulVec u1 (star u1) + vecMulVec u2 (star u2)) 0 0).re = 1 + d)
    (hK01 : TrB (vecMulVec u1 (star u1) + vecMulVec u2 (star u2)) 0 1 = 0)
    {Y : State 2 m} (hY : IsProductPositive Y) :
    let Z2 : Sq 2 := diagonal ![1, -1]
    let K : State 2 m := vecMulVec u1 (star u1) + vecMulVec u2 (star u2)
    (Y * K).trace.re ≤
      (Y * ((((aOpt b d : ℝ) : ℂ) • (1 : Sq 2) + ((b * d : ℝ) : ℂ) • Z2) ⊗ₖ (1 : Sq m))).trace.re := by
  intro Z2 K
  -- Step 1: Neutralize columns `2 ≤ j.val` on factor 2 via `exists_neutral_unitary`!
  -- Define 3 traceless Hermitian `m × m` matrices `H1, H2, H3` encoding column norms & overlaps.
  let C : Sq m := fun k l => ∑ i : Fin 2, u2 (i, k) * star (u1 (i, l))
  let H1 : Sq m := fun k l => ∑ i : Fin 2, (u1 (i, k) * star (u1 (i, l)) - u2 (i, k) * star (u2 (i, l)))
  let H2 : Sq m := ((1 / 2 : ℝ) : ℂ) • (C + Cᴴ)
  let H3 : Sq m := (-(Complex.I / 2)) • (C - Cᴴ)
  have hH1 : H1.IsHermitian := by
    ext j k; rw [conjTranspose_apply]
    simp only [H1, star_sum, star_sub, star_mul, star_star]
  have hH2 : H2.IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm,
      Complex.star_def, Complex.conj_ofReal]
  have hH3 : H3.IsHermitian := by
    ext j k; rw [conjTranspose_apply]
    simp only [H3, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul,
      star_mul, star_neg, star_div₀, star_sub, star_star]
    rw [Complex.star_def, Complex.conj_I, map_ofNat]
    ring
  have hC_tr : C.trace = 0 := by
    have : C.trace = star u1 ⬝ᵥ u2 := by
      simp only [C, Matrix.trace, Matrix.diag, dotProduct, Fintype.sum_prod_type, Pi.star_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [this, hu12]
  have hH1_tr : H1.trace.re = 0 := by
    have h1 : H1.trace = star u1 ⬝ᵥ u1 - star u2 ⬝ᵥ u2 := by
      simp only [H1, Matrix.trace, Matrix.diag, Finset.sum_sub_distrib, dotProduct,
        Fintype.sum_prod_type, Pi.star_apply]
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h1, Complex.sub_re, hu1, hu2, sub_self]
  have hH2_tr : H2.trace.re = 0 := by
    have hCh : Cᴴ.trace = 0 := by rw [trace_conjTranspose, hC_tr, star_zero]
    simp [H2, trace_add, hC_tr, hCh]
  have hH3_tr : H3.trace.re = 0 := by
    have hCh : Cᴴ.trace = 0 := by rw [trace_conjTranspose, hC_tr, star_zero]
    simp [H3, trace_sub, hC_tr, hCh]
  obtain ⟨Q, hQu, hQ1, hQ2, hQ3⟩ := exists_neutral_unitary m hm H1 H2 H3 hH1 hH2 hH3 hH1_tr hH2_tr hH3_tr
  have hQ_mul : Q * Qᴴ = 1 := mem_unitaryGroup_iff.mp hQu
  have hQ_hmul : Qᴴ * Q = 1 := mem_unitaryGroup_iff'.mp hQu
  -- Rotate factor 2 by `Q`: `v1 := (1 ⊗ Qᴴ) *ᵥ u1`, `v2 := (1 ⊗ Qᴴ) *ᵥ u2`, `Y' := (1 ⊗ Q)ᴴ * Y * (1 ⊗ Q)`.
  let IQ : State 2 m := (1 : Sq 2) ⊗ₖ Q
  have hIQu : IQ ∈ unitaryGroup (Fin 2 × Fin m) ℂ := by
    rw [mem_unitaryGroup_iff']
    change ((1 : Sq 2) ⊗ₖ Q)ᴴ * ((1 : Sq 2) ⊗ₖ Q) = 1
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      hQ_hmul, one_kronecker_one]
  have hIQ_mul : IQ * IQᴴ = 1 := mem_unitaryGroup_iff.mp hIQu
  let Y' : State 2 m := IQᴴ * Y * IQ
  have hY' : IsProductPositive Y' := bp_conj_second hY Q
  let v1 : Fin 2 × Fin m → ℂ := IQᴴ *ᵥ u1
  let v2 : Fin 2 × Fin m → ℂ := IQᴴ *ᵥ u2
  let K' : State 2 m := vecMulVec v1 (star v1) + vecMulVec v2 (star v2)
  have hK'_conj : K' = IQᴴ * K * IQ := by
    have hvv (u : Fin 2 × Fin m → ℂ) :
        vecMulVec (IQᴴ *ᵥ u) (star (IQᴴ *ᵥ u)) = IQᴴ * vecMulVec u (star u) * IQ := by
      ext p q
      simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Pi.star_apply,
        conjTranspose_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => by ring
    dsimp only [K', K, v1, v2]
    rw [Matrix.mul_add, Matrix.add_mul, hvv u1, hvv u2]
  have hLHS_eq : (Y * K).trace.re = (Y' * K').trace.re := by
    rw [hK'_conj]
    have h1 : Y' * (IQᴴ * K * IQ) = IQᴴ * (Y * K) * IQ := by
      dsimp only [Y']
      calc IQᴴ * Y * IQ * (IQᴴ * K * IQ)
          = IQᴴ * Y * (IQ * IQᴴ) * K * IQ := by simp only [Matrix.mul_assoc]
        _ = IQᴴ * (Y * K) * IQ := by rw [hIQ_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_cycle, hIQ_mul, Matrix.one_mul]
  let D2 : Sq 2 := ((aOpt b d : ℝ) : ℂ) • (1 : Sq 2) + ((b * d : ℝ) : ℂ) • Z2
  have hRHS_eq : (Y * (D2 ⊗ₖ (1 : Sq m))).trace.re = (Y' * (D2 ⊗ₖ (1 : Sq m))).trace.re := by
    have hcomm : IQᴴ * (D2 ⊗ₖ (1 : Sq m)) * IQ = D2 ⊗ₖ (1 : Sq m) := by
      dsimp only [IQ]
      rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, hQ_hmul]
    have h1 : Y' * (D2 ⊗ₖ (1 : Sq m)) = IQᴴ * (Y * (D2 ⊗ₖ (1 : Sq m))) * IQ := by
      conv_lhs => rw [← hcomm]
      dsimp only [Y']
      calc IQᴴ * Y * IQ * (IQᴴ * (D2 ⊗ₖ 1) * IQ)
          = IQᴴ * Y * (IQ * IQᴴ) * (D2 ⊗ₖ 1) * IQ := by simp only [Matrix.mul_assoc]
        _ = IQᴴ * (Y * (D2 ⊗ₖ 1)) * IQ := by rw [hIQ_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_cycle, hIQ_mul, Matrix.one_mul]
  rw [hLHS_eq, hRHS_eq]
  -- Check properties of `v1, v2` after rotation `Q`:
  have hv_dot (x y : Fin 2 × Fin m → ℂ) : star (IQᴴ *ᵥ x) ⬝ᵥ (IQᴴ *ᵥ y) = star x ⬝ᵥ y := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
      hIQ_mul, one_mulVec]
  have hv1_norm : (star v1 ⬝ᵥ v1).re = 1 := by rw [hv_dot]; exact hu1
  have hv2_norm : (star v2 ⬝ᵥ v2).re = 1 := by rw [hv_dot]; exact hu2
  have hv12_orth : star v1 ⬝ᵥ v2 = 0 := by rw [hv_dot]; exact hu12
  have hcol_v (x : Fin 2 × Fin m → ℂ) (i : Fin 2) (j : Fin m) :
      (IQᴴ *ᵥ x) (i, j) = ∑ k : Fin m, star (Q k j) * x (i, k) := by
    rw [mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [IQ, conjTranspose_apply, kronecker_apply, Matrix.one_apply,
      apply_ite star, star_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  have hTrB_K' : TrB K' = TrB K := by
    have hTrB_vec (u : Fin 2 × Fin m → ℂ) (a c : Fin 2) :
        ∑ j : Fin m, (IQᴴ *ᵥ u) (a, j) * star ((IQᴴ *ᵥ u) (c, j)) =
          ∑ p : Fin m, u (a, p) * star (u (c, p)) := by
      simp only [hcol_v, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
      have hQ_inner (p q : Fin m) : (∑ j : Fin m, Q p j * star (Q q j)) = if p = q then 1 else 0 := by
        simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun hQ_mul p) q
      refine Finset.sum_congr rfl fun p _ => ?_
      have hreord : (∑ q : Fin m, ∑ j : Fin m, star (Q q j) * u (a, q) * (star (u (c, p)) * Q p j)) =
          ∑ q : Fin m, (u (a, q) * star (u (c, p))) * (∑ j : Fin m, Q p j * star (Q q j)) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hreord]; simp_rw [hQ_inner]; simp
    ext a c
    simp only [TrB, K', K, v1, v2, Matrix.add_apply, vecMulVec_apply, Pi.star_apply,
      Finset.sum_add_distrib, hTrB_vec]
  have hK'00 : (TrB K' 0 0).re = 1 + d := by rw [hTrB_K']; exact hK00
  have hK'01 : TrB K' 0 1 = 0 := by rw [hTrB_K']; exact hK01
  -- Column vectors `col1 j i := v1 (i, j)`, `col2 j i := v2 (i, j)` in `ℂ^2`.
  let col1 (j : Fin m) : Fin 2 → ℂ := fun i => v1 (i, j)
  let col2 (j : Fin m) : Fin 2 → ℂ := fun i => v2 (i, j)
  let Mj (j : Fin m) : ℝ := (star (col1 j) ⬝ᵥ col1 j).re
  have hMj_nn (j : Fin m) : 0 ≤ Mj j := norm_sq_nonneg (col1 j)
  -- Prove: for EVERY `j`, `col1 j ⟂ col2 j`, and for `2 ≤ j.val`, `‖col1 j‖² = ‖col2 j‖² = Mj j`!
  have hcol_orth (j : Fin m) : star (col1 j) ⬝ᵥ col2 j = 0 := by
    have hC_rot : (Qᴴ * C * Q) j j = star (col1 j) ⬝ᵥ col2 j := by
      rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
      simp only [conjTranspose_apply, C, col1, col2, v1, v2, hcol_v,
        dotProduct, Pi.star_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hre : ((Qᴴ * C * Q) j j).re = 0 := by
      have h := hQ2 j
      have heq : Qᴴ * H2 * Q = ((1 / 2 : ℝ) : ℂ) • (Qᴴ * C * Q + (Qᴴ * C * Q)ᴴ) := by
        dsimp only [H2]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
          conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      rw [heq] at h
      simp only [Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, smul_eq_mul,
        Complex.re_ofReal_mul, Complex.add_re, Complex.star_def, Complex.conj_re] at h
      linarith
    have him : ((Qᴴ * C * Q) j j).im = 0 := by
      have h := hQ3 j
      have heq : Qᴴ * H3 * Q = (-(Complex.I / 2)) • (Qᴴ * C * Q - (Qᴴ * C * Q)ᴴ) := by
        dsimp only [H3]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
      rw [heq] at h
      simp only [Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul,
        neg_mul, Complex.neg_re, div_mul_eq_mul_div, Complex.div_ofNat_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, zero_sub, Complex.sub_im, Complex.star_def,
        Complex.conj_im] at h
      linarith
    rw [← hC_rot]; exact Complex.ext hre him
  have hcol_norm_eq (j : Fin m) (hj : 2 ≤ j.val) : (star (col2 j) ⬝ᵥ col2 j).re = Mj j := by
    have h1 := hQ1 j hj
    have hH1_rot : ((Qᴴ * H1 * Q) j j).re = Mj j - (star (col2 j) ⬝ᵥ col2 j).re := by
      have h1' : (Qᴴ * H1 * Q) j j = star (col1 j) ⬝ᵥ col1 j - star (col2 j) ⬝ᵥ col2 j := by
        rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
        simp only [conjTranspose_apply, H1, col1, col2, v1, v2, hcol_v,
          dotProduct, Pi.star_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum,
          mul_sub, sub_mul, Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_comm]; conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
        · rw [Finset.sum_comm]; conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [h1', Complex.sub_re]
    linarith
  -- Neutral column index set `S := {j : Fin m | 2 ≤ j.val}` and total neutral mass `M := ∑_{j ∈ S} Mj j`.
  let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => 2 ≤ j.val)
  let M : ℝ := ∑ j ∈ S, Mj j
  have hM_nn : 0 ≤ M := sum_nonneg fun j _ => hMj_nn j
  -- For each `j ∈ S`, define a `2 × 2` unitary `Uj j` whose columns are `Mj j^{-1/2} col1 j, Mj j^{-1/2} col2 j` (or `1` if `Mj j = 0`).
  have hUj_ex (j : Fin m) (hj : j ∈ S) :
      ∃ U : Sq 2, U ∈ unitaryGroup (Fin 2) ℂ ∧
        (∀ i : Fin 2, col1 j i = ((Real.sqrt (Mj j) : ℝ) : ℂ) * U i 0) ∧
        (∀ i : Fin 2, col2 j i = ((Real.sqrt (Mj j) : ℝ) : ℂ) * U i 1) := by
    have hj2 : 2 ≤ j.val := (Finset.mem_filter.mp hj).2
    by_cases h0 : Mj j = 0
    · have hc1 : col1 j = 0 := by
        by_contra hne; exact ((norm_sq_pos_iff (col1 j)).mpr hne).ne' h0
      have hc2 : col2 j = 0 := by
        by_contra hne
        have := (norm_sq_pos_iff (col2 j)).mpr hne
        linarith [hcol_norm_eq j hj2]
      refine ⟨1, Submonoid.one_mem _, fun i => ?_, fun i => ?_⟩ <;>
        simp [hc1, hc2, h0]
    · have hpos : 0 < Mj j := lt_of_le_of_ne (hMj_nn j) (Ne.symm h0)
      let r : ℝ := Real.sqrt (Mj j)
      have hr : 0 < r := Real.sqrt_pos.mpr hpos
      let e1 : Fin 2 → ℂ := ((r⁻¹ : ℝ) : ℂ) • col1 j
      let e2 : Fin 2 → ℂ := ((r⁻¹ : ℝ) : ℂ) • col2 j
      let U : Sq 2 := fun i k => if k = 0 then e1 i else e2 i
      have hU_mem : U ∈ unitaryGroup (Fin 2) ℂ := by
        rw [mem_unitaryGroup_iff']
        change Uᴴ * U = 1
        have he1 : star e1 ⬝ᵥ e1 = 1 := by
          have h1 := (normalize_vec ((norm_sq_pos_iff (col1 j)).mp hpos)).2
          rw [dot_self_eq_re]; simpa only [e1, r, Mj, Complex.ofReal_one] using congrArg Complex.ofReal h1
        have he2 : star e2 ⬝ᵥ e2 = 1 := by
          have h2 : (star (col2 j) ⬝ᵥ col2 j).re = Mj j := hcol_norm_eq j hj2
          have h1 := (normalize_vec ((norm_sq_pos_iff (col2 j)).mp (by linarith))).2
          rw [dot_self_eq_re]; simpa only [e2, r, h2, Complex.ofReal_one] using congrArg Complex.ofReal h1
        have he12 : star e1 ⬝ᵥ e2 = 0 := by
          simp [e1, e2, star_smul, smul_dotProduct, dotProduct_smul, hcol_orth j]
        have he21 : star e2 ⬝ᵥ e1 = 0 := by rw [dot_conj_symm, he12, star_zero]
        ext a c
        rw [Matrix.mul_apply, Matrix.one_apply]
        simp_rw [conjTranspose_apply]
        fin_cases a <;> fin_cases c
        · simpa [U, dotProduct, Fin.sum_univ_two] using he1
        · simpa [U, dotProduct, Fin.sum_univ_two] using he12
        · simpa [U, dotProduct, Fin.sum_univ_two] using he21
        · simpa [U, dotProduct, Fin.sum_univ_two] using he2
      refine ⟨U, hU_mem, fun i => ?_, fun i => ?_⟩
      · dsimp only [U, e1, r]
        simp only [↓reduceIte, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
          ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', Complex.ofReal_one, one_mul]
      · dsimp only [U, e2, r]
        simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
          ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne',
          Complex.ofReal_one, one_mul]
  choose Uj hUj_u hUj_1 hUj_2 using hUj_ex
  -- Helper: `D2 = aOpt b d • I₂ + b d Z₂` is PSD!
  have hD2_psd : D2.PosSemidef := by
    have ha1 : 1 ≤ aOpt b d := half_le_aOpt hb0 hb1 hd0 hd1
    have hbd : b * d ≤ 1 / 2 := by nlinarith
    have hD2_eq : D2 = diagonal ![((aOpt b d + b * d : ℝ) : ℂ), ((aOpt b d - b * d : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D2, Z2, Complex.ofReal_add, sub_eq_add_neg]
    rw [hD2_eq]
    apply posSemidef_diagonal_iff.mpr
    intro i; fin_cases i
    · change (0 : ℂ) ≤ ((aOpt b d + b * d : ℝ) : ℂ); exact_mod_cast (by nlinarith : 0 ≤ aOpt b d + b * d)
    · change (0 : ℂ) ≤ ((aOpt b d - b * d : ℝ) : ℂ); exact_mod_cast (by linarith : 0 ≤ aOpt b d - b * d)
  -- Express RHS as sum over columns `j : Fin m` of `(piece (rev Y') j j * D2).trace.re`:
  have hRHS_cols : (Y' * (D2 ⊗ₖ (1 : Sq m))).trace.re =
      ∑ j : Fin m, (piece (rev Y') j j * D2).trace.re := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte,
      piece, rev, Prod.swap_prod_mk, Complex.re_sum]
    rw [Finset.sum_comm]
  have hcol_D2_nn (j : Fin m) : 0 ≤ (piece (rev Y') j j * D2).trace.re := by
    have hpos : (piece (rev Y') j j).PosSemidef := piece_pos (rev_bp hY') j
    obtain ⟨r, w, hw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hD2_psd
    rw [hw, Matrix.mul_sum, trace_sum, Complex.re_sum]
    refine sum_nonneg fun k _ => ?_
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    exact (Complex.nonneg_iff.mp (hpos.dotProduct_mulVec_nonneg (w k))).1
  -- Case 1: `M = 0` (all neutral columns vanish; compress to columns `0, 1` embedded in `2 × 3`).
  by_cases hM0 : M = 0
  · have hMj0 (j : Fin m) (hj : j ∈ S) : Mj j = 0 :=
      (sum_eq_zero_iff_of_nonneg fun k _ => hMj_nn k).mp hM0 j hj
    have hv_zero (j : Fin m) (hj : 2 ≤ j.val) (i : Fin 2) : v1 (i, j) = 0 ∧ v2 (i, j) = 0 := by
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨mem_univ j, hj⟩
      have h1 := hUj_1 j hjS i
      have h2 := hUj_2 j hjS i
      rw [hMj0 j hjS, Real.sqrt_zero, Complex.ofReal_zero, zero_mul] at h1 h2
      exact ⟨h1, h2⟩
    let j0 : Fin m := ⟨0, by omega⟩
    let j1 : Fin m := ⟨1, by omega⟩
    let colIdx : Fin 3 → Option (Fin m) := fun k => match k with | 0 => some j0 | 1 => some j1 | 2 => none
    let u1_3 : Fin 2 × Fin 3 → ℂ := fun p => match colIdx p.2 with | some j => v1 (p.1, j) | none => 0
    let u2_3 : Fin 2 × Fin 3 → ℂ := fun p => match colIdx p.2 with | some j => v2 (p.1, j) | none => 0
    let K3 : State 2 3 := vecMulVec u1_3 (star u1_3) + vecMulVec u2_3 (star u2_3)
    let Y3 : State 2 3 := fun p q =>
      match colIdx p.2, colIdx q.2 with
      | some a, some c => Y' (p.1, a) (q.1, c)
      | _, _ => 0
    have hY3_bp : IsProductPositive Y3 := by
      refine ⟨?_, fun a b => ?_⟩
      · ext ⟨i, j⟩ ⟨k, l⟩
        rw [conjTranspose_apply]
        fin_cases j <;> fin_cases l <;>
          simp [Y3, colIdx, show ∀ p q, star (Y' q p) = Y' p q from fun p q =>
            by simpa [conjTranspose_apply] using congrFun (congrFun hY'.1.eq p) q]
      · let b' : Fin m → ℂ := fun j => if j = j0 then b 0 else if j = j1 then b 1 else 0
        have heq : star (GurvitsBarnum.kroneckerVec a b) ⬝ᵥ Y3 *ᵥ GurvitsBarnum.kroneckerVec a b =
            star (GurvitsBarnum.kroneckerVec a b') ⬝ᵥ Y' *ᵥ GurvitsBarnum.kroneckerVec a b' := by
          have hjne : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
          simp only [dotProduct, mulVec, Fintype.sum_prod_type, GurvitsBarnum.kroneckerVec,
            Pi.star_apply, Fin.sum_univ_three, Y3, colIdx, zero_mul, Finset.sum_const_zero,
            mul_zero, add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hsum_j (f : Fin m → ℂ) (hf : ∀ j, j ≠ j0 → j ≠ j1 → f j = 0) :
              ∑ j : Fin m, f j = f j0 + f j1 := by
            rw [Finset.sum_eq_add j0 j1 hjne]
            · rintro j _ ⟨h1, h2⟩; exact hf j h1 h2
            · intro h; exact absurd (mem_univ _) h
            · intro h; exact absurd (mem_univ _) h
          rw [hsum_j _ (fun j h1 h2 => by simp [b', h1, h2])]
          simp only [b', ↓reduceIte, hjne.symm]
          congr 1
          · congr 1; refine Finset.sum_congr rfl fun k _ => ?_
            rw [hsum_j _ (fun l h1 h2 => by simp [h1, h2])]
            simp [hjne.symm]
          · congr 1; refine Finset.sum_congr rfl fun k _ => ?_
            rw [hsum_j _ (fun l h1 h2 => by simp [h1, h2])]
            simp [hjne.symm]
        change 0 ≤ (star (GurvitsBarnum.kroneckerVec a b) ⬝ᵥ Y3 *ᵥ GurvitsBarnum.kroneckerVec a b).re
        rw [heq]; exact hY'.2 a b'
    have hsum_01 (f : Fin m → ℂ) (hf : ∀ j : Fin m, 2 ≤ j.val → f j = 0) :
        ∑ j : Fin m, f j = f j0 + f j1 := by
      have hjne : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
      rw [Finset.sum_eq_add j0 j1 hjne]
      · rintro j _ ⟨h1, h2⟩
        apply hf j
        have h0' : j.val ≠ 0 := fun h => h1 (Fin.ext h)
        have h1' : j.val ≠ 1 := fun h => h2 (Fin.ext h)
        omega
      · intro h; exact absurd (mem_univ _) h
      · intro h; exact absurd (mem_univ _) h
    have hu13_dot : star u1_3 ⬝ᵥ u1_3 = 1 := by
      have h1 : star u1_3 ⬝ᵥ u1_3 = star v1 ⬝ᵥ v1 := by
        simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, u1_3, colIdx,
          Pi.star_apply, star_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (hsum_01 (fun j => star (v1 (i, j)) * v1 (i, j))
          fun j hj => by rw [(hv_zero j hj i).1, mul_zero]).symm
      rw [h1, dot_self_eq_re, hv1_norm, Complex.ofReal_one]
    have hu23_dot : star u2_3 ⬝ᵥ u2_3 = 1 := by
      have h1 : star u2_3 ⬝ᵥ u2_3 = star v2 ⬝ᵥ v2 := by
        simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, u2_3, colIdx,
          Pi.star_apply, star_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (hsum_01 (fun j => star (v2 (i, j)) * v2 (i, j))
          fun j hj => by rw [(hv_zero j hj i).2, mul_zero]).symm
      rw [h1, dot_self_eq_re, hv2_norm, Complex.ofReal_one]
    have hu123_dot : star u1_3 ⬝ᵥ u2_3 = 0 := by
      have h1 : star u1_3 ⬝ᵥ u2_3 = star v1 ⬝ᵥ v2 := by
        simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, u1_3, u2_3, colIdx,
          Pi.star_apply, star_zero, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (hsum_01 (fun j => star (v1 (i, j)) * v2 (i, j))
          fun j hj => by rw [(hv_zero j hj i).2, mul_zero]).symm
      rw [h1, hv12_orth]
    have hK3_h : K3.IsHermitian :=
      (posSemidef_vecMulVec_self_star u1_3).isHermitian.add (posSemidef_vecMulVec_self_star u2_3).isHermitian
    have hvv_mul (a b c d : Fin 2 × Fin 3 → ℂ) :
        vecMulVec a (star b) * vecMulVec c (star d) = (star b ⬝ᵥ c) • vecMulVec a (star d) := by
      ext p q; simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
        smul_eq_mul, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring
    have hK3_id : K3 * K3 = K3 := by
      have hu213 : star u2_3 ⬝ᵥ u1_3 = 0 := by
        have := congrArg star hu123_dot
        simpa only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star, star_zero] using this
      dsimp only [K3]
      rw [add_mul, mul_add, mul_add, hvv_mul, hvv_mul, hvv_mul, hvv_mul, hu13_dot, hu23_dot,
        hu123_dot, hu213]; simp
    have hK3_tr : K3.trace = 2 := by
      dsimp only [K3]
      rw [trace_add, trace_vecMulVec, trace_vecMulVec, dotProduct_comm u1_3, dotProduct_comm u2_3,
        hu13_dot, hu23_dot]; norm_num
    have hTrB_K3 : TrB K3 = TrB K' := by
      ext a c
      simp only [TrB, K3, K', Matrix.add_apply, vecMulVec_apply, Pi.star_apply, Fin.sum_univ_three,
        u1_3, u2_3, colIdx, star_zero, mul_zero, add_zero]
      exact (hsum_01 (fun j => v1 (a, j) * star (v1 (c, j)) + v2 (a, j) * star (v2 (c, j)))
        fun j hj => by rw [(hv_zero j hj a).1, (hv_zero j hj a).2]; simp).symm
    have h23 := bp_interp_2x3 hd0 hd1 hb0 hb1 hK3_h hK3_id hK3_tr
      (by rw [hTrB_K3]; exact hK'00) (by rw [hTrB_K3]; exact hK'01) hY3_bp
    have hLHS3 : (Y' * K').trace = (Y3 * K3).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsum_01 (fun j => ∑ k : Fin 2, ∑ l : Fin m, Y' (i, j) (k, l) * K' (k, l) (i, j))
        fun j hj => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
          simp only [K', Matrix.add_apply, vecMulVec_apply, Pi.star_apply, (hv_zero j hj i).1,
            (hv_zero j hj i).2, star_zero, mul_zero, add_zero]]
      simp only [Fin.sum_univ_three, Y3, K3, colIdx, u1_3, u2_3, Matrix.add_apply, vecMulVec_apply,
        Pi.star_apply, zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        exact hsum_01 (fun l => Y' (i, j0) (k, l) * K' (k, l) (i, j0))
          fun l hl => by
            simp only [K', Matrix.add_apply, vecMulVec_apply, Pi.star_apply, (hv_zero l hl k).1,
              (hv_zero l hl k).2, zero_mul, add_zero, mul_zero]
      · refine Finset.sum_congr rfl fun k _ => ?_
        exact hsum_01 (fun l => Y' (i, j1) (k, l) * K' (k, l) (i, j1))
          fun l hl => by
            simp only [K', Matrix.add_apply, vecMulVec_apply, Pi.star_apply, (hv_zero l hl k).1,
              (hv_zero l hl k).2, zero_mul, add_zero, mul_zero]
    have hRHS3 : (Y3 * (D2 ⊗ₖ (1 : Sq 3))).trace.re =
        (piece (rev Y') j0 j0 * D2).trace.re + (piece (rev Y') j1 j1 * D2).trace.re := by
      have hTrB_Y3 : TrB Y3 = piece (rev Y') j0 j0 + piece (rev Y') j1 j1 := by
        ext i k; simp [TrB, Fin.sum_univ_three, Y3, colIdx, piece, rev]
      rw [Matrix.trace_mul_comm, trace_kron_one_mul, hTrB_Y3, Matrix.mul_add, trace_add,
        Complex.add_re, Matrix.trace_mul_comm D2, Matrix.trace_mul_comm D2]
    rw [hLHS3, hRHS_cols]
    have hjne : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
    have hsub_le : (piece (rev Y') j0 j0 * D2).trace.re + (piece (rev Y') j1 j1 * D2).trace.re ≤
        ∑ j : Fin m, (piece (rev Y') j j * D2).trace.re := by
      have h1 : (piece (rev Y') j0 j0 * D2).trace.re + (piece (rev Y') j1 j1 * D2).trace.re =
          ∑ j ∈ ({j0, j1} : Finset (Fin m)), (piece (rev Y') j j * D2).trace.re := by
        rw [Finset.sum_pair hjne]
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hcol_D2_nn j
    linarith
  -- Case 2: `0 < M` (`PROOF_v148` filtered aggregation across all neutral columns `j ∈ S`)!
  have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
  let j0 : Fin m := ⟨0, by omega⟩
  let j1 : Fin m := ⟨1, by omega⟩
  have hjne : j0 ≠ j1 := by
    intro h; have := congrArg Fin.val h; simp [j0, j1] at this
  have hdisj : Disjoint ({j0, j1} : Finset (Fin m)) S := by
    rw [Finset.disjoint_left]
    intro j hj hjS
    have h2 := (Finset.mem_filter.mp hjS).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [j0, j1] at h2
  have hunion : ({j0, j1} : Finset (Fin m)) ∪ S = Finset.univ := by
    ext j; simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      mem_univ, true_and, iff_true]
    by_cases h2 : 2 ≤ j.val
    · exact Or.inr h2
    · left
      have : j.val = 0 ∨ j.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
  have hsum_splitC (f : Fin m → ℂ) : ∑ j : Fin m, f j = f j0 + f j1 + ∑ j ∈ S, f j := by
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair hjne]
  have hsum_splitR (f : Fin m → ℝ) : ∑ j : Fin m, f j = f j0 + f j1 + ∑ j ∈ S, f j := by
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair hjne]
  -- For each `j ∈ S`, construct `(Y_j, K_j)` on `2 × 3` and apply `bp_interp_2x3`!
  have hfold_term (j : Fin m) (hj : j ∈ S) :
      let w01 : ℝ := Mj j / M
      let U : Sq 2 := Uj j hj
      let u1_j : Fin 2 × Fin 3 → ℂ := fun p =>
        match p.2 with
        | 0 => v1 (p.1, j0)
        | 1 => v1 (p.1, j1)
        | 2 => ((Real.sqrt M : ℝ) : ℂ) * U p.1 0
      let u2_j : Fin 2 × Fin 3 → ℂ := fun p =>
        match p.2 with
        | 0 => v2 (p.1, j0)
        | 1 => v2 (p.1, j1)
        | 2 => ((Real.sqrt M : ℝ) : ℂ) * U p.1 1
      let K_j : State 2 3 := vecMulVec u1_j (star u1_j) + vecMulVec u2_j (star u2_j)
      let scale (k : Fin 3) : ℂ := match k with | 0 | 1 => ((Real.sqrt w01 : ℝ) : ℂ) | 2 => 1
      let idx (k : Fin 3) : Fin m := match k with | 0 => j0 | 1 => j1 | 2 => j
      let Y_j : State 2 3 := fun p q => star (scale p.2) * Y' (p.1, idx p.2) (q.1, idx q.2) * scale q.2
      (Y_j * K_j).trace.re ≤
        w01 * ((piece (rev Y') j0 j0 * D2).trace.re + (piece (rev Y') j1 j1 * D2).trace.re) +
          (piece (rev Y') j j * D2).trace.re := by
    intro w01 U u1_j u2_j K_j scale idx Y_j
    have hY_j_bp : IsProductPositive Y_j := by
      refine ⟨?_, fun a b => ?_⟩
      · ext ⟨i, r⟩ ⟨k, s⟩
        rw [conjTranspose_apply]
        simp only [Y_j, star_mul, star_star]
        rw [show star (Y' (k, idx s) (i, idx r)) = Y' (i, idx r) (k, idx s) from by
          simpa [conjTranspose_apply] using congrFun (congrFun hY'.1.eq (i, idx r)) (k, idx s)]
        ring
      · let b' : Fin m → ℂ := fun l =>
          (if l = j0 then scale 0 * b 0 else 0) +
          (if l = j1 then scale 1 * b 1 else 0) +
          (if l = j then scale 2 * b 2 else 0)
        have hjj0 : j ≠ j0 := by
          have := (Finset.mem_filter.mp hj).2; intro h; rw [h] at this; simp [j0] at this
        have hjj1 : j ≠ j1 := by
          have := (Finset.mem_filter.mp hj).2; intro h; rw [h] at this; simp [j1] at this
        have hb'0 : b' j0 = scale 0 * b 0 := by simp [b', hjne, hjj0.symm]
        have hb'1 : b' j1 = scale 1 * b 1 := by simp [b', hjne.symm, hjj1.symm]
        have hb'j : b' j = scale 2 * b 2 := by simp [b', hjj0, hjj1]
        have hb'other (l : Fin m) (h0 : l ≠ j0) (h1 : l ≠ j1) (h2 : l ≠ j) : b' l = 0 := by
          simp [b', h0, h1, h2]
        have hsum3 (f : Fin m → ℂ) (hf : ∀ l, l ≠ j0 → l ≠ j1 → l ≠ j → f l = 0) :
            ∑ l : Fin m, f l = f j0 + f j1 + f j := by
          have hsub : ∑ l : Fin m, f l = ∑ l ∈ ({j0, j1, j} : Finset (Fin m)), f l := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
            exact hf l hl.1 hl.2.1 hl.2.2
          rw [hsub, Finset.sum_insert (by simp [hjne, hjj0.symm]),
            Finset.sum_pair hjj1.symm]
          ring
        have heq : star (GurvitsBarnum.kroneckerVec a b) ⬝ᵥ Y_j *ᵥ GurvitsBarnum.kroneckerVec a b =
            star (GurvitsBarnum.kroneckerVec a b') ⬝ᵥ Y' *ᵥ GurvitsBarnum.kroneckerVec a b' := by
          simp only [dotProduct, mulVec, Fintype.sum_prod_type, GurvitsBarnum.kroneckerVec,
            Pi.star_apply, star_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hsum3 _ fun l h0 h1 h2 => by rw [hb'other l h0 h1 h2]; simp]
          simp only [Fin.sum_univ_three, hb'0, hb'1, hb'j, star_mul, Y_j, idx]
          have hinner (k : Fin 2) (r : Fin 3) :
              (∑ l : Fin m, Y' (i, idx r) (k, l) * (a k * b' l)) =
              ∑ s : Fin 3, Y' (i, idx r) (k, idx s) * scale s * (a k * b s) := by
            rw [hsum3 _ fun l h0 h1 h2 => by rw [hb'other l h0 h1 h2]; simp]
            simp only [Fin.sum_univ_three, hb'0, hb'1, hb'j, idx]; ring
          have h0 := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ => hinner k 0
          have h1 := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ => hinner k 1
          have h2 := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ => hinner k 2
          simp only [idx] at h0 h1 h2
          rw [h0, h1, h2]
          simp only [Finset.mul_sum, Fin.sum_univ_three]
          congr 1; congr 1 <;>
            (refine Finset.sum_congr rfl fun k _ => by ring)
          · refine Finset.sum_congr rfl fun k _ => by ring
        change 0 ≤ (star (GurvitsBarnum.kroneckerVec a b) ⬝ᵥ Y_j *ᵥ GurvitsBarnum.kroneckerVec a b).re
        rw [heq]; exact hY'.2 a b'
    -- Verify `u1_j, u2_j` are orthonormal and `TrB K_j = TrB K'`.
    have hU_mem : U ∈ unitaryGroup (Fin 2) ℂ := hUj_u j hj
    have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU_mem
    have hUhU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hU_mem
    have hsum_S_1 : ∑ l ∈ S, star (col1 l) ⬝ᵥ col1 l = (M : ℂ) := by
      have h1 (l : Fin m) : star (col1 l) ⬝ᵥ col1 l = (Mj l : ℂ) := dot_self_eq_re (col1 l)
      simp only [h1, ← Complex.ofReal_sum]; rfl
    have hsum_S_2 : ∑ l ∈ S, star (col2 l) ⬝ᵥ col2 l = (M : ℂ) := by
      have h1 (l : Fin m) (hl : l ∈ S) : star (col2 l) ⬝ᵥ col2 l = (Mj l : ℂ) := by
        rw [dot_self_eq_re, hcol_norm_eq l (Finset.mem_filter.mp hl).2]
      rw [Finset.sum_congr rfl h1, ← Complex.ofReal_sum]
    have hsum_S_12 : ∑ l ∈ S, star (col1 l) ⬝ᵥ col2 l = 0 :=
      Finset.sum_eq_zero fun l _ => hcol_orth l
    have hu1j_dot : star u1_j ⬝ᵥ u1_j = 1 := by
      have hU00 : ∑ i : Fin 2, star (U i 0) * U i 0 = 1 := by
        simpa [Matrix.mul_apply, conjTranspose_apply] using congrFun (congrFun hUhU 0) 0
      have hv1_tot : star v1 ⬝ᵥ v1 = 1 := by rw [dot_self_eq_re, hv1_norm, Complex.ofReal_one]
      have hv1_split : star v1 ⬝ᵥ v1 =
          (∑ i : Fin 2, star (v1 (i, j0)) * v1 (i, j0)) +
          (∑ i : Fin 2, star (v1 (i, j1)) * v1 (i, j1)) + (M : ℂ) := by
        have h1 : star v1 ⬝ᵥ v1 = ∑ l : Fin m, star (col1 l) ⬝ᵥ col1 l := by
          simp only [dotProduct, Fintype.sum_prod_type, col1, Pi.star_apply]; rw [Finset.sum_comm]
        rw [h1, hsum_splitC (fun l => star (col1 l) ⬝ᵥ col1 l), hsum_S_1]; rfl
      have h2 : star u1_j ⬝ᵥ u1_j =
          (∑ i : Fin 2, star (v1 (i, j0)) * v1 (i, j0)) +
          (∑ i : Fin 2, star (v1 (i, j1)) * v1 (i, j1)) +
          (M : ℂ) * ∑ i : Fin 2, star (U i 0) * U i 0 := by
        simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, u1_j, Pi.star_apply,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
        have hs : ((Real.sqrt M : ℝ) : ℂ) * ((Real.sqrt M : ℝ) : ℂ) = (M : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hM_nn]
        linear_combination (starRingEnd ℂ (U i 0) * U i 0) * hs
      rw [h2, hU00, mul_one, ← hv1_split, hv1_tot]
    have hu2j_dot : star u2_j ⬝ᵥ u2_j = 1 := by
      have hU11 : ∑ i : Fin 2, star (U i 1) * U i 1 = 1 := by
        simpa [Matrix.mul_apply, conjTranspose_apply] using congrFun (congrFun hUhU 1) 1
      have hv2_tot : star v2 ⬝ᵥ v2 = 1 := by rw [dot_self_eq_re, hv2_norm, Complex.ofReal_one]
      have hv2_split : star v2 ⬝ᵥ v2 =
          (∑ i : Fin 2, star (v2 (i, j0)) * v2 (i, j0)) +
          (∑ i : Fin 2, star (v2 (i, j1)) * v2 (i, j1)) + (M : ℂ) := by
        have h1 : star v2 ⬝ᵥ v2 = ∑ l : Fin m, star (col2 l) ⬝ᵥ col2 l := by
          simp only [dotProduct, Fintype.sum_prod_type, col2, Pi.star_apply]; rw [Finset.sum_comm]
        rw [h1, hsum_splitC (fun l => star (col2 l) ⬝ᵥ col2 l), hsum_S_2]; rfl
      have h2 : star u2_j ⬝ᵥ u2_j =
          (∑ i : Fin 2, star (v2 (i, j0)) * v2 (i, j0)) +
          (∑ i : Fin 2, star (v2 (i, j1)) * v2 (i, j1)) +
          (M : ℂ) * ∑ i : Fin 2, star (U i 1) * U i 1 := by
        simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, u2_j, Pi.star_apply,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
        have hs : ((Real.sqrt M : ℝ) : ℂ) * ((Real.sqrt M : ℝ) : ℂ) = (M : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hM_nn]
        linear_combination (starRingEnd ℂ (U i 1) * U i 1) * hs
      rw [h2, hU11, mul_one, ← hv2_split, hv2_tot]
    have hu12j_dot : star u1_j ⬝ᵥ u2_j = 0 := by
      have hU01 : ∑ i : Fin 2, star (U i 0) * U i 1 = 0 := by
        simpa [Matrix.mul_apply, conjTranspose_apply] using congrFun (congrFun hUhU 0) 1
      have hv12_split : star v1 ⬝ᵥ v2 =
          (∑ i : Fin 2, star (v1 (i, j0)) * v2 (i, j0)) +
          (∑ i : Fin 2, star (v1 (i, j1)) * v2 (i, j1)) := by
        have h1 : star v1 ⬝ᵥ v2 = ∑ l : Fin m, star (col1 l) ⬝ᵥ col2 l := by
          simp only [dotProduct, Fintype.sum_prod_type, col1, col2, Pi.star_apply]; rw [Finset.sum_comm]
        rw [h1, hsum_splitC (fun l => star (col1 l) ⬝ᵥ col2 l), hsum_S_12, add_zero]; rfl
      have h2 : star u1_j ⬝ᵥ u2_j =
          (∑ i : Fin 2, star (v1 (i, j0)) * v2 (i, j0)) +
          (∑ i : Fin 2, star (v1 (i, j1)) * v2 (i, j1)) +
          (M : ℂ) * ∑ i : Fin 2, star (U i 0) * U i 1 := by
        simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, u1_j, u2_j, Pi.star_apply,
          Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
        have hs : ((Real.sqrt M : ℝ) : ℂ) * ((Real.sqrt M : ℝ) : ℂ) = (M : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hM_nn]
        linear_combination (starRingEnd ℂ (U i 0) * U i 1) * hs
      rw [h2, hU01, mul_zero, add_zero, ← hv12_split, hv12_orth]
    have hKj_h : K_j.IsHermitian :=
      (posSemidef_vecMulVec_self_star u1_j).isHermitian.add (posSemidef_vecMulVec_self_star u2_j).isHermitian
    have hvv_mul (a b c d : Fin 2 × Fin 3 → ℂ) :
        vecMulVec a (star b) * vecMulVec c (star d) = (star b ⬝ᵥ c) • vecMulVec a (star d) := by
      ext p q; simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
        smul_eq_mul, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ => by ring
    have hKj_id : K_j * K_j = K_j := by
      have hu21 : star u2_j ⬝ᵥ u1_j = 0 := by
        have := congrArg star hu12j_dot
        simpa only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star, star_zero] using this
      dsimp only [K_j]
      rw [add_mul, mul_add, mul_add, hvv_mul, hvv_mul, hvv_mul, hvv_mul, hu1j_dot, hu2j_dot,
        hu12j_dot, hu21]; simp
    have hKj_tr : K_j.trace = 2 := by
      dsimp only [K_j]
      rw [trace_add, trace_vecMulVec, trace_vecMulVec, dotProduct_comm u1_j, dotProduct_comm u2_j,
        hu1j_dot, hu2j_dot]; norm_num
    have hTrB_Kj : TrB K_j = TrB K' := by
      ext a c
      have hUU_ac : U a 0 * star (U c 0) + U a 1 * star (U c 1) = if a = c then 1 else 0 := by
        simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply] using
          congrFun (congrFun hUU a) c
      have hS_ac : ∑ l ∈ S, (v1 (a, l) * star (v1 (c, l)) + v2 (a, l) * star (v2 (c, l))) =
          (M : ℂ) * (if a = c then 1 else 0) := by
        have hterm (l : Fin m) (hl : l ∈ S) :
            v1 (a, l) * star (v1 (c, l)) + v2 (a, l) * star (v2 (c, l)) =
              (Mj l : ℂ) * (if a = c then 1 else 0) := by
          have hUl_uu : Uj l hl * (Uj l hl)ᴴ = 1 := mem_unitaryGroup_iff.mp (hUj_u l hl)
          have hUl_ac : Uj l hl a 0 * star (Uj l hl c 0) + Uj l hl a 1 * star (Uj l hl c 1) =
              if a = c then 1 else 0 := by
            simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply] using
              congrFun (congrFun hUl_uu a) c
          change col1 l a * star (col1 l c) + col2 l a * star (col2 l c) = _
          rw [hUj_1 l hl a, hUj_1 l hl c, hUj_2 l hl a, hUj_2 l hl c]
          simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
          have hs : ((Real.sqrt (Mj l) : ℝ) : ℂ) * ((Real.sqrt (Mj l) : ℝ) : ℂ) = (Mj l : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hMj_nn l)]
          rw [← hUl_ac]
          simp only [Complex.star_def]
          linear_combination (Uj l hl a 0 * (starRingEnd ℂ) (Uj l hl c 0) +
            Uj l hl a 1 * (starRingEnd ℂ) (Uj l hl c 1)) * hs
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Complex.ofReal_sum]
      simp only [TrB, K_j, K', Matrix.add_apply, vecMulVec_apply, Pi.star_apply]
      rw [hsum_splitC (fun l => v1 (a, l) * star (v1 (c, l)) + v2 (a, l) * star (v2 (c, l))),
        hS_ac, Fin.sum_univ_three]
      simp only [u1_j, u2_j, star_mul, Complex.star_def, Complex.conj_ofReal]
      have hs : ((Real.sqrt M : ℝ) : ℂ) * ((Real.sqrt M : ℝ) : ℂ) = (M : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hM_nn]
      rw [← hUU_ac]
      simp only [Complex.star_def]
      linear_combination (U a 0 * (starRingEnd ℂ) (U c 0) + U a 1 * (starRingEnd ℂ) (U c 1)) * hs
    have h23 := bp_interp_2x3 hd0 hd1 hb0 hb1 hKj_h hKj_id hKj_tr
      (by rw [hTrB_Kj]; exact hK'00) (by rw [hTrB_Kj]; exact hK'01) hY_j_bp
    have hRHS_j : (Y_j * (D2 ⊗ₖ (1 : Sq 3))).trace.re =
        w01 * ((piece (rev Y') j0 j0 * D2).trace.re + (piece (rev Y') j1 j1 * D2).trace.re) +
          (piece (rev Y') j j * D2).trace.re := by
      have hw01_nn : 0 ≤ w01 := div_nonneg (hMj_nn j) hM_pos.le
      have hsc_sq : star ((Real.sqrt w01 : ℝ) : ℂ) * ((Real.sqrt w01 : ℝ) : ℂ) = (w01 : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hw01_nn]
      have hTrB_Yj : TrB Y_j = (w01 : ℂ) • piece (rev Y') j0 j0 +
          (w01 : ℂ) • piece (rev Y') j1 j1 + piece (rev Y') j j := by
        ext i k
        simp only [TrB, Fin.sum_univ_three, Y_j, scale, idx, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, piece, rev, Prod.swap_prod_mk, star_one, one_mul, mul_one]
        linear_combination (Y' (i, j0) (k, j0) + Y' (i, j1) (k, j1)) * hsc_sq
      rw [Matrix.trace_mul_comm, trace_kron_one_mul, hTrB_Yj, Matrix.mul_add, Matrix.mul_add,
        Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_add, trace_smul, trace_smul,
        smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.add_re,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul,
        Matrix.trace_mul_comm D2, Matrix.trace_mul_comm D2, Matrix.trace_mul_comm D2]
      ring
    linarith [h23, hRHS_j]
  -- Cleanly write the summed bound by expanding `(Y_j * K_j).trace.re` directly for each `j ∈ S`:
  have hfold_exp (j : Fin m) (hj : j ∈ S) :
      (Mj j / M) * (∑ a ∈ ({j0, j1} : Finset (Fin m)), ∑ c ∈ ({j0, j1} : Finset (Fin m)),
        (piece (rev Y') a c * piece (rev K') c a).trace.re) +
      (∑ a ∈ ({j0, j1} : Finset (Fin m)),
        ((piece (rev Y') a j * piece (rev K') j a).trace.re +
         (piece (rev Y') j a * piece (rev K') a j).trace.re)) +
      M * blockTr (rev Y') j ≤
      (Mj j / M) * ((piece (rev Y') j0 j0 * D2).trace.re + (piece (rev Y') j1 j1 * D2).trace.re) +
        (piece (rev Y') j j * D2).trace.re := by
    have hft := hfold_term j hj
    dsimp only at hft
    let w01 : ℝ := Mj j / M
    let U : Sq 2 := Uj j hj
    let u1_j : Fin 2 × Fin 3 → ℂ := fun p =>
      match p.2 with | 0 => v1 (p.1, j0) | 1 => v1 (p.1, j1) | 2 => ((Real.sqrt M : ℝ) : ℂ) * U p.1 0
    let u2_j : Fin 2 × Fin 3 → ℂ := fun p =>
      match p.2 with | 0 => v2 (p.1, j0) | 1 => v2 (p.1, j1) | 2 => ((Real.sqrt M : ℝ) : ℂ) * U p.1 1
    let K_j : State 2 3 := vecMulVec u1_j (star u1_j) + vecMulVec u2_j (star u2_j)
    let scale (k : Fin 3) : ℂ := match k with | 0 | 1 => ((Real.sqrt w01 : ℝ) : ℂ) | 2 => 1
    let idx (k : Fin 3) : Fin m := match k with | 0 => j0 | 1 => j1 | 2 => j
    let Y_j : State 2 3 := fun p q => star (scale p.2) * Y' (p.1, idx p.2) (q.1, idx q.2) * scale q.2
    suffices heq : (Y_j * K_j).trace.re =
        (Mj j / M) * (∑ a ∈ ({j0, j1} : Finset (Fin m)), ∑ c ∈ ({j0, j1} : Finset (Fin m)),
          (piece (rev Y') a c * piece (rev K') c a).trace.re) +
        (∑ a ∈ ({j0, j1} : Finset (Fin m)),
          ((piece (rev Y') a j * piece (rev K') j a).trace.re +
           (piece (rev Y') j a * piece (rev K') a j).trace.re)) +
        M * blockTr (rev Y') j by
      linarith
    -- Verify the 3-block identity: `{0,1}×{0,1}` gets `w01`, `{0,1}↔2` gets `√w01 * √M = √(Mj j)`, `2×2` gets `M * Tr(Y'_{jj})`.
    have hw01_nn : 0 ≤ Mj j / M := div_nonneg (hMj_nn j) hM_pos.le
    have hsc2 : star ((Real.sqrt (Mj j / M) : ℝ) : ℂ) * ((Real.sqrt (Mj j / M) : ℝ) : ℂ) = ((Mj j / M : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hw01_nn]
    have hscM : ((Real.sqrt (Mj j / M) : ℝ) : ℂ) * ((Real.sqrt M : ℝ) : ℂ) = ((Real.sqrt (Mj j) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul hw01_nn, div_mul_cancel₀ _ hM_pos.ne']
    have hscM' : star ((Real.sqrt (Mj j / M) : ℝ) : ℂ) * ((Real.sqrt M : ℝ) : ℂ) = ((Real.sqrt (Mj j) : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]; exact hscM
    have hMM : ((Real.sqrt M : ℝ) : ℂ) * ((Real.sqrt M : ℝ) : ℂ) = (M : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hM_nn]
    have hUU : Uj j hj * (Uj j hj)ᴴ = 1 := mem_unitaryGroup_iff.mp (hUj_u j hj)
    have hU_entry (a c : Fin 2) :
        Uj j hj a 0 * star (Uj j hj c 0) + Uj j hj a 1 * star (Uj j hj c 1) = if a = c then 1 else 0 := by
      simpa [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply] using
        congrFun (congrFun hUU a) c
    have hblk_01 (a c : Fin m) :
        (∑ i : Fin 2, ∑ k : Fin 2, (star ((Real.sqrt (Mj j / M) : ℝ) : ℂ) * Y' (i, a) (k, c) *
          ((Real.sqrt (Mj j / M) : ℝ) : ℂ) * (v1 (k, c) * star (v1 (i, a)) + v2 (k, c) * star (v2 (i, a)))).re) =
        (Mj j / M) * (piece (rev Y') a c * piece (rev K') c a).trace.re := by
      simp only [piece, rev, Prod.swap_prod_mk, Matrix.trace, Matrix.diag, Matrix.mul_apply, K',
        Matrix.add_apply, vecMulVec_apply, Pi.star_apply, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      have : star ((Real.sqrt (Mj j / M) : ℝ) : ℂ) * Y' (i, a) (k, c) * ((Real.sqrt (Mj j / M) : ℝ) : ℂ) *
          (v1 (k, c) * star (v1 (i, a)) + v2 (k, c) * star (v2 (i, a))) =
          ((Mj j / M : ℝ) : ℂ) * (Y' (i, a) (k, c) * (v1 (k, c) * star (v1 (i, a)) + v2 (k, c) * star (v2 (i, a)))) := by
        linear_combination (Y' (i, a) (k, c) * (v1 (k, c) * star (v1 (i, a)) + v2 (k, c) * star (v2 (i, a)))) * hsc2
      rw [this, Complex.re_ofReal_mul]
    have hblk_a2 (a : Fin m) :
        (∑ i : Fin 2, ∑ k : Fin 2, (star ((Real.sqrt (Mj j / M) : ℝ) : ℂ) * Y' (i, a) (k, j) * 1 *
          (((Real.sqrt M : ℝ) : ℂ) * Uj j hj k 0 * star (v1 (i, a)) +
           ((Real.sqrt M : ℝ) : ℂ) * Uj j hj k 1 * star (v2 (i, a)))).re) =
        (piece (rev Y') a j * piece (rev K') j a).trace.re := by
      simp only [piece, rev, Prod.swap_prod_mk, Matrix.trace, Matrix.diag, Matrix.mul_apply, K',
        Matrix.add_apply, vecMulVec_apply, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      congr 1
      change _ = Y' (i, a) (k, j) * (col1 j k * star (v1 (i, a)) + col2 j k * star (v2 (i, a)))
      rw [hUj_1 j hj k, hUj_2 j hj k]
      linear_combination (Y' (i, a) (k, j) * (Uj j hj k 0 * star (v1 (i, a)) + Uj j hj k 1 * star (v2 (i, a)))) * hscM'
    have hblk_2a (a : Fin m) :
        (∑ i : Fin 2, ∑ k : Fin 2, (star (1 : ℂ) * Y' (i, j) (k, a) * ((Real.sqrt (Mj j / M) : ℝ) : ℂ) *
          (v1 (k, a) * star (((Real.sqrt M : ℝ) : ℂ) * Uj j hj i 0) +
           v2 (k, a) * star (((Real.sqrt M : ℝ) : ℂ) * Uj j hj i 1))).re) =
        (piece (rev Y') j a * piece (rev K') a j).trace.re := by
      simp only [piece, rev, Prod.swap_prod_mk, Matrix.trace, Matrix.diag, Matrix.mul_apply, K',
        Matrix.add_apply, vecMulVec_apply, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      congr 1
      change _ = Y' (i, j) (k, a) * (v1 (k, a) * star (col1 j i) + v2 (k, a) * star (col2 j i))
      rw [hUj_1 j hj i, hUj_2 j hj i]
      simp only [star_mul, star_one, one_mul, Complex.star_def, Complex.conj_ofReal]
      linear_combination (Y' (i, j) (k, a) * (v1 (k, a) * (starRingEnd ℂ) (Uj j hj i 0) +
        v2 (k, a) * (starRingEnd ℂ) (Uj j hj i 1))) * hscM
    have hblk_22 :
        (∑ i : Fin 2, ∑ k : Fin 2, (star (1 : ℂ) * Y' (i, j) (k, j) * 1 *
          (((Real.sqrt M : ℝ) : ℂ) * Uj j hj k 0 * star (((Real.sqrt M : ℝ) : ℂ) * Uj j hj i 0) +
           ((Real.sqrt M : ℝ) : ℂ) * Uj j hj k 1 * star (((Real.sqrt M : ℝ) : ℂ) * Uj j hj i 1))).re) =
        M * blockTr (rev Y') j := by
      simp only [blockTr, piece, rev, Prod.swap_prod_mk, Matrix.trace, Matrix.diag, Complex.re_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hinner (k : Fin 2) :
          (star (1 : ℂ) * Y' (i, j) (k, j) * 1 *
            (((Real.sqrt M : ℝ) : ℂ) * Uj j hj k 0 * star (((Real.sqrt M : ℝ) : ℂ) * Uj j hj i 0) +
             ((Real.sqrt M : ℝ) : ℂ) * Uj j hj k 1 * star (((Real.sqrt M : ℝ) : ℂ) * Uj j hj i 1))).re =
          if k = i then M * (Y' (i, j) (i, j)).re else 0 := by
        have heq : star (1 : ℂ) * Y' (i, j) (k, j) * 1 *
            (((Real.sqrt M : ℝ) : ℂ) * Uj j hj k 0 * star (((Real.sqrt M : ℝ) : ℂ) * Uj j hj i 0) +
             ((Real.sqrt M : ℝ) : ℂ) * Uj j hj k 1 * star (((Real.sqrt M : ℝ) : ℂ) * Uj j hj i 1)) =
            (M : ℂ) * Y' (i, j) (k, j) * (if k = i then 1 else 0) := by
          rw [← hU_entry k i]
          simp only [star_mul, star_one, one_mul, mul_one, Complex.star_def, Complex.conj_ofReal]
          linear_combination (Y' (i, j) (k, j) * (Uj j hj k 0 * (starRingEnd ℂ) (Uj j hj i 0) +
            Uj j hj k 1 * (starRingEnd ℂ) (Uj j hj i 1))) * hMM
        rw [heq]; by_cases hki : k = i
        · subst hki; simp
        · simp [hki]
      rw [Finset.sum_congr rfl fun k _ => hinner k]; simp
    conv_lhs =>
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, Y_j, K_j, scale, idx, u1_j, u2_j, w01, U,
        Matrix.add_apply, vecMulVec_apply, Pi.star_apply, Complex.re_sum, Complex.add_re,
        Finset.sum_add_distrib]
    conv_rhs => simp only [Finset.sum_pair hjne, mul_add]
    linarith only [hblk_01 j0 j0, hblk_01 j0 j1, hblk_01 j1 j0, hblk_01 j1 j1,
      hblk_a2 j0, hblk_a2 j1, hblk_2a j0, hblk_2a j1, hblk_22]
  -- Sum `hfold_exp` over `j ∈ S`!
  have hsum_w01 : ∑ j ∈ S, Mj j / M = 1 := by
    rw [← Finset.sum_div]; exact div_self hM_pos.ne'
  have hsum_ineq := Finset.sum_le_sum fun j hj => hfold_exp j hj
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum_w01, one_mul] at hsum_ineq
  -- Compare neutral block `∑_{a ∈ S} ∑_{c ∈ S} Re Tr(Y'_{ac} K'_{ca})` with `M * ∑_{j ∈ S} blockTr (rev Y') j`!
  have hneutral_dom :
      ∑ a ∈ S, ∑ c ∈ S, (piece (rev Y') a c * piece (rev K') c a).trace.re ≤
        M * ∑ j ∈ S, blockTr (rev Y') j := by
    have hpair (a c : Fin m) (ha : a ∈ S) (hc : c ∈ S) :
        (piece (rev Y') a c * piece (rev K') c a).trace.re ≤
          Real.sqrt (Mj a * blockTr (rev Y') a) * Real.sqrt (Mj c * blockTr (rev Y') c) := by
      have hK_ca : piece (rev K') c a =
          ((Real.sqrt (Mj c) * Real.sqrt (Mj a) : ℝ) : ℂ) • (Uj c hc * (Uj a ha)ᴴ) := by
        ext i k
        simp only [piece, rev, Prod.swap_prod_mk, K', Matrix.add_apply, vecMulVec_apply,
          Pi.star_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, conjTranspose_apply,
          Fin.sum_univ_two]
        change col1 c i * star (col1 a k) + col2 c i * star (col2 a k) = _
        rw [hUj_1 c hc i, hUj_1 a ha k, hUj_2 c hc i, hUj_2 a ha k]
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]; ring
      rw [hK_ca, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      have hU_prod : Uj c hc * (Uj a ha)ᴴ ∈ unitaryGroup (Fin 2) ℂ :=
        Submonoid.mul_mem _ (hUj_u c hc) (by
          rw [mem_unitaryGroup_iff']; change (Uj a ha)ᴴᴴ * (Uj a ha)ᴴ = 1
          rw [conjTranspose_conjTranspose]; exact mem_unitaryGroup_iff.mp (hUj_u a ha))
      have hbdd : Bdd 1 (Uj c hc * (Uj a ha)ᴴ) := unitary_bdd_one hU_prod
      have hpb := (le_abs_self _).trans (piece_pair_bound (by norm_num : 0 < 2) (rev_bp hY') hbdd a c)
      have hmul := mul_le_mul_of_nonneg_left hpb (mul_nonneg (Real.sqrt_nonneg (Mj c)) (Real.sqrt_nonneg (Mj a)))
      have hrhs_eq : Real.sqrt (Mj c) * Real.sqrt (Mj a) * Real.sqrt (blockTr (rev Y') a * blockTr (rev Y') c) =
          Real.sqrt (Mj a * blockTr (rev Y') a) * Real.sqrt (Mj c * blockTr (rev Y') c) := by
        rw [Real.sqrt_mul (blockTr_pos (rev_bp hY') a), Real.sqrt_mul (hMj_nn a),
          Real.sqrt_mul (hMj_nn c)]
        ring
      linarith
    have hsum1 : ∑ a ∈ S, ∑ c ∈ S, (piece (rev Y') a c * piece (rev K') c a).trace.re ≤
        (∑ a ∈ S, Real.sqrt (Mj a * blockTr (rev Y') a)) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun c hc => hpair a c ha hc
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun a => Real.sqrt (Mj a))
      (fun a => Real.sqrt (blockTr (rev Y') a))
    have hcs_lhs : ∑ a ∈ S, Real.sqrt (Mj a) * Real.sqrt (blockTr (rev Y') a) =
        ∑ a ∈ S, Real.sqrt (Mj a * blockTr (rev Y') a) :=
      Finset.sum_congr rfl fun a _ => (Real.sqrt_mul (hMj_nn a) _).symm
    have hcs_r1 : ∑ a ∈ S, Real.sqrt (Mj a) ^ 2 = M :=
      Finset.sum_congr rfl fun a _ => Real.sq_sqrt (hMj_nn a)
    have hcs_r2 : ∑ a ∈ S, Real.sqrt (blockTr (rev Y') a) ^ 2 = ∑ a ∈ S, blockTr (rev Y') a :=
      Finset.sum_congr rfl fun a _ => Real.sq_sqrt (blockTr_pos (rev_bp hY') a)
    rw [hcs_lhs, hcs_r1, hcs_r2] at hcs
    exact hsum1.trans hcs
  -- Express `(Y' * K').trace.re` as sum of `{0,1}×{0,1}`, `{0,1}↔S`, and `S×S` blocks!
  have hLHS_decomp : (Y' * K').trace.re =
      (∑ a ∈ ({j0, j1} : Finset (Fin m)), ∑ c ∈ ({j0, j1} : Finset (Fin m)),
        (piece (rev Y') a c * piece (rev K') c a).trace.re) +
      (∑ j ∈ S, ∑ a ∈ ({j0, j1} : Finset (Fin m)),
        ((piece (rev Y') a j * piece (rev K') j a).trace.re +
         (piece (rev Y') j a * piece (rev K') a j).trace.re)) +
      ∑ a ∈ S, ∑ c ∈ S, (piece (rev Y') a c * piece (rev K') c a).trace.re := by
    have hfull : (Y' * K').trace.re =
        ∑ a : Fin m, ∑ c : Fin m, (piece (rev Y') a c * piece (rev K') c a).trace.re := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, piece, rev,
        Prod.swap_prod_mk, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hfull]
    have hsplit2 (f : Fin m → ℝ) :
        ∑ j : Fin m, f j = (∑ j ∈ ({j0, j1} : Finset (Fin m)), f j) + ∑ j ∈ S, f j := by
      rw [← hunion, Finset.sum_union hdisj]
    have h1 (a : Fin m) : ∑ c : Fin m, (piece (rev Y') a c * piece (rev K') c a).trace.re =
        (∑ c ∈ ({j0, j1} : Finset (Fin m)), (piece (rev Y') a c * piece (rev K') c a).trace.re) +
        ∑ c ∈ S, (piece (rev Y') a c * piece (rev K') c a).trace.re := hsplit2 _
    simp_rw [h1]
    rw [Finset.sum_add_distrib,
      hsplit2 (fun a => ∑ c ∈ ({j0, j1} : Finset (Fin m)), (piece (rev Y') a c * piece (rev K') c a).trace.re),
      hsplit2 (fun a => ∑ c ∈ S, (piece (rev Y') a c * piece (rev K') c a).trace.re)]
    have hswap1 : (∑ a ∈ ({j0, j1} : Finset (Fin m)), ∑ j ∈ S, (piece (rev Y') a j * piece (rev K') j a).trace.re) =
        ∑ j ∈ S, ∑ a ∈ ({j0, j1} : Finset (Fin m)), (piece (rev Y') a j * piece (rev K') j a).trace.re :=
      Finset.sum_comm
    simp only [Finset.sum_add_distrib]
    linarith [hswap1]
  rw [hLHS_decomp, hRHS_cols, hsum_splitR (fun j => (piece (rev Y') j j * D2).trace.re)]
  simp only [Finset.sum_add_distrib]
  linarith only [hsum_ineq, hneutral_dom]

end TwoLargestFold
end OpenQuantumProblem15
