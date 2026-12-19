module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Phase

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Phase
open Blocks PurityContact GurvitsBarnum
variable {n m : ℕ}

theorem cost_sum (W : State n m) (x : Fin n → ℂ) (U : Sq m)
    (hu : U ∈ unitaryGroup _ ℂ) :
    ∑ j, (L W x (fun k => U k j) x (fun k => U k j)).re = (Blocks.eval W x).trace.re := by
  have he (v : Fin m → ℂ) : L W x v x v = star v ⬝ᵥ (Blocks.eval W x).mulVec v := by
    simp only [L,kroneckerVec,Blocks.eval,dotProduct,mulVec,Pi.star_apply,star_mul,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type,Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold piece; ring
  simp only [he,entry_pair,← Complex.re_sum]
  change ((Uᴴ * Blocks.eval W x * U).trace).re = _
  rw [trace_mul_cycle,show U*Uᴴ=1 from mem_unitaryGroup_iff.mp hu,Matrix.one_mul]

theorem marginal_cost {W : State n m} {d : Fin n → ℝ}
    (hd : ∀ i j, (piece W i j).trace = if i=j then (d i:ℂ) else 0)
    (x : Fin n → ℂ) :
    (Blocks.eval W x).trace.re = ∑ i, d i * ‖x i‖^2 := by
  simp only [Blocks.eval,trace_sum,trace_smul,hd,smul_eq_mul,mul_ite,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm (star _),Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,
    ← Complex.ofReal_mul,Complex.ofReal_re,mul_comm]

theorem weighted (W : State n m) (hw : IsProductPositive W)
    (x : Fin n → ℂ) (U : Sq m) (hu : U ∈ unitaryGroup _ ℂ) (i : Fin m)
    (s : Fin m → ℝ) (c : ℝ) (hc : 0 ≤ c) (hs : ∀ j, i ≠ j → (s i/s j)^2 ≤ c) :
    (∑ j, if i=j then 0 else
        (s i/s j)^2 * (L W x (fun k => U k j) x (fun k => U k j)).re) ≤
      c * (Blocks.eval W x).trace.re := by
  rw [← cost_sum W x U hu,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h : 0 ≤ (L W x (fun k => U k j) x (fun k => U k j)).re := hw.2 x (fun k => U k j)
  split
  · exact mul_nonneg hc h
  · exact mul_le_mul_of_nonneg_right (hs j ‹_›) h

theorem price {W : State n m} (hw : IsProductPositive W)
    {d : Fin n → ℝ} (hd : ∀ i j, (piece W i j).trace = if i=j then (d i:ℂ) else 0)
    (a b : ℝ) (hb : 0 < b) (ha : b ≤ a) (p : Fin n)
    (h1 : ∀ k, d k ≤ a^2) (h2 : ∀ k, k ≠ p → d k ≤ b^2)
    (y : Fin m → Fin n → ℂ) (U : Sq m) (hu : U ∈ unitaryGroup _ ℂ)
    (o : Fin m) (hy : ∀ i, i ≠ o → y i p = 0) :
    let v := ∑ i, kroneckerVec (y i) (fun k => U k i)
    0 ≤ (form W v v).re + a*b*(∑ i, ∑ k, ‖y i k‖^2) := by
  have ha0 := hb.trans_le ha
  let s := fun i : Fin m => if i=o then Real.sqrt (b/a) else 1
  have hs (i) : 0 < s i := by unfold s; split <;> positivity
  have hh := twirl hw y (fun i k => U k i) s hs
  dsimp only at hh ⊢
  apply le_trans hh
  apply add_le_add le_rfl
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hi : i=o
  · refine (weighted W hw (y i) U hu i s (b/a) (by positivity) ?_).trans ?_
    · intro j hj
      subst i
      simp [s,Ne.symm hj,Real.sq_sqrt (by positivity : 0 ≤ b/a)]
    rw [marginal_cost hd,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [div_mul_eq_mul_div,div_le_iff₀ ha0]
    nlinarith [mul_le_mul_of_nonneg_left (h1 k) hb.le]
  · refine (weighted W hw (y i) U hu i s (a/b) (by positivity) ?_).trans ?_
    · intro j _
      by_cases hj : j=o
      · simp [s,hi,hj,inv_pow,Real.sq_sqrt (by positivity : 0 ≤ b/a)]
      · simpa [s,hi,hj] using (one_le_div hb).mpr ha
    rw [marginal_cost hd,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hk : k=p
    · simp [hk,hy i hi]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [div_mul_eq_mul_div,div_le_iff₀ hb]
    nlinarith [mul_le_mul_of_nonneg_left (h2 k hk) ha0.le]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem column_of_ne (i : ι) (x : ι → ℂ) (hx : star x ⬝ᵥ x = 1) (hi : x i ≠ 1) :
    ∃ U ∈ Matrix.unitaryGroup ι ℂ, ∀ j, U j i = x j := by
  let e : ι → ℂ := Pi.single i 1
  let v := e-x
  let T := vecMulVec v (star v)
  let c := (1-star (x i))⁻¹
  have he : star e ⬝ᵥ e = 1 := by simp [e,dotProduct,Pi.single_apply,apply_ite (star : ℂ → ℂ)]
  have he' : star e ⬝ᵥ x = x i := by
    simp [e,dotProduct,Pi.single_apply,apply_ite (star : ℂ → ℂ),ite_mul]
  have he'' : star x ⬝ᵥ e = star (x i) := by
    simp [e,dotProduct,Pi.single_apply,mul_ite]
  have hn : star v ⬝ᵥ v = 2 - x i - star (x i) := by
    rw [show v = e-x from rfl,star_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,
      he,he',he'',hx]
    ring
  have ht : T * T = (2 - x i - star (x i)) • T := by
    ext j k : 2
    rw [← hn]
    simp only [Matrix.mul_apply,T,vecMulVec_apply,dotProduct,Matrix.smul_apply,smul_eq_mul,
      Pi.star_apply,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hs : star T = T := (posSemidef_vecMulVec_self_star v).isHermitian.eq
  have h0 := sub_ne_zero.mpr (Ne.symm hi)
  have h1 : 1-star (x i) ≠ 0 := by simpa using star_ne_zero.mpr h0
  have hcc : c * (star c * (2-x i-star (x i))) = c + star c := by
    simp only [c,star_inv₀,star_sub,star_one,star_star]
    field_simp
    ring
  refine ⟨1-c • T,?_,?_⟩
  · rw [Matrix.mem_unitaryGroup_iff,star_sub,star_one,star_smul,hs,
      sub_mul,one_mul,mul_sub,mul_one,Matrix.smul_mul,Matrix.mul_smul,ht,
      smul_smul,smul_smul]
    rw [show c * star c * (2 - x i - star (x i)) = c + star c by rw [mul_assoc,hcc],add_smul]
    abel
  intro j
  have hv : star (v i) = 1-star (x i) := by simp [v,e]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,T,vecMulVec_apply,Pi.star_apply,hv]
  rw [mul_left_comm,show c * (1-star (x i)) = 1 from inv_mul_cancel₀ h1,mul_one]
  rw [show (1 : Matrix ι ι ℂ) j i = e j by simp [e,Matrix.one_apply,Pi.single_apply]]
  change e j - (e j - x j) = x j
  abel

theorem column (i : ι) (x : ι → ℂ) (hx : star x ⬝ᵥ x = 1) :
    ∃ U ∈ Matrix.unitaryGroup ι ℂ, ∀ j, U j i = x j := by
  by_cases hi : x i = 1
  · have hh : star (-x) ⬝ᵥ (-x) = 1 := by simp [hx]
    obtain ⟨U,hu,he⟩ := column_of_ne i (-x) hh (by simp [hi]; norm_num)
    exact ⟨-U,by simpa [mem_unitaryGroup_iff] using hu,fun j => by simp [he]⟩

  exact column_of_ne i x hx hi

theorem align (o : Fin m) (x : Fin m → ℂ) :
    ∃ U ∈ Matrix.unitaryGroup (Fin m) ℂ, ∀ i, i ≠ o → (Uᴴ *ᵥ x) i = 0 := by
  by_cases hx : x = 0
  · exact ⟨1,Submonoid.one_mem _,by simp [hx]⟩
  obtain ⟨c,hc,h⟩ := normalize_factor hx
  obtain ⟨U,hu,he⟩ := column o _ h
  refine ⟨U,hu,?_⟩
  intro i hi
  apply mul_left_cancel₀ hc
  change (c • (Uᴴ *ᵥ x)) i = _
  rw [← Matrix.mulVec_smul,mul_zero,show c • x = fun k => U k o from funext (fun k => (he k).symm)]
  change (Uᴴ*U) i o = _
  rw [show Uᴴ*U=1 from mem_unitaryGroup_iff'.mp hu,Matrix.one_apply_ne hi]

theorem negative_bound {W : State n m} (hw : IsProductPositive W)
    {d : Fin n → ℝ} (hd : ∀ i j, (piece W i j).trace = if i=j then (d i:ℂ) else 0)
    (a b : ℝ) (hb : 0 < b) (ha : b ≤ a) (p : Fin n)
    (h1 : ∀ k, d k ≤ a^2) (h2 : ∀ k, k ≠ p → d k ≤ b^2)
    (o : Fin m) (v : Vec n m) :
    0 ≤ (form W v v).re + a*b*(star v ⬝ᵥ v).re := by
  let row := fun k j => v (k,j)
  obtain ⟨U,hu,hy⟩ := align o (row p)
  let y := fun i k => (Uᴴ *ᵥ row k) i
  have hh := price hw hd a b hb ha p h1 h2 y U hu o hy
  have huu : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
  have recov : ∑ i, kroneckerVec (y i) (fun k => U k i) = v := by
    funext ⟨k,j⟩
    simp only [Finset.sum_apply,kroneckerVec,y,mul_comm _ (U j _)]
    change (U *ᵥ (Uᴴ *ᵥ row k)) j = _
    rw [mulVec_mulVec,huu,one_mulVec]
  have hnorm : (∑ i, ∑ k, ‖y i k‖^2) = (star v ⬝ᵥ v).re := by
    rw [Finset.sum_comm]
    have hr (k) : ∑ i, ‖y i k‖^2 = (star (row k) ⬝ᵥ row k).re := by
      have he := Contr.vn_mulVec_sq Uᴴ (row k)
      rw [conjTranspose_conjTranspose,huu,one_mulVec] at he
      rw [← he,Contr.vn_sq]
      simp only [dotProduct,Complex.re_sum,Pi.star_apply,y]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mul_comm (star _),Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,
          Complex.ofReal_re]
    simp only [hr,dotProduct,Fintype.sum_prod_type,Complex.re_sum,Pi.star_apply,row]
  dsimp only at hh
  rwa [recov,hnorm] at hh

theorem shifted_psd {W : State n m} (hw : IsProductPositive W)
    {d : Fin n → ℝ} (hd : ∀ i j, (piece W i j).trace = if i=j then (d i:ℂ) else 0)
    (a b : ℝ) (hb : 0 < b) (ha : b ≤ a) (p : Fin n)
    (h1 : ∀ k, d k ≤ a^2) (h2 : ∀ k, k ≠ p → d k ≤ b^2) (o : Fin m) :
    (W + (a*b) • (1 : State n m)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  have hh : (W + (a*b) • (1 : State n m)).IsHermitian := by
    rw [IsHermitian,conjTranspose_add,hw.1.eq,conjTranspose_smul,star_trivial,conjTranspose_one]
  refine ⟨hh,fun v => Complex.nonneg_iff.mpr ⟨?_,?_⟩⟩
  · rw [add_mulVec,Matrix.smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,
      Complex.real_smul,Complex.add_re,Complex.re_ofReal_mul]
    exact negative_bound hw hd a b hb ha p h1 h2 o v
  · let A := W + (a*b) • (1 : State n m)
    have h : star (star v ⬝ᵥ A.mulVec v) = star v ⬝ᵥ A.mulVec v := by
      simp only [dotProduct,mulVec,Pi.star_apply,Finset.mul_sum,star_sum,star_mul,star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have he : star (A j i) = A i j := hh.apply i j
      rw [he]
      ring
    have hi := congrArg Complex.im h
    rw [Complex.star_def,Complex.conj_im] at hi
    change 0 = (star v ⬝ᵥ A.mulVec v).im
    linarith

end Phase
end OpenQuantumProblem15
end
