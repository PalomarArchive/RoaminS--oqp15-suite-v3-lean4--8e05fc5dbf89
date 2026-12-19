module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.DiagonalPair

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Budget
open Blocks PurityContact
variable {n m : ℕ}

structure Data (W P : Mat n m) (q : ℝ) (i j k : Fin n) (a c : ℝ) : Prop where
  hw : IsProductPositive W
  hd : ∀ u v, u ≠ v → (piece W u v).trace = 0
  hp : P ∈ Effects n m
  hs : P*P=P
  hc : W*P=P*W
  hq : 1 ≤ q
  he : (W*P).trace.re = -(q*W.trace.re)
  hf : ∀ V : Mat n m, IsProductPositive V → 0 ≤ q * V.trace.re + (V*P).trace.re
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  ha : 1 ≤ a
  hc0 : 0 ≤ c
  hc1 : c ≤ 1
  ti : blockTr W i = a^2
  tj : blockTr W j = 1
  tk : blockTr W k = c^2
  tail : ∀ l, l ≠ i → l ≠ j → blockTr W l ≤ c^2

theorem rescale (hn : 3 ≤ n) (hm : 0 < m) {V P : Mat n m} {q : ℝ}
    (hv : IsProductPositive V) (ht : V.trace.re = 1)
    (hd : ∀ l s, l ≠ s → (piece V l s).trace=0) (hp : P ∈ Effects n m)
    (hs : P*P=P) (hc : V*P=P*V) (hq : 1 ≤ q) (he : (V*P).trace.re = -q)
    (hf : ∀ X : Mat n m, IsProductPositive X → 0 ≤ q * X.trace.re + (X*P).trace.re) :
    ∃ (r : ℝ) (i j k : Fin n) (a c : ℝ), 0 < r ∧ Data (r • V) P q i j k a c := by
  obtain ⟨i,j,k,hij,hik,hjk,h1,h2,h3⟩ := axes hn V
  have ha0 : 0 < blockTr V i := by
    by_contra! hh
    have hz : V.trace.re ≤ 0 := by
      rw [← blockTr_sum]
      exact Finset.sum_nonpos fun l _ => (h1 l).trans hh
    linarith
  have hb : 0 < blockTr V j := by
    by_contra! hh
    let a := Real.sqrt (blockTr V i)
    have ha : 0 < a := Real.sqrt_pos.mpr ha0
    let b := min a (1/(6*a))
    have hb : 0 < b := by unfold b; positivity
    have hl := Phase.shifted_psd hv (piece_diag hv hd) a b hb (min_le_left _ _) i
      (fun l => by rw [show a^2=blockTr V i from Real.sq_sqrt ha0.le]; exact h1 l)
      (fun l hli => (h2 l hli).trans (hh.trans (sq_nonneg _))) ⟨0,hm⟩
    have hg := (third hp hs hc he (mul_nonneg ha.le hb.le) hl).1
    have hr : b * (6*a) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  let r := (blockTr V j)⁻¹
  let W := r • V
  have hr : 0 < r := inv_pos.mpr hb
  have hw : IsProductPositive W := by
    constructor
    · rw [show W=r • V from rfl,IsHermitian,conjTranspose_smul,hv.1.eq,star_trivial]
    intro x y
    rw [show W=r • V from rfl,Matrix.smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul]
    exact mul_nonneg hr.le (hv.2 x y)
  have pieceW (l s) : piece W l s = r • piece V l s := rfl
  have trW (l) : blockTr W l = r * blockTr V l := by
    rw [blockTr,blockTr,pieceW,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  have tj : blockTr W j = 1 := by rw [trW]; exact inv_mul_cancel₀ hb.ne'
  have ha : 1 ≤ blockTr W i := by
    rw [← tj,trW,trW]
    exact mul_le_mul_of_nonneg_left (h1 j) hr.le
  have hk : blockTr W k ≤ 1 := by
    rw [← tj,trW,trW]
    exact mul_le_mul_of_nonneg_left (h2 k hik.symm) hr.le
  let a := Real.sqrt (blockTr W i)
  let c := Real.sqrt (blockTr W k)
  have ti : blockTr W i = a^2 := (Real.sq_sqrt (blockTr_pos hw i)).symm
  have tk : blockTr W k = c^2 := (Real.sq_sqrt (blockTr_pos hw k)).symm
  have ha' : 0 ≤ a := Real.sqrt_nonneg _
  have hc' : 0 ≤ c := Real.sqrt_nonneg _
  refine ⟨r,i,j,k,a,c,hr,hw,?_,hp,hs,?_,hq,?_,hf,hij,hik,hjk,
    by nlinarith, hc',by nlinarith,ti,tj,tk,?_⟩
  · intro l s hls
    rw [pieceW,trace_smul,hd l s hls,smul_zero]
  · rw [Matrix.smul_mul,Matrix.mul_smul,hc]
  · rw [Matrix.smul_mul,trace_smul,trace_smul,Complex.real_smul,Complex.real_smul,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul,he,ht]
    ring
  · intro l hli hlj
    rw [← tk,trW,trW]
    exact mul_le_mul_of_nonneg_left (h3 l hli hlj) hr.le

theorem setup (hn : 3 ≤ n) (hm : 0 < m) (h : ¬ Three n m) :
    ∃ (W P : Mat n m) (q : ℝ) (i j k : Fin n) (a c : ℝ), 1 < q ∧ Data W P q i j k a c := by
  obtain ⟨V,P,q,hv,ht,hd,hp,hs,hc,hq,he,hf⟩ := diagonal_pair h
  obtain ⟨r,i,j,k,a,c,_,d⟩ := rescale hn hm hv ht hd hp hs hc hq.le he hf
  exact ⟨_,P,q,i,j,k,a,c,hq,d⟩

end Budget
end OpenQuantumProblem15
end
