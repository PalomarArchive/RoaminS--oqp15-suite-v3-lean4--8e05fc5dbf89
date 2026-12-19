module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Extremal

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Budget
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}

omit [DecidableEq ι] in
theorem sorted (d : ι → ℝ) (hc : Fintype.card ι = D) (hD : 0 < D) :
    ∃ (v : ℕ → ι), Set.InjOn v (Set.Iio D) ∧
      (∀ i j, i ≤ j → j < D → d (v j) ≤ d (v i)) ∧ (∀ a, ∃ i < D, v i = a) := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  let u := fun i => -d (e i)
  let f := (Tuple.sort u).trans e
  let v (i : ℕ) := f (if hi : i < D then ⟨i,hi⟩ else ⟨0,hD⟩)
  have he (i : ℕ) (hi : i < D) : v i = f ⟨i,hi⟩ := by simp [v,hi]
  refine ⟨v,?_,?_,?_⟩
  · intro i hi j hj hh
    rw [he i hi,he j hj] at hh
    exact congrArg Fin.val (f.injective hh)
  · intro i j hij hj
    rw [he _ (hij.trans_lt hj),he _ hj]
    exact neg_le_neg_iff.mp (Tuple.monotone_sort u (show
      (⟨i,hij.trans_lt hj⟩ : Fin D) ≤ ⟨j,hj⟩ from hij))
  · intro a
    exact ⟨(f.symm a).val,(f.symm a).isLt,(he _ (f.symm a).isLt).trans (f.apply_symm_apply a)⟩


theorem select (e w : ι → ℝ) (hd : 3 ≤ Fintype.card ι)
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∀ i, w i ≤ 1) (ht : ∑ i, w i ≤ 3) :
    ∃ S : Finset ι, S.card ≤ 3 ∧ (∀ i ∈ S, e i < 0) ∧
      ∑ i ∈ S, e i ≤ ∑ i, e i * w i := by
  obtain ⟨v,hv,ho,ha⟩ := sorted (fun i => -e i) rfl (by omega)
  let H := (range 3).image v
  let S := H.filter (fun i => e i < 0)
  have hc : H.card = 3 := by
    have hh : Set.InjOn v ↑(range 3) :=
      fun _ hi _ hj => hv ((mem_range.mp hi).trans_le hd) ((mem_range.mp hj).trans_le hd)
    unfold H
    rw [card_image_of_injOn hh,card_range]
  have hS : S ⊆ H := filter_subset _ _
  refine ⟨S, (card_le_card hS).trans hc.le,fun i hi => (mem_filter.mp hi).2,?_⟩
  let t := min 0 (e (v 2))
  have ht0 : t ≤ 0 := min_le_left _ _
  have hout (i : ι) (hi : i ∉ S) : t ≤ e i := by
    by_cases h : e i < 0
    · obtain ⟨j,hj,rfl⟩ := ha i
      have hh : 2 ≤ j := by
        by_contra! hlt
        exact hi (mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩,h⟩)
      exact (min_le_right _ _).trans (neg_le_neg_iff.mp (ho 2 j hh hj))
    exact ht0.trans (le_of_not_gt h)
  have hin (i : ι) (hi : i ∈ H) : e i ≤ e (v 2) := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact neg_le_neg_iff.mp (ho j 2 (by have := mem_range.mp hj; omega) (by omega))
  let p := fun i => if i ∈ S then (1:ℝ) else 0
  have he (i : ι) : (e i - t)*p i ≤ (e i-t)*w i := by
    by_cases hi : i ∈ S
    · have h := mem_filter.mp hi
      have hh : e i ≤ t := le_min (le_of_lt h.2) (hin i h.1)
      rw [show p i = 1 from ite_eq_left hi]
      exact mul_le_mul_of_nonpos_left (h1 i) (sub_nonpos.mpr hh)
    rw [show p i = 0 from ite_eq_right hi,mul_zero]
    exact mul_nonneg (sub_nonneg.mpr (hout i hi)) (h0 i)
  have hmass : t * ∑ i, p i ≤ t * ∑ i, w i := by
    rcases ht0.eq_or_lt with hz|hz
    · rw [hz,zero_mul,zero_mul]
    have hn : e (v 2) < 0 := (min_lt_iff.mp hz).resolve_left (lt_irrefl _)
    have hSH : S = H := filter_true_of_mem fun i hi => lt_of_le_of_lt (hin i hi) hn
    apply mul_le_mul_of_nonpos_left _ ht0
    simpa [p,hSH,hc] using ht
  have hh := sum_le_sum (s:=univ) (fun i _ => he i)
  simp only [sub_mul,sum_sub_distrib,← mul_sum] at hh
  have hp : ∑ i, e i*p i = ∑ i ∈ S, e i := by simp [p]
  linarith only [hh,hp,hmass]

variable {n m : ℕ}

theorem spectral {W P : Mat n m} (hw : W.IsHermitian) (hp : P ∈ Effects n m)
    (hd : 3 ≤ n*m) :
    ∃ Q ∈ Effects n m, Q * Q = Q ∧ W * Q = Q * W ∧
      (-(W*Q)).PosSemidef ∧ (W*Q).trace.re ≤ (W*P).trace.re := by
  obtain ⟨U,e,hU,he⟩ := GurvitsBarnum.Contr.exists_cdiag_of_isHermitian hw
  let E := diagonal (fun i => (e i : ℂ))
  change W = U * E * star U at he
  have hu : star U * U = 1 := hU
  let T := star U * P * U
  have hT : T.PosSemidef := hp.1.conjTranspose_mul_mul_same U
  have hc : (1-T).PosSemidef := by
    have h : (star U * (1-P) * U).PosSemidef := hp.2.1.conjTranspose_mul_mul_same U
    rwa [mul_sub,mul_one,sub_mul,hu] at h
  let w := fun i => (T i i).re
  have h0 (i) : 0 ≤ w i := (Complex.nonneg_iff.mp (hT.diag_nonneg (i:=i))).1
  have h1 (i) : w i ≤ 1 := by
    have h := (Complex.nonneg_iff.mp (hc.diag_nonneg (i:=i))).1
    simpa [w] using h
  have ht : ∑ i, w i ≤ 3 := by
    have h : T.trace = P.trace := by
      have uu : U*star U=1 := mem_unitaryGroup_iff.mp (mem_unitaryGroup_iff'.mpr hu)
      rw [show T=star U*P*U from rfl,trace_mul_cycle,uu,Matrix.one_mul]
    have hh : T.trace.re ≤ 3 := by rw [h]; exact hp.2.2
    simpa [w,Matrix.trace,Complex.re_sum] using hh
  obtain ⟨S,hS,hneg,hcost⟩ := select e w (by simpa using hd) h0 h1 ht
  let p := fun i => if i ∈ S then (1:ℂ) else 0
  let R := diagonal p
  let Q := U * R * star U
  have hq : Q.IsHermitian := by
    have h : R.IsHermitian := by
      apply IsHermitian.ext
      intro i j
      by_cases hij : i = j
      · subst j; simp [R,p]
      simp [R,hij,Ne.symm hij]
    unfold Q
    rw [IsHermitian,star_eq_conjTranspose,conjTranspose_mul,conjTranspose_mul,
      h.eq,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hmul (X Y : Mat n m) :
      U*X*star U*(U*Y*star U) = U*(X*Y)*star U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U,hu,Matrix.one_mul]
  have hs : Q*Q=Q := by
    have hr : R*R=R := by
      unfold R
      rw [diagonal_mul_diagonal]
      congr 1
      funext i
      simp [p]
    unfold Q
    rw [hmul,hr]
  have hwq : W * Q = U*(E*R)*star U := by rw [he]; exact hmul _ _
  refine ⟨Q,⟨projection_pos hq hs,?_,?_⟩,hs,?_,?_,?_⟩
  · apply projection_pos (isHermitian_one.sub hq)
    rw [sub_mul,one_mul,mul_sub,mul_one,hs,sub_self,sub_zero]
  · unfold Q
    rw [trace_mul_cycle,hu,Matrix.one_mul]
    simp [R,p,trace_diagonal,hS]
  · rw [hwq]
    have h : E*R=R*E := by simp [E,R,diagonal_mul_diagonal,mul_comm]
    rw [h,he]
    exact (hmul _ _).symm
  · rw [hwq,← Matrix.neg_mul,← Matrix.mul_neg]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    unfold E R
    rw [diagonal_mul_diagonal,diagonal_neg]
    apply posSemidef_diagonal_iff.mpr
    intro i
    by_cases hi : i ∈ S
    · simp [p,hi]
      exact_mod_cast (hneg i hi).le
    simp [p,hi]
  · have ee : (W*P).trace = (E*T).trace := by
      rw [he,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm]
      simp only [T,Matrix.mul_assoc]
    rw [hwq,trace_mul_cycle,hu,Matrix.one_mul,ee]
    simpa [E,R,p,diagonal_mul_diagonal,trace_diagonal,Complex.re_sum,← sum_filter,
      Matrix.trace,diagonal_mul,w] using hcost

theorem reduction (h : ¬ Three n m) :
    ∃ (W P : Mat n m) (q : ℝ), IsProductPositive W ∧ W.trace.re = 1 ∧
      P ∈ Effects n m ∧ P*P=P ∧ W*P=P*W ∧ (-(W*P)).PosSemidef ∧
      1 < q ∧ (W*P).trace.re = -q ∧
      (∀ V : Mat n m, IsProductPositive V → ∀ Q ∈ Effects n m,
        0 ≤ q * V.trace.re + (V*Q).trace.re) ∧
      ∀ B : Matrix (Fin n) (Fin n) ℂ,
        let D := B ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
        q * (Dᴴ*W + W*D).trace.re + ((Dᴴ*W + W*D)*P).trace.re = 0 := by
  obtain ⟨W,R,q,hw,ht,hr,hq,he,hf⟩ := extremal h
  have hd : 9 < n*m := lt_of_not_ge fun hd => h (low_dim hd)
  obtain ⟨P,hp,hs,hc,hn,hle⟩ := spectral hw.1 hr (by omega)
  have heq : (W*P).trace.re = -q := by
    have hh := hf W hw P hp
    rw [ht] at hh
    linarith
  exact ⟨W,P,q,hw,ht,hp,hs,hc,hn,hq,heq,hf,
    stationary hw ht heq (fun V hv => hf V hv P hp)⟩

end Budget
end OpenQuantumProblem15
end
