module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Mass
public import OQP15V3.AxisBound

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Budget
open Blocks GurvitsBarnum
variable {n m : ℕ}

theorem diagonalize {W : Mat n m} (hw : IsProductPositive W) :
    ∃ (B : Sq n), B ∈ unitaryGroup _ ℂ ∧
      let U := B ⊗ₖ (1 : Sq m)
      ∀ i j, i ≠ j → (piece (Uᴴ*W*U) i j).trace = 0 := by
  let A := partialTraceSnd W
  have hp := choiMap_posSemidef hw.1 hw.2 PosSemidef.one
  rw [choiMap_one] at hp
  have hA : A.IsHermitian := hp.transpose.isHermitian
  obtain ⟨B,d,hB,he⟩ := Contr.exists_cdiag_of_isHermitian hA
  have hd : Bᴴ*A*B = diagonal (fun i => (d i:ℂ)) := by
    change A = B * diagonal (fun i => (d i:ℂ)) * Bᴴ at he
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hB,Matrix.one_mul,
      Matrix.mul_assoc,hB,Matrix.mul_one]
  refine ⟨B,mem_unitaryGroup_iff'.mpr hB,?_⟩
  let U := B ⊗ₖ (1 : Sq m)
  intro U' i j hij
  have h : (piece (Uᴴ*W*U) i j).trace = (Bᴴ*A*B) i j := by
    simp [piece,Matrix.trace,U,conjTranspose_kronecker,Matrix.mul_apply,
      Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_mul,A,partialTraceSnd,
      Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
  rw [h,hd,diagonal_apply_ne _ hij]

theorem diagonal_pair (h : ¬ Three n m) :
    ∃ (W P : Mat n m) (q : ℝ), IsProductPositive W ∧ W.trace.re = 1 ∧
      (∀ i j, i ≠ j → (piece W i j).trace = 0) ∧
      P ∈ Effects n m ∧ P*P=P ∧ W*P=P*W ∧ 1 < q ∧ (W*P).trace.re = -q ∧
      ∀ V : Mat n m, IsProductPositive V → 0 ≤ q * V.trace.re + (V*P).trace.re := by
  obtain ⟨R,S,q,hr,ht,hs,hi,hc,_,hq,he,hf,_⟩ := reduction h
  obtain ⟨B,hB,hd⟩ := diagonalize hr
  let U := B ⊗ₖ (1 : Sq m)
  have hu : Uᴴ*U = 1 := by
    unfold U
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
      show Bᴴ*B=1 from mem_unitaryGroup_iff'.mp hB,one_mul,one_kronecker_one]
  have uu : U*Uᴴ = 1 := mem_unitaryGroup_iff.mp (mem_unitaryGroup_iff'.mpr hu)
  let rot := fun X : Mat n m => Uᴴ*X*U
  have tr (X) : (rot X).trace = X.trace := by
    unfold rot
    rw [trace_mul_cycle,uu,Matrix.one_mul]
  have mul (X Y) : rot X * rot Y = rot (X*Y) := by
    unfold rot
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,uu,Matrix.one_mul]
  have hp : rot S ∈ Effects n m := by
    refine ⟨hs.1.conjTranspose_mul_mul_same U,?_,by rw [tr];exact hs.2.2⟩
    have hh := hs.2.1.conjTranspose_mul_mul_same U
    rwa [mul_sub,mul_one,sub_mul,hu] at hh
  refine ⟨rot R,rot S,q,local_bp hr B,by rw [tr,ht],hd,hp,by rw [mul,hi],
    by rw [mul,mul,hc],hq,by rw [mul,tr,he],?_⟩
  intro V hv
  exact hf V hv _ hp

theorem piece_diag {W : Mat n m} (hw : IsProductPositive W)
    (hd : ∀ i j, i ≠ j → (piece W i j).trace=0) (i j) :
    (piece W i j).trace = if i=j then (blockTr W i:ℂ) else 0 := by
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl]
    have hi := (Complex.nonneg_iff.mp (piece_pos hw i).trace_nonneg).2
    exact Complex.ext rfl hi.symm
  rw [ite_eq_right h,hd i j h]

theorem axes (h : 3 ≤ n) (W : Mat n m) :
    ∃ i j k : Fin n, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (∀ l, blockTr W l ≤ blockTr W i) ∧
      (∀ l, l ≠ i → blockTr W l ≤ blockTr W j) ∧
      (∀ l, l ≠ i → l ≠ j → blockTr W l ≤ blockTr W k) := by
  obtain ⟨v,hv,ho,ha⟩ := sorted (blockTr W) (Fintype.card_fin n) (by omega)
  refine ⟨v 0,v 1,v 2,?_,?_,?_,?_,?_,?_⟩
  · exact fun he => (by decide : (0:ℕ) ≠ 1) (hv (show 0<n by omega) (show 1<n by omega) he)
  · exact fun he => (by decide : (0:ℕ) ≠ 2) (hv (show 0<n by omega) (show 2<n by omega) he)
  · exact fun he => (by decide : (1:ℕ) ≠ 2) (hv (show 1<n by omega) (show 2<n by omega) he)
  · intro l
    obtain ⟨r,hr,rfl⟩ := ha l
    exact ho _ _ (Nat.zero_le _) hr
  · intro l hl
    obtain ⟨r,hr,rfl⟩ := ha l
    have : r ≠ 0 := fun h => hl (congrArg v h)
    exact ho _ _ (by omega) hr
  · intro l hl hl'
    obtain ⟨r,hr,rfl⟩ := ha l
    have : r ≠ 0 := fun h => hl (congrArg v h)
    have : r ≠ 1 := fun h => hl' (congrArg v h)
    exact ho _ _ (by omega) hr

end Budget
end OpenQuantumProblem15
end
