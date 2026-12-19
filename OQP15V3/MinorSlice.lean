module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.MinorGram

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.MinorCost
open PurityContact Blocks GurvitsBarnum.Contr
variable {m : ℕ} {u v w : Fin m → ℂ}

variable {n : ℕ} {W : State n m}

theorem piece_change (W : State n m) (U : Sq n) (i j : Fin n) :
    let V := U ⊗ₖ (1 : Sq m)
    piece (Vᴴ*W*V) i j =
      ∑ a, ∑ b, (star (U a i)*U b j) • piece W a b := by
  intro V
  ext x y : 2
  change (Vᴴ*W*V) (i,x) (j,y) = _
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  have e (b : Fin n) (l : Fin m) : (Vᴴ*W) (i,x) (b,l) =
      ∑ a, star (U a i)*W (a,x) (b,l) := by
    simp [V,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,mul_ite,ite_mul,
      apply_ite (star : ℂ → ℂ)]
  simp only [e]
  simp [V,Matrix.one_apply,mul_ite,piece,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

noncomputable def tails (W : State n m) (o i : Fin n) : Sq m :=
  if i=o then 0 else piece W o i

noncomputable def side (W : State n m) (o : Fin n) : Sq n :=
  fun i j => if i=o then 0 else if j=o then 0 else (piece W i j).trace

theorem joint (hm : 0 < m) (hW : IsProductPositive W) {o p : Fin n} (hop : o ≠ p)
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (ho : star u ⬝ᵥ v = 0)
    (hz : ∀ i, i ≠ o → star u ⬝ᵥ piece W o i *ᵥ u = 0) (z : Fin n → ℂ) :
    let X := mix (tails W o) z
    F2 X + 2*vn (X *ᵥ u)*vn (Xᴴ *ᵥ u) ≤ blockTr W o * (star z ⬝ᵥ side W o *ᵥ z).re := by
  let U : Sq n := fun i j => if j=o then if i=o then 1 else 0 else if i=o then 0 else z i
  let V := U ⊗ₖ (1 : Sq m)
  let Y := Vᴴ*W*V
  have hY : IsProductPositive Y := Compress.local_bp hW U
  have hX : piece Y o p = mix (tails W o) z := by
    unfold Y V
    rw [piece_change]
    rw [Finset.sum_eq_single o]
    · simp [mix,tails,U,hop.symm,ite_smul,smul_ite]
    · intro a _ ha; simp [U,ha]
    simp
  have ht : blockTr Y o = blockTr W o := by
    unfold blockTr Y V
    rw [piece_change]
    simp [U,apply_ite (star : ℂ → ℂ),ite_smul]
  have hs : blockTr Y p = (star z ⬝ᵥ side W o *ᵥ z).re := by
    unfold blockTr Y V
    rw [piece_change]
    congr 1
    simp only [trace_sum,dotProduct,mulVec,Pi.star_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i=o
    · simp [h,U,hop.symm,side]
    by_cases g : j=o
    · simp [g,U,hop.symm,side]
    simp [U,hop.symm,side,h,g,trace_smul]
    ring
  have h0 : star u ⬝ᵥ piece Y o p *ᵥ u=0 := by
    rw [hX,mix,Matrix.sum_mulVec,dotProduct_sum]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : i=o
    · simp [tails,h]
    simp [tails,h,smul_mulVec,dotProduct_smul,hz i h]
  have H := sharp hm hY hop hu hv ho h0
  rw [hX,ht,hs] at H
  exact H

end OpenQuantumProblem15.MinorCost
