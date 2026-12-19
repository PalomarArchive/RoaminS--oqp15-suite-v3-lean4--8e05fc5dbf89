module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.MinorSlice
public import OQP15V3.Pool
public import OQP15V3.MinorDebt

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.MinorCost
open PurityContact Blocks GurvitsBarnum.Contr
variable {m : ℕ} {u v w : Fin m → ℂ}

variable {n : ℕ} {W : State n m}

open Finset

theorem pooled (hm : 0 < m) (hW : IsProductPositive W) {o p : Fin n} (hop : o ≠ p)
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (ho : star u ⬝ᵥ v = 0)
    (hz : ∀ i, i ≠ o → star u ⬝ᵥ piece W o i *ᵥ u = 0) :
    2*Real.sqrt (∑ i ∈ univ.erase o, vn (piece W o i *ᵥ u)^2) *
      Real.sqrt (∑ i ∈ univ.erase o, vn ((piece W o i)ᴴ *ᵥ u)^2) ≤
      ∑ i ∈ univ.erase o, debt W o i := by
  let X := tails W o
  let Z := legs X u
  let Y := arms X u
  let H := blockTr W o • side W o - price X
  have ht : H.trace.re = ∑ i ∈ univ.erase o, debt W o i := by
    rw [Matrix.trace,Complex.re_sum,← add_sum_erase _ _ (mem_univ o)]
    have h : (H o o).re=0 := by simp [H,side,price,X,tails]
    rw [diag_apply,h,zero_add]
    refine sum_congr rfl fun i hi => ?_
    have he := (mem_erase.mp hi).1
    simp [H,side,price,X,tails,he,Complex.real_smul,F2_trace,debt,blockTr]
  rw [← ht]
  refine pool H (Zᴴ*Z) (Yᴴ*Y) (posSemidef_conjTranspose_mul_self Z).isHermitian
    (posSemidef_conjTranspose_mul_self Y).isHermitian
    (fun z => vn (mix X z *ᵥ u)) (fun z => vn ((mix X z)ᴴ *ᵥ u))
    (fun z => by rw [gram_eval,show Z=legs X u from rfl,legs_eval])
    (fun z => by rw [gram_eval,show Y=arms X u from rfl,arms_eval,star_vn])
    (fun _ => vn_nonneg _) (fun _ => vn_nonneg _) ?_ _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_ ?_
  rotate_left
  · rw [gram_sum,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),← add_sum_erase _ _ (mem_univ o)]
    change vn (X o *ᵥ u)^2 + (∑ i ∈ univ.erase o, vn (X i *ᵥ u)^2) = _
    simp only [X,tails,ite_true,Matrix.zero_mulVec,show vn (0 : Fin m → ℂ)=0 by simp [vn],
      zero_pow (by decide : (2:ℕ)≠0),zero_add]
    exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1]
  · rw [gram_sum,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),← add_sum_erase _ _ (mem_univ o)]
    change vn (star ((X o)ᴴ *ᵥ u))^2 + (∑ i ∈ univ.erase o, vn (star ((X i)ᴴ *ᵥ u))^2) = _
    simp only [star_vn,X,tails,ite_true,conjTranspose_zero,Matrix.zero_mulVec,
      show vn (0 : Fin m → ℂ)=0 by simp [vn],zero_pow (by decide : (2:ℕ)≠0),zero_add]
    exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1]
  intro z
  unfold H
  rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,Complex.sub_re,
    Complex.real_smul,Complex.re_ofReal_mul,mix_cost]
  exact le_sub_iff_add_le'.mpr (joint hm hW hop hu hv ho hz z)

end OpenQuantumProblem15.MinorCost
