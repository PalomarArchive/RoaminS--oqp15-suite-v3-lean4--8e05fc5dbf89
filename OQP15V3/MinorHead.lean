module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.MinorDebt

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.MinorCost
open PurityContact Blocks GurvitsBarnum.Contr
variable {m : ℕ} {u v w : Fin m → ℂ}

variable {n : ℕ} {W : State n m}
open Finset

theorem diagonal_cost {X : Sq m} (h : X.PosSemidef) (b : Fin m)
    (hz : ∀ i, i ≠ b → X b i = 0) :
    2*(X b b).re*(X.trace.re-(X b b).re) ≤ X.trace.re*X.trace.re-F2 X := by
  let D : Sq m := diagonal (fun i => if i=b then 0 else 1)
  let Y := Dᴴ*X*D
  have he (i j) : Y i j = if i=b then 0 else if j=b then 0 else X i j := by
    by_cases h1 : i=b <;> by_cases h2 : j=b <;>
      simp [Y,D,diagonal_mul,mul_diagonal,h1,h2]
  have ht : Y.trace.re = X.trace.re-(X b b).re := by
    rw [Matrix.trace,Matrix.trace,Complex.re_sum,Complex.re_sum]
    rw [← add_sum_erase _ _ (mem_univ b),← add_sum_erase _ (fun i => (X.diag i).re) (mem_univ b)]
    simp only [diag_apply,he,ite_true,Complex.zero_re,zero_add,add_sub_cancel_left]
    exact sum_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]
  have hh : Y.PosSemidef := h.conjTranspose_mul_mul_same D
  have hY := pos_defect hh
  rw [defect,Complex.sub_re,Complex.mul_re,(Complex.nonneg_iff.mp hh.trace_nonneg).2.symm,
    zero_mul,sub_zero,ht,show (Y*Y).trace.re=F2 Y by rw [← F2_trace,hh.isHermitian.eq]] at hY
  have hb : ‖X b b‖^2 = (X b b).re^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
      (Complex.nonneg_iff.mp (h.diag_nonneg (i:=b))).2.symm]
    ring
  have hf : F2 X = (X b b).re^2+F2 Y := by
    rw [← hb,F2,F2,← add_sum_erase _ (fun i => ∑ j, ‖X i j‖^2) (mem_univ b),
      ← add_sum_erase _ (fun i => ∑ j, ‖Y i j‖^2) (mem_univ b)]
    have hb' : (∑ j, ‖X b j‖^2) = ‖X b b‖^2 := by
      exact sum_eq_single_of_mem b (mem_univ _) fun i _ hi => by simp [hz i hi]
    rw [hb',show (∑ j, ‖Y b j‖^2)=0 by simp [he],zero_add]
    refine congrArg (‖X b b‖^2+·) (sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_)
    by_cases e : j=b
    · subst j
      rw [← h.isHermitian.apply]
      simp [he,hz i (mem_erase.mp hi).1]
    simp [he,e,(mem_erase.mp hi).1]
  linarith only [hf,hY]

end OpenQuantumProblem15.MinorCost
