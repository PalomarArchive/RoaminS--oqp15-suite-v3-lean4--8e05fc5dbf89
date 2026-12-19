module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.SpillBound
public import OQP15V3.ClassBase
public import OQP15V3.Blocks

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Spill
open Blocks (Sq)
open PurityContact Blocks MinorCost Finset
variable {n m : ℕ}

variable {W : State n m} {o : Fin n} {b : Fin m}

noncomputable def tailSum (o : Fin n) (b : Fin m) (f : Fin n × Fin m → ℝ) :=
  ∑ i ∈ univ.erase o, ∑ j ∈ univ.erase b, f (i,j)

theorem grid (o : Fin n) (b : Fin m) (f : Fin n × Fin m → ℝ) :
    (∑ p, f p) + f (o,b) =
      (∑ i, f (i,b)) + (∑ j, f (o,j)) + tailSum o b f := by
  rw [Fintype.sum_prod_type,← add_sum_erase _ (fun i => ∑ j, f (i,j)) (mem_univ o)]
  have he (i) := add_sum_erase univ (fun j => f (i,j)) (mem_univ b)
  simp_rw [← he]
  rw [sum_add_distrib,← add_sum_erase _ (fun i => f (i,b)) (mem_univ o)]
  unfold tailSum
  ring

noncomputable def veil (o : Fin n) (i : Fin n) : ℂ := if i=o then 0 else 1

noncomputable def core (W : State n m) (o : Fin n) (b : Fin m) :=
  masked W (veil o) (veil b)

theorem tail_restrict (o : Fin n) (b : Fin m) (f : Fin n × Fin m → ℝ) :
    (∑ p : Fin n × Fin m, if p.1=o then 0 else if p.2=b then 0 else f p) = tailSum o b f := by
  rw [Fintype.sum_prod_type,← add_sum_erase _ _ (mem_univ o)]
  simp only [ite_true,sum_const_zero,zero_add]
  refine sum_congr rfl fun i hi => ?_
  rw [← add_sum_erase _ _ (mem_univ b)]
  simp only [ite_eq_right (mem_erase.mp hi).1,ite_true,zero_add]
  exact sum_congr rfl fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1]

theorem core_trace (W : State n m) (o : Fin n) (b : Fin m) :
    (core W o b).trace.re = W.trace.re-(W (o,b) (o,b)).re - flank W o b - flank (rev W) b o := by
  have he : (core W o b).trace.re = tailSum o b (fun p => (W p p).re) := by
    rw [Matrix.trace,Complex.re_sum,← tail_restrict]
    refine sum_congr rfl fun ⟨i,j⟩ _ => ?_
    by_cases h : i=o <;> by_cases k : j=b <;>
      simp [core,masked,GurvitsBarnum.kroneckerVec,veil,h,k]
  have h := grid o b (fun p => (W p p).re)
  rw [he]
  simp only [flank,blockTr,Matrix.trace,Matrix.diag_apply,piece,rev,Prod.swap,Complex.re_sum]
  linarith only [h]

end OpenQuantumProblem15.Spill
