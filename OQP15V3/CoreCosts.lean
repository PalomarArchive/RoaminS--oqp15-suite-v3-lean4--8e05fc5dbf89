module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.SpillGrid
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


noncomputable def cost (W : State n m) (p : Fin n × Fin m) :=
  ∑ q, ‖W p q‖^2

noncomputable def tailCost (W : State n m) (o : Fin n) (b : Fin m) (p : Fin n × Fin m) :=
  tailSum o b (fun q => ‖W p q‖^2)

theorem tail_total (hw : W.IsHermitian) (o : Fin n) (b : Fin m) :
    (∑ p, tailCost W o b p) = tailSum o b (cost W) := by
  unfold tailCost tailSum cost
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun q _ => ?_
  rw [← hw.apply,norm_star]

theorem tail_core (W : State n m) (o : Fin n) (b : Fin m) :
    tailSum o b (tailCost W o b) = F2 (core W o b) := by
  rw [← tail_restrict,F2]
  refine sum_congr rfl fun p _ => ?_
  by_cases h0 : p.1=o
  · simp [core,masked,GurvitsBarnum.kroneckerVec,veil,h0]
  by_cases k0 : p.2=b
  · simp [core,masked,GurvitsBarnum.kroneckerVec,veil,k0]
  rw [ite_eq_right h0,ite_eq_right k0,tailCost,← tail_restrict]
  refine sum_congr rfl fun q _ => ?_
  by_cases s : q.1=o <;> by_cases t : q.2=b <;>
    simp [core,masked,GurvitsBarnum.kroneckerVec,veil,h0,k0,s,t]

theorem cut_sq (X : Sq m) (b : Fin m) :
    F2 (cut X b) = ∑ i ∈ univ.erase b, ∑ j ∈ univ.erase b, ‖X i j‖^2 := by
  change _ = tailSum b b (fun p => ‖X p.1 p.2‖^2)
  rw [← tail_restrict,
    Fintype.sum_prod_type,F2]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i=b <;> by_cases k : j=b <;> simp [cut,h,k]

theorem tail_spill (W : State n m) (o : Fin n) (b : Fin m) :
    (∑ j ∈ univ.erase b, tailCost W o b (o,j)) = spill W o b := by
  simp only [tailCost,tailSum,spill,cut_sq,Compress.piece]
  rw [sum_comm]

theorem tail_rev (W : State n m) (o : Fin n) (b : Fin m) (i : Fin n) :
    tailCost W o b (i,b) = tailCost (rev W) b o (b,i) := by
  unfold tailCost tailSum
  rw [sum_comm]
  rfl

end OpenQuantumProblem15.Spill
