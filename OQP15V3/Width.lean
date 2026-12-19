module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.CoreCosts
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


theorem row_upper (hm : 0 < m) (hw : IsProductPositive W) (ht : W.trace=1)
    (hy : ∀ j, j ≠ b → W (o,b) (o,j)=0) :
    (∑ j, cost W (o,j)) ≤ blockTr W o - 2*(W (o,b) (o,b)).re*flank W o b := by
  have he : (∑ j, cost W (o,j)) = ∑ i, F2 (piece W o i) := by
    simp only [F2,piece,cost,Fintype.sum_prod_type]
    rw [sum_comm]
  have h : 2*(W (o,b) (o,b)).re*flank W o b ≤ debt W o o :=
    diagonal_cost (piece_pos hw o) b hy
  have H := h.trans (single_le_sum (f:=debt W o) (s:=univ) (fun j _ => debt_nn hm hw o j)
    (mem_univ o))
  simp only [debt,sum_sub_distrib,← Finset.mul_sum,blockTr_sum,ht,Complex.one_re,mul_one] at H
  rw [he]
  linarith

theorem cost_head (hw : W.IsHermitian) (hz : ∀ i, i ≠ o → W (o,b) (i,b)=0)
    (hy : ∀ j, j ≠ b → W (o,b) (o,j)=0) :
    cost W (o,b) = (W (o,b) (o,b)).re^2 + tailCost W o b (o,b) := by
  have h := grid o b (fun p => ‖W (o,b) p‖^2)
  have he : ‖W (o,b) (o,b)‖^2 = (W (o,b) (o,b)).re^2 := by
    have e := congrArg Complex.im (hw.apply (o,b) (o,b))
    simp only [Complex.star_def,Complex.conj_im] at e
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    have hi : (W (o,b) (o,b)).im=0 := by linarith
    rw [hi]
    ring
  have h1 : (∑ i, ‖W (o,b) (i,b)‖^2) = ‖W (o,b) (o,b)‖^2 :=
    sum_eq_single_of_mem o (mem_univ _) fun i _ hi => by simp [hz i hi]
  have h2 : (∑ j, ‖W (o,b) (o,j)‖^2) = ‖W (o,b) (o,b)‖^2 :=
    sum_eq_single_of_mem b (mem_univ _) fun j _ hj => by simp [hy j hj]
  unfold cost tailCost
  linarith

theorem width (hn : 0 < n) (hm : 0 < m) (hw : IsProductPositive W) (ht : W.trace=1)
    (hz : ∀ i, i ≠ o → W (o,b) (i,b)=0) (hy : ∀ j, j ≠ b → W (o,b) (o,j)=0) :
    let s := flank W o b+flank (rev W) b o
    s-s^2 ≤ 1-(W*W).trace.re+G2 W o b := by
  have g := grid o b (cost W)
  have h := grid o b (tailCost W o b)
  rw [tail_total hw.1,tail_core,← add_sum_erase _ (fun i => tailCost W o b (i,b)) (mem_univ o),
    ← add_sum_erase _ (fun j => tailCost W o b (o,j)) (mem_univ b),tail_spill] at h
  have hr : ∑ i ∈ univ.erase o, tailCost W o b (i,b) = spill (rev W) b o := by
    rw [← tail_spill]
    exact sum_congr rfl fun i _ => tail_rev _ _ _ _
  rw [hr] at h
  have h0 := row_upper hm hw ht hy
  have ht' : (rev W).trace = 1 := ((Equiv.prodComm _ _).sum_comp (fun i => W i i)).trans ht
  have h1 := row_upper (o:=b) (b:=o) hn (rev_bp hw) ht' hz
  have he (i) : cost (rev W) (b,i) = cost W (i,b) :=
    (Equiv.prodComm _ _).sum_comp (fun j => ‖W (i,b) j‖^2)
  simp only [he,show rev W (b,o) (b,o)=W (o,b) (o,b) from rfl] at h1
  have H : IsProductPositive (core W o b) := masked_bp hw _ _
  have hh := bp_frobenius_sq_le_trace_sq _ H
  rw [core_trace,ht,Complex.one_re] at hh
  have eq : F2 (core W o b) = (core W o b * core W o b).trace.re := by rw [← F2_trace,H.1.eq]
  have hx := eq.le.trans hh
  have e : (∑ p, cost W p) = (W*W).trace.re := by
    change F2 W = _
    rw [← F2_trace,hw.1.eq]
  have hc := cost_head hw.1 hz hy
  rw [e] at g
  dsimp only
  unfold G2
  rw [show Compress.rev W=rev W from rfl]
  unfold flank at h0 h1 hx ⊢
  simp only [show rev W (b,o) (b,o)=W (o,b) (o,b) from rfl] at h1 hx ⊢
  linarith only [g,h,h0,h1,hx,hc]

end OpenQuantumProblem15.Spill
