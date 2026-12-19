module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.MinorPool
public import OQP15V3.MinorHead

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.MinorCost
open PurityContact Blocks GurvitsBarnum.Contr
variable {m : ℕ} {u v w : Fin m → ℂ}

open Finset
variable {n : ℕ} {W : State n m}

noncomputable def direct (W : State n m) (o : Fin n) (b : Fin m) :=
  Real.sqrt (∑ i ∈ univ.erase o, ∑ j ∈ univ.erase b, ‖W (o,b) (i,j)‖^2)
noncomputable def crossed (W : State n m) (o : Fin n) (b : Fin m) :=
  Real.sqrt (∑ i ∈ univ.erase o, ∑ j ∈ univ.erase b, ‖W (o,j) (i,b)‖^2)
noncomputable def flank (W : State n m) (o : Fin n) (b : Fin m) :=
  blockTr W o - (W (o,b) (o,b)).re

theorem col_vn (X : Sq m) (b : Fin m) (hz : X b b = 0) :
    vn (X *ᵥ Pi.single b 1)^2 = ∑ j ∈ univ.erase b, ‖X j b‖^2 := by
  have he (z : Fin m → ℂ) : vn z^2 = ∑ i, ‖z i‖^2 := by
    simp only [vn_sq,dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_mul',
      ← Complex.ofReal_pow,Complex.re_sum,Complex.ofReal_re]
  rw [he,← add_sum_erase _ _ (mem_univ b)]
  simp [mulVec,Pi.single_apply,dotProduct,mul_ite,hz]

theorem half (hm : 0 < m) (hW : IsProductPositive W) (ht : W.trace=1)
    {o p : Fin n} {b q : Fin m} (hop : o ≠ p) (hbq : b ≠ q)
    (hz : ∀ i, i ≠ o → W (o,b) (i,b) = 0) (hy : ∀ j, j ≠ b → W (o,b) (o,j) = 0) :
    4*direct W o b*crossed W o b + 2*(W (o,b) (o,b)).re*flank W o b ≤
      1-(W*W).trace.re := by
  have hd : 2*(W (o,b) (o,b)).re*flank W o b ≤ debt W o o :=
    diagonal_cost (piece_pos hW o) b hy
  let e (i : Fin m) : Fin m → ℂ := Pi.single i 1
  have unit (i : Fin m) : star (e i) ⬝ᵥ e i = 1 := by
    simp [e,Pi.single_apply,dotProduct,apply_ite (star : ℂ → ℂ)]
  have he : star (e b) ⬝ᵥ e q = 0 := by
    simp [e,Pi.single_apply,dotProduct,apply_ite (star : ℂ → ℂ),hbq.symm]
  have h0 (i) (hi : i ≠ o) : star (e b) ⬝ᵥ piece W o i *ᵥ e b = 0 := by
    simp [e,Pi.single_apply,dotProduct,mulVec,apply_ite (star : ℂ → ℂ),piece,hz i hi,mul_ite]
  have H := pooled hm hW hop (unit b) (unit q) he h0
  have ha : Real.sqrt (∑ i ∈ univ.erase o, vn (piece W o i *ᵥ e b)^2) = crossed W o b :=
    congrArg Real.sqrt (sum_congr rfl fun i hi => col_vn _ b (hz i (mem_erase.mp hi).1))
  have hb : Real.sqrt (∑ i ∈ univ.erase o, vn ((piece W o i)ᴴ *ᵥ e b)^2) = direct W o b := by
    unfold direct
    refine congrArg Real.sqrt (sum_congr rfl fun i hi => ?_)
    unfold e
    rw [col_vn _ b (by simp [piece,hz i (mem_erase.mp hi).1])]
    simp [piece]
  rw [ha,hb] at H
  linarith only [hd,H,debt_slice hm hW ht o]


theorem coupling (hn : 0 < n) (hm : 0 < m) (hW : IsProductPositive W) (ht : W.trace=1)
    {o p : Fin n} {b q : Fin m} (hop : o ≠ p) (hbq : b ≠ q)
    (hz : ∀ i, i ≠ o → W (o,b) (i,b) = 0) (hy : ∀ j, j ≠ b → W (o,b) (o,j) = 0) :
    4*direct W o b*crossed W o b + (W (o,b) (o,b)).re*(flank W o b+flank (rev W) b o) ≤
      1-(W*W).trace.re := by
  have ht' : (rev W).trace = 1 := ((Equiv.prodComm _ _).sum_comp (fun i => W i i)).trans ht
  have h := half hn (rev_bp hW) ht' hbq hop hy hz
  have hs : (rev W * rev W).trace = (W*W).trace := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,rev]
    apply Fintype.sum_equiv (Equiv.prodComm _ _)
    intro i
    exact (Equiv.prodComm _ _).sum_comp (fun j => W i.swap j * W j i.swap)
  have he : direct (rev W) b o = direct W o b := congrArg Real.sqrt sum_comm
  have he' : crossed (rev W) b o = crossed W o b := by
    unfold crossed
    rw [sum_comm]
    refine congrArg Real.sqrt (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
    change ‖W (i,b) (o,j)‖^2 = _
    rw [← hW.1.apply,norm_star]
  rw [hs,he,he',show rev W (b,o) (b,o)=W (o,b) (o,b) from rfl] at h
  linarith only [h,half hm hW ht hop hbq hz hy]

end OpenQuantumProblem15.MinorCost
