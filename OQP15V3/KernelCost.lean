module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.WickBudget
public import OQP15V3.ClassBase
public import OQP15V3.Blocks

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Spill
open Blocks (Sq)
open Radial Design PurityContact Compress
variable {n m : ℕ}

noncomputable def N (W : State n m) (b : Fin m) :=
  ∑ a : Sample (Fin n), K (Compress.eval W (x a)) b

theorem N_pos {W : State n m} (hw : IsProductPositive W) (b : Fin m) :
    (N W b).PosSemidef := by
  unfold N
  induction (Finset.univ : Finset (Sample (Fin n))) using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (k_pos (psd hw _) _).add ih

theorem N_eval (W : State n m) (b : Fin m) (u : Fin m → ℂ) :
    br (N W b) u u =
      ∑ a : Sample (Fin n), delta (Compress.eval W (x a)) b (dropAt b u) := by
  simp only [← k_eval,← cut_eval,cut_k]
  simp only [N,br,Matrix.sum_mulVec,dotProduct_sum]

theorem N_budget {W : State n m} (hw : IsProductPositive W) (b : Fin m) :
    2*(N W b).trace.re ≤ (Fintype.card (Sample (Fin n)):ℝ)*(total W).re := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun a => fun _ => k_budget (psd hw (x a)) b
  rw [← Finset.mul_sum,← Complex.re_sum,← Complex.re_sum,full_average,
    ← Complex.ofReal_natCast,Complex.re_ofReal_mul] at h
  rw [N,trace_sum]
  exact h

theorem N_sq {W : State n m} (hw : IsProductPositive W) (b : Fin m) :
    2*(‖(N W b).trace‖^2 + Blocks.F2 (N W b)) ≤
      (Fintype.card (Sample (Fin n)):ℝ)^2*(total W).re^2 := by
  have hp := N_pos hw b
  have h := pos_defect hp
  have he := (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
  rw [defect,Complex.sub_re,Complex.mul_re,he,mul_zero,sub_zero,
    show (N W b*N W b).trace.re=Blocks.F2 (N W b) by rw [← Blocks.F2_trace,hp.isHermitian.eq]] at h
  have hh := pow_le_pow_left₀ (mul_nonneg (by norm_num) (Complex.nonneg_iff.mp hp.trace_nonneg).1)
    (N_budget hw b) 2
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,he]
  linarith only [h,hh]

end OpenQuantumProblem15.Spill
