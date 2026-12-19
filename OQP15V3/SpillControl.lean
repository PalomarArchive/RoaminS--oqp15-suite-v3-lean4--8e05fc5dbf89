module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.KernelCost
public import OQP15V3.SpillSlope
public import OQP15V3.ClassBase
public import OQP15V3.Blocks

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Spill
open Blocks (Sq)
open Radial Design PurityContact Compress
variable {n m : ℕ}

open Finset
variable {W : State n m} {o : Fin n} {b : Fin m}

noncomputable def spill (W : State n m) (o : Fin n) (b : Fin m) :=
  ∑ i ∈ univ.erase o, Blocks.F2 (cut (piece W o i) b)

theorem slope_avg (W : State n m) (o : Fin n) (b : Fin m) :
    (Fintype.card (Sample (Fin m)):ℝ) * spill W o b ≤
      ∑ a : Sample (Fin m), ∑ i, ‖slope W o (dropAt b (x a)) i‖^2 := by
  rw [sum_comm,spill,Finset.mul_sum]
  have h := Finset.add_sum_erase Finset.univ
    (fun i => ∑ a : Sample (Fin m), ‖slope W o (dropAt b (x a)) i‖^2) (mem_univ o)
  rw [← h,show (∑ a : Sample (Fin m), ‖slope W o (dropAt b (x a)) o‖^2)=0 by simp [slope],zero_add]
  apply sum_le_sum
  intro i hi
  simp only [slope,ite_eq_right (mem_erase.mp hi).1,norm_star,← cut_eval]
  unfold br
  rw [quad]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

theorem energy_bound (hw : IsProductPositive W)
    (hz : ∀ i, i ≠ o → W (o,b) (i,b)=0)
    (hy : ∀ j, j ≠ b → W (o,b) (o,j)=0) :
    ‖W (o,b) (o,b)‖^2 * spill W o b ≤ 4*(total W).re^2 := by
  let R := (Fintype.card (Sample (Fin n)):ℝ)
  let S := (Fintype.card (Sample (Fin m)):ℝ)
  have he (a : Sample (Fin m)) :
      R^2*‖W (o,b) (o,b)‖^2*(∑ i, ‖slope W o (dropAt b (x a)) i‖^2) ≤
        8*‖br (N W b) (x a) (x a)‖^2 := by
    apply (slope_sum hw hz hy _ (by simp [dropAt])).trans
    rw [N_eval,← Complex.re_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have h := Finset.sum_le_sum (s:=univ) fun a _ => he a
  simp only [← Finset.mul_sum,br,quad] at h
  have hn := N_sq hw b
  unfold Blocks.F2 at hn
  apply le_of_mul_le_mul_left _ (show 0 < R^2*S by unfold R S; positivity)
  unfold R S at *
  linarith only [h,mul_le_mul_of_nonneg_left hn (show 0 ≤ (Fintype.card (Sample (Fin m)):ℝ) by positivity),
    mul_le_mul_of_nonneg_left (slope_avg W o b)
      (show 0 ≤ (Fintype.card (Sample (Fin n)):ℝ)^2*‖W (o,b) (o,b)‖^2 by positivity)]

end OpenQuantumProblem15.Spill
