module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.MinorMatrix
public import OQP15V3.ClassBase
public import OQP15V3.Blocks

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Spill
open Blocks (Sq)
open Radial Design PurityContact Compress
variable {n m : ℕ}

theorem full_average (W : State n m) :
    (∑ a : Sample (Fin n), defect (Compress.eval W (x a)) (Compress.eval W (x a))) =
      (Fintype.card (Sample (Fin n)):ℂ) * total W := by
  let f (i j k l : Fin n) := defect (piece W j i) (piece W l k)
  have he (a : Sample (Fin n)) :
      defect (Compress.eval W (x a)) (Compress.eval W (x a)) =
        ∑ i, ∑ j, ∑ k, ∑ l, f i j k l * (x a i*star (x a j)*(x a k*star (x a l))) := by
    let X (i j : Fin n) := (star (x a i) * x a j) • piece W i j
    have hh : Compress.eval W (x a) = ∑ p : Fin n × Fin n, X p.1 p.2 := by
      rw [Fintype.sum_prod_type]; rfl
    rw [hh,defect_sum]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [f,X,defect,trace_smul,Matrix.smul_mul,Matrix.mul_smul,smul_eq_mul]
    ring
  simp only [he]
  rw [wick]
  unfold total f
  congr 2
  exact Finset.sum_comm

theorem k_budget {M : Sq m} (hm : M.PosSemidef) (b : Fin m) :
    2*(K M b).trace.re ≤ (defect M M).re := by
  let f (i j : Fin m) := (M i i * M j j - M i j * M j i).re
  have hn (i j) : 0 ≤ f i j := by
    have h := (Complex.nonneg_iff.mp (positive hm i (axis j))).1
    simp only [delta,axis_br] at h
    exact h
  have h (i) : f i i = 0 := by simp [f]
  have hs (i j) : f i j = f j i := by unfold f; rw [mul_comm,mul_comm (M i j)]
  have he : (K M b).trace.re = ∑ i, f b i := by
    rw [Matrix.trace,Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [K,Matrix.diag_apply,f,mul_comm (M i b) (M b i)]
  have hf : (defect M M).re = ∑ i, ∑ j, f i j := by
    simp only [defect,Matrix.trace,Matrix.diag_apply,Finset.sum_mul,Finset.mul_sum,
      Matrix.mul_apply,Complex.sub_re,Complex.re_sum,f,Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  rw [he,hf,← Finset.add_sum_erase _ (fun i => ∑ j, f i j) (Finset.mem_univ b)]
  have h1 := Finset.add_sum_erase Finset.univ (f b) (Finset.mem_univ b)
  rw [h] at h1
  have h2 := Finset.sum_le_sum (s:=Finset.univ.erase b) fun i _ =>
    (hs b i).le.trans (Finset.single_le_sum (f:=f i) (fun j _ => hn i j) (Finset.mem_univ b))
  linarith

end OpenQuantumProblem15.Spill
