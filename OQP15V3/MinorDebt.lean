module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.RowIdentities
public import OQP15V3.ClassBase

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.MinorCost
open PurityContact Blocks GurvitsBarnum.Contr
variable {m : ℕ} {u v w : Fin m → ℂ}

variable {n : ℕ} {W : State n m}

noncomputable def debt (W : State n m) (i j : Fin n) : ℝ :=
  blockTr W i * blockTr W j - F2 (piece W i j)

theorem debt_sym (hh : W.IsHermitian) (i j) : debt W i j = debt W j i := by
  rw [debt,debt,mul_comm,← Budget.piece_adj hh i j,F2_adj]

theorem debt_nn (hm : 0 < m) (hw : IsProductPositive W) (i j) : 0 ≤ debt W i j :=
  sub_nonneg.mpr (F2_piece hm hw i j)

theorem debt_total (hh : W.IsHermitian) (ht : W.trace = 1) :
    ∑ i, ∑ j, debt W i j = 1-(W*W).trace.re := by
  have he (i j) : F2 (piece W i j) = (piece W i j * piece W j i).trace.re := by
    rw [← F2_trace,Budget.piece_adj hh]
  have hs : ∑ i, ∑ j, (piece W i j * piece W j i).trace = (W*W).trace := Compress.square W
  simp only [debt,he,Finset.sum_sub_distrib,← Complex.re_sum,← Finset.mul_sum,
    ← Finset.sum_mul,blockTr_sum,ht,Complex.one_re,one_mul,hs]

theorem debt_slice (hm : 0 < m) (hw : IsProductPositive W) (ht : W.trace = 1) (i) :
    debt W i i + 2 * ∑ j ∈ Finset.univ.erase i, debt W i j ≤ 1-(W*W).trace.re := by
  rw [← debt_total hw.1 ht]
  have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (fun k => ∑ j, debt W k j)
    (Finset.mem_univ i)
  have h2 := Finset.add_sum_erase Finset.univ (debt W i) (Finset.mem_univ i)
  have h3 : ∑ j ∈ Finset.univ.erase i, debt W i j ≤
      ∑ k ∈ Finset.univ.erase i, ∑ j, debt W k j := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [debt_sym hw.1 i k]
    exact Finset.single_le_sum (f:=debt W k) (fun j _ => debt_nn hm hw k j)
      (Finset.mem_univ _)
  linarith

end OpenQuantumProblem15.MinorCost
