module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.MaximalAxis
public import OQP15V3.Width

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Band
open PurityContact Blocks MinorCost _root_.OpenQuantumProblem15.Maximal Finset
variable {n m : ℕ} {W : State n m} {o : Fin n} {b : Fin m}

theorem price_pos {A B : Sq m} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A*B).trace.re := by
  obtain ⟨r,v,hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hb
  rw [hv,Matrix.mul_sum,trace_sum,Complex.re_sum]
  refine sum_nonneg fun i _ => ?_
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  exact (Complex.nonneg_iff.mp (ha.dotProduct_mulVec_nonneg _)).1

theorem peak_row (hw : IsProductPositive W) (hp : Peaked W o b) (i : Fin n) :
    (blockTr W i)^2 - (W (o,b) (o,b)).re*blockTr W i ≤ debt W i i := by
  let c := (W (o,b) (o,b)).re
  have he : piece ((c:ℂ) • (1 : State n m) - W) i i = (c:ℂ) • (1:Sq m) - piece W i i := by
    ext x y : 2
    simp [piece,Matrix.one_apply]
  have h := piece_pos (upper_bp hw.1 hp) i
  rw [he] at h
  have hh := price_pos h (piece_pos hw i)
  rw [sub_mul,Matrix.smul_mul,one_mul,trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,
    Complex.re_ofReal_mul] at hh
  unfold debt blockTr
  rw [← F2_trace,(piece_pos hw i).isHermitian.eq]
  unfold c at hh
  linarith

theorem peak_lower (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hw : IsProductPositive W) (ht : W.trace=1) (hp : Peaked W o b)
    (hs : 40000*(n:ℝ)^2*(1-(W*W).trace.re) ≤ 1) :
    1 ≤ 2*(n:ℝ)*(W (o,b) (o,b)).re := by
  have dn : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h0 := blockTr_sum W
  rw [ht,Complex.one_re] at h0
  have h : ∃ i, 1 ≤ (n:ℝ)*blockTr W i := by
    by_contra! h
    have hh := sum_lt_sum_of_nonempty (s:=univ) ⟨o,mem_univ _⟩ fun i _ => h i
    rw [← Finset.mul_sum,h0] at hh
    simp at hh
  obtain ⟨i,hi⟩ := h
  have hh := debt_slice (by omega : 0 < m) hw ht i
  have h2 := sum_nonneg (s:=univ.erase i) fun j _ => debt_nn (by omega : 0 < m) hw i j
  have h3 := peak_row hw hp i
  have h4 : (blockTr W i)^2-(W (o,b) (o,b)).re*blockTr W i ≤ 1-(W*W).trace.re :=
    by linarith
  by_contra! hf
  have hx : 1/2 < (n:ℝ)*blockTr W i - n*(W (o,b) (o,b)).re := by linarith
  linarith only [hs,mul_le_mul_of_nonneg_left h4 (sq_nonneg (n:ℝ)),
    mul_le_mul hi hx.le (by norm_num) (by linarith : 0 ≤ (n:ℝ)*blockTr W i)]

end OpenQuantumProblem15.Band
