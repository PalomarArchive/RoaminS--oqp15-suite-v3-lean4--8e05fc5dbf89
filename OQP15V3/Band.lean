module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Classify
public import OQP15V3.UniformBand
public import OQP15V3.Tangent

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Band
open PurityContact
variable {n m : ℕ} {W R : State n m}

theorem strict_defect (hw : IsProductPositive W) (ht : W.trace.re=1)
    (hr : IsDensityMatrix R) (ha : IsAbsolutelyPPT R) (hg : (W*R).trace.re < 0) :
    0 < 1-(W*W).trace.re := by
  have hh := bp_frobenius_sq_le_trace_sq W hw
  rw [ht,one_pow] at hh
  by_contra! h
  have he := le_antisymm hh (by linarith)
  have ht' : W.trace = 1 := by
    have H : star W.trace = W.trace := by rw [← trace_conjTranspose,hw.1.eq]
    have hi := congrArg Complex.im H
    simp only [Complex.star_def,Complex.conj_im] at hi
    exact Complex.ext ht (by rw [Complex.one_im];linarith)
  have hpos (V X : State n m) (hx : X.PosSemidef) (v : Vec n m)
      (hv : V=vecMulVec v (star v)) : 0 ≤ (V*X).trace.re := by
    rw [hv,trace_mul_comm,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
    exact (Complex.nonneg_iff.mp (hx.dotProduct_mulVec_nonneg _)).1
  apply hg.not_ge
  rcases Compress.classify hw ht' he with ⟨v,hv⟩|⟨v,hv⟩
  · exact hpos _ _ hr.1 v hv
  have hpt : IsPPT R := by simpa using ha 1 (Submonoid.one_mem _)
  rw [← pt_trace_pair]
  exact hpos _ _ hpt v hv

theorem obstruction (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hr : IsDensityMatrix R) (ha : IsAbsolutelyPPT R) (hns : ¬ IsSeparable R)
    (hb : (R*R).trace.re ≤ 1 / ((n:ℝ)*m-1)+
      1/(40000*((min n m:ℕ):ℝ)^2*((n:ℝ)*m-1)^2)) :
    let t := (n:ℝ)*m-1
    let X := t • R
    let Δ := (X*X).trace.re-t
    ∃ W : State n m, IsProductPositive W ∧ W.trace.re=1 ∧ (W*X).trace.re < 0 ∧
      0 < 1-(W*W).trace.re ∧ 1-(W*W).trace.re < Δ ∧
      40000*((min n m:ℕ):ℝ)^2*Δ ≤ 1 ∧
      ∀ B : State n m, B.IsHermitian → (B*B).trace.re=B.trace.re^2 →
      0 ≤ (B*X).trace.re →
      (1-(W*W).trace.re)^2 < 4*Δ*((W-B)*(W-B)).trace.re := by
  intro t X Δ
  have ht : 0 < t := by
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
    unfold t
    nlinarith
  obtain ⟨W,hw,htw,hg⟩ := separate (by omega : 0 < n) (by omega : 0 < m) hr hns
  have hh := strict_defect hw htw hr ha hg
  have hx : X.IsHermitian := hr.1.isHermitian.smul (show IsSelfAdjoint t from star_trivial _)
  have hx' : X.trace.re=t := by
    unfold X
    rw [trace_smul,hr.2,Complex.real_smul,Complex.re_ofReal_mul,Complex.one_re,mul_one]
  have hc : (Fintype.card (Fin n × Fin m):ℝ)=t+1 := by simp [t,Fintype.card_prod]
  have hneg : (W*X).trace.re < 0 := by
    unfold X
    rw [Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg ht hg
  refine ⟨W,hw,htw,hneg,hh,?_,?_,?_⟩
  · have hs := ConditionalCone.square_nonneg _ ((hw.1.add hx).sub Matrix.isHermitian_one)
    rw [UniformBand.distance W X t hc hx'] at hs
    unfold Δ
    linarith only [hs,hneg,htw]
  · have hb' : (R*R).trace.re ≤ 1/t + 1/(40000*((min n m:ℕ):ℝ)^2*t^2) := hb
    have hne : 0 < ((min n m:ℕ):ℝ) := by exact_mod_cast (show 0 < min n m by omega)
    unfold Δ X
    rw [Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,Complex.real_smul,
      Complex.real_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul]
    field_simp at hb'
    linarith only [hb']
  · intro B hB he hpos
    exact lt_of_not_ge fun h => hneg.not_ge (UniformBand.transport W B X Δ (1-(W*W).trace.re)
      (1-B.trace.re) t hc hx hx' hw.1 hB htw (by ring) (by ring) (by rw [he]; ring)
      (by unfold Δ;ring) hh.le h hpos)

end Band
end OpenQuantumProblem15
end
