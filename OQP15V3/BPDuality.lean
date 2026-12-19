module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Frobenius
public import OQP15V3.ThreeBudget

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

-- The AS to APPT implication adapts Pair.lean and Contact.lean (v1).
theorem ppt_of_as_v2 {n m : ℕ} {R : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ}
    (h : IsAbsolutelySeparable R) : IsAbsolutelyPPT R := by
  intro U hu
  obtain ⟨r,p,a,b,hp,_,ha,hb,he⟩ := h U hu
  rw [he]
  have hid : partialTranspose (∑ i, p i • (a i ⊗ₖ b i)) =
      ∑ i, p i • (a i ⊗ₖ (b i)ᵀ) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [partialTranspose,Matrix.sum_apply,Matrix.smul_apply]
  unfold IsPPT
  rw [hid]
  exact Matrix.posSemidef_sum _ (fun i _ =>
    ((ha i).1.kronecker (hb i).1.transpose).smul (hp i))

namespace Budget
abbrev Mat (n m : ℕ) := Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ
variable {n m : ℕ}

theorem projection_pos {P : Mat n m} (h : P.IsHermitian) (hs : P*P=P) : P.PosSemidef := by
  simpa only [h.eq,hs] using posSemidef_self_mul_conjTranspose P

theorem dual [NeZero n] [NeZero m] {R : Mat n m} (hh : R.IsHermitian)
    (ht : R.trace = 1) (h : ∀ W, IsProductPositive W → 0 ≤ (W*R).trace.re) :
    IsSeparable R := by
  refine Bridge.isSeparable_of_gurvitsBarnum ?_ ht
  by_contra hn
  obtain ⟨W,hw,hb,hd⟩ := GurvitsBarnum.exists_blockPositive_separating hh hn
  exact hd.not_ge (h W ⟨hw,hb⟩)

def Three (n m : ℕ) : Prop :=
  ∀ W : Mat n m, IsProductPositive W → ∀ P : Mat n m, P.PosSemidef →
    (1-P).PosSemidef → P.trace.re ≤ 3 → 0 ≤ (W*(1+P)).trace.re

theorem low_dim (hd : n*m ≤ 9) : Three n m := by
  intro W hw P hp hc _
  have hb : GurvitsBarnum.IsBlockPositive W := hw.2
  apply hb.trace_nonneg
  have hh : (1+P).IsHermitian := isHermitian_one.add hp.isHermitian
  apply GurvitsBarnum.isSeparable_of_sum_norm_sq_sub_smul_one_le
    (show (0:ℝ) < 3/2 by norm_num) hh
  rw [Bridge.sum_norm_sq_sub_smul_one,← Bridge.re_trace_mul_self hh]
  have hpos : 0 ≤ (P*(1-P)).trace.re := by
    obtain ⟨r,v,hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hc
    rw [hv,Matrix.mul_sum,trace_sum,Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
    exact (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg (v i))).1
  rw [mul_sub,mul_one,trace_sub,Complex.sub_re] at hpos
  have hs : (Fintype.card (Fin n × Fin m) : ℝ) ≤ 9 := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    exact_mod_cast hd
  simp only [add_mul,mul_add,one_mul,mul_one,trace_add,trace_one,Complex.add_re,Complex.natCast_re]
  linarith

theorem transfer (h : Three n m) (hn : 3 ≤ n) (hm : 3 ≤ m)
    (P : Mat n m) (hh : P.IsHermitian) (hs : P*P=P) (ht : P.trace=3)
    (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    IsAbsolutelySeparable ((((n : ℝ)*m+3*x : ℝ)⁻¹ : ℂ) • (1 + (x : ℂ) • P)) := by
  let : NeZero n := ⟨by omega⟩
  let : NeZero m := ⟨by omega⟩
  have ht0 : 0 < (n : ℝ)*m+3*x := by positivity
  have hz : (((n : ℝ)*m+3*x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hd : IsDensityMatrix ((((n : ℝ)*m+3*x : ℝ)⁻¹ : ℂ) • (1 + (x : ℂ) • P)) := by
    constructor
    · exact (Matrix.PosSemidef.one.add ((projection_pos hh hs).smul
        (show (0:ℂ) ≤ (x:ℂ) by exact_mod_cast hx))).smul
        (show (0:ℂ) ≤ (((n:ℝ)*m+3*x:ℝ):ℂ)⁻¹ by exact_mod_cast (inv_pos.mpr ht0).le)
    · rw [trace_smul,trace_add,trace_one,trace_smul,ht,smul_eq_mul,smul_eq_mul]
      convert inv_mul_cancel₀ hz using 2
      simp [Fintype.card_prod,mul_comm]
  intro U hU
  have hd' := Bridge.isDensityMatrix_conj hd hU
  apply dual hd'.1.isHermitian hd'.2
  intro W hw
  have hw0 := GurvitsBarnum.Witness.trace_re_nonneg_of_blockPositive
    (fun _ hφ h1 => GurvitsBarnum.contractionBound_of_isPositiveMap hφ h1) hw.1 hw.2
  have hc : (1-P).PosSemidef := by
    apply projection_pos (isHermitian_one.sub hh)
    rw [sub_mul,one_mul,mul_sub,mul_one,hs,sub_self,sub_zero]
  have hu1 := mem_unitaryGroup_iff.mp hU
  have hu2 := mem_unitaryGroup_iff'.mp hU
  have he : (1-U*P*star U).PosSemidef := by
    simpa only [← star_eq_conjTranspose,mul_sub,mul_one,sub_mul,hu1] using
      hc.mul_mul_conjTranspose_same U
  have ht' : (U*P*star U).trace.re ≤ 3 := by
    rw [trace_mul_cycle,hu2,Matrix.one_mul,ht]
    norm_num
  have hh' := h W hw _ ((projection_pos hh hs).mul_mul_conjTranspose_same U) he ht'
  rw [mul_add,mul_one,trace_add,Complex.add_re] at hh'
  simp only [Matrix.mul_smul,Matrix.smul_mul,mul_add,add_mul,mul_one,hu1,
    trace_smul,trace_add,smul_eq_mul,← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.add_re]
  rw [← mul_add]
  apply mul_nonneg (inv_nonneg.mpr ht0.le)
  exact ThreeBudget.rankThreeTransfer W.trace.re x _ W.trace.re le_rfl hw0 hx hu (by change 0 ≤ W.trace.re + (W * (U * P * star U)).trace.re at hh'; linarith)
end Budget
end OpenQuantumProblem15
end
