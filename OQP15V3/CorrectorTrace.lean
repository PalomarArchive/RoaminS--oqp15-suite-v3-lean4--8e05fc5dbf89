module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Corrector
public import OQP15V3.PeakEstimates
public import OQP15V3.Blocks

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Repair
open Compress PurityContact
variable {n m : ℕ} {W : State n m}


open MinorCost Finset Spill
open Compress (piece rev L)

theorem flank_eq (W : State n m) (o : Fin n) (b : Fin m) :
    flank W o b = ∑ j ∈ univ.erase b, (W (o,j) (o,j)).re := by
  unfold flank Blocks.blockTr
  rw [Matrix.trace,Complex.re_sum,← add_sum_erase _ _ (mem_univ b)]
  simp [Blocks.piece]

theorem tensor_trace (hw : IsProductPositive W) (o : Fin n) (b : Fin m) :
    (core (tensor W o b) o b).trace.re = flank (Compress.rev W) b o * flank W o b := by
  rw [Matrix.trace,Complex.re_sum,← show tailSum o b (fun p => (tensor W o b p p).re) =
    ∑ p, (Matrix.diag (core (tensor W o b) o b) p).re by
      rw [← tail_restrict]
      refine sum_congr rfl fun ⟨i,j⟩ _ => ?_
      by_cases h : i=o <;> by_cases k : j=b <;>
        simp [core,Blocks.masked,GurvitsBarnum.kroneckerVec,veil,h,k]]
  rw [flank_eq,flank_eq,Finset.sum_mul_sum,tailSum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have h : 0 = (W (o,j) (o,j)).im :=
    (Complex.nonneg_iff.mp ((piece_pos hw o).diag_nonneg (i:=j))).2
  simp [tensor,Compress.piece,Compress.rev,Complex.mul_re,← h]

theorem trace_J (hw : IsProductPositive W) (o : Fin n) (b : Fin m) (r : ℝ) :
    (core (J W o b r) o b).trace.re =
      r*(core W o b).trace.re + ((1+r⁻¹)/peak W o b)*flank (Compress.rev W) b o * flank W o b := by
  have he : core (J W o b r) o b =
      r • core W o b + ((1+r⁻¹)/peak W o b) • core (tensor W o b) o b := by
    ext p q : 2
    simp only [core,Blocks.masked,J,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul]
    ring
  rw [he,trace_add,trace_smul,trace_smul,Complex.add_re,Complex.real_smul,Complex.real_smul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,tensor_trace hw,mul_assoc]


theorem J_estimate (hw : IsProductPositive W) (ht : W.trace=1)
    {o : Fin n} {b : Fin m} {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) (hc : 0 < peak W o b)
    (hs : flank W o b + flank (Compress.rev W) b o ≤ r) :
    (core (J W o b r) o b).trace.re ≤ r+r/(2*peak W o b) := by
  have ha := Band.flank_nn hw o b
  have hb : 0 ≤ flank (Compress.rev W) b o := Band.flank_nn (rev_bp hw) b o
  have h1 : (core W o b).trace.re ≤ 1 := by
    rw [core_trace,ht,Complex.one_re]
    change 1-peak W o b-flank W o b-flank (Compress.rev W) b o ≤ 1
    linarith
  have h2 := pow_le_pow_left₀ (add_nonneg ha hb) hs 2
  rw [trace_J hw]
  apply add_le_add (by simpa using mul_le_mul_of_nonneg_left h1 hr.le)
  field_simp
  have h3 : 0 ≤ (1-r)*(flank (Compress.rev W) b o * flank W o b) :=
    mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg hb ha)
  linarith only [h2,h3,sq_nonneg (flank W o b-flank (Compress.rev W) b o)]

end OpenQuantumProblem15.Repair
