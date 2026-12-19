module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.JointAPPT
public import OQP15V3.RankTwoBase
public import OQP15V3.Band

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Profile
open JointTest
open Spill hiding axis
open PurityContact Blocks MinorCost GurvitsBarnum.Contr
open Finset hiding val
variable {n m : ℕ} {R W : State n m} {o : Fin n} {b : Fin m}


theorem swap_mul (W R : State n m) : rev (W*R) = rev W * rev R := Schmidt.rev_mul W R

theorem swap_tr (W : State n m) : (rev W).trace=W.trace := Schmidt.rev_trace W

theorem swap_unit {U : State n m} (hu : U ∈ unitaryGroup _ ℂ) :
    rev U ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff,show star (rev U) = rev (star U) from rfl,← swap_mul,
    mem_unitaryGroup_iff.mp hu]
  ext ⟨i,j⟩ ⟨k,l⟩ : 2
  simp [rev,Matrix.one_apply,and_comm]

theorem swap_appt (ha : IsAbsolutelyPPT R) : IsAbsolutelyPPT (rev R) := by
  intro U hu
  have h : (partialTranspose (rev U * R * star (rev U))).PosSemidef := ha _ (swap_unit hu)
  have he : rev (rev U * R * star (rev U)) = U*rev R*star U := by
    rw [swap_mul,swap_mul]
    rfl
  unfold IsPPT
  rw [← he]
  exact h.transpose.submatrix Prod.swap

end OpenQuantumProblem15.Profile
