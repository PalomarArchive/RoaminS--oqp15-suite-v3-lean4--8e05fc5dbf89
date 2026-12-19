module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.JointTail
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


noncomputable def strip (W : State n m) (o : Fin n) (b : Fin m) :=
  vecMulVec (ff W o b) (star (axis (o,b))) + vecMulVec (axis (o,b)) (star (ff W o b))

noncomputable def K (W : State n m) (o : Fin n) (b : Fin m) :=
  W - val W (o,b) • E (o,b) - strip W o b - partialTranspose (strip (partialTranspose W) o b)

theorem strip_h (W : State n m) (o : Fin n) (b : Fin m) : (strip W o b).IsHermitian := by
  ext i j : 2
  simp [strip,vecMulVec_apply,add_comm,mul_comm]

theorem K_h (hw : W.IsHermitian) (o : Fin n) (b : Fin m) : (K W o b).IsHermitian :=
  ((hw.sub ((E_h _).smul (show IsSelfAdjoint (val W (o,b)) from star_trivial _))).sub
    (strip_h _ _ _)).sub (Maximal.pt_hermitian (strip_h _ _ _))

theorem strip_tr (W : State n m) (o : Fin n) (b : Fin m) : (strip W o b).trace=0 := by
  rw [strip,trace_add,trace_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_comm (axis _)]
  change ip _ _ + ip _ _ = _
  rw [flip_ip (ff _ _ _),axis_ip]
  simp [ff]

theorem K_tr (W : State n m) (o : Fin n) (b : Fin m) :
    (K W o b).trace.re = W.trace.re - val W (o,b) := by
  simp [K,pt_tr,strip_tr,E_tr,Complex.real_smul]

theorem K_val (hw : W.IsHermitian) (o : Fin n) (b : Fin m) : val (K W o b) (o,b) = 0 := by
  unfold val
  simp [K,E,strip,vecMulVec_apply,ff,partialTranspose,axis,diag_real hw,Complex.real_smul]

theorem K_ff (W : State n m) (o : Fin n) (b : Fin m) : ff (K W o b) o b = 0 := by
  funext ⟨i,j⟩
  by_cases h : i=o <;> by_cases k : j=b <;>
    simp [ff,h,k,K,E,strip,vecMulVec_apply,axis,partialTranspose]

theorem K_pt (W : State n m) (o : Fin n) (b : Fin m) :
    ff (partialTranspose (K W o b)) o b = 0 := by
  funext ⟨i,j⟩
  by_cases h : i=o <;> by_cases k : j=b <;>
    simp [ff,h,k,K,E,strip,vecMulVec_apply,axis,partialTranspose]

end OpenQuantumProblem15.Profile
