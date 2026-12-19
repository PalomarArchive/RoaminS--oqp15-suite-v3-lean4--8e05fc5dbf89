module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.NormalEigen
public import OQP15V3.NormalCorner

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace NormalStep

variable {n : ℕ}

noncomputable def dyad (x : Column n) := vecMulVec x (star x)

theorem tr (x : Column n) : (dyad x).trace = ip x x := by
  rw [dyad,trace_vecMulVec,dotProduct_comm]
  rfl

theorem tr_mul (D : Sq n) (x : Column n) : (D*dyad x).trace = ip x (D *ᵥ x) := by
  rw [dyad,mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  rfl

theorem dyad_vec (x y : Column n) : dyad x *ᵥ y = ip x y • x := by
  ext i
  simp only [ip,dyad,mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem tr_sq (x : Column n) : (dyad x * dyad x).trace = ip x x*ip x x := by
  rw [tr_mul,dyad_vec,ip_mul]

theorem move (A : Sq n) (x y : Column n) : ip (A *ᵥ x) y=ip x (Aᴴ *ᵥ y) := by
  rw [ip,star_mulVec,← dotProduct_mulVec]
  rfl

theorem tr_deficit (D : Sq n) (x : Column n) :
    ((D-dyad x)*(D-dyad x)).trace = (D*D).trace-2*ip x (D *ᵥ x)+ip x x*ip x x := by
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,trace_sub,trace_sub,trace_sub,
    trace_mul_comm (dyad x),tr_mul,tr_sq]
  ring

theorem traces {B : Sq n} {x y : Column n}
    (ht : B*Bᴴ+dyad x = Bᴴ*B+dyad y) :
    ip x x=ip y y ∧ ip (Bᴴ *ᵥ x) (Bᴴ *ᵥ x)=ip (B *ᵥ y) (B *ᵥ y) ∧
    ip x (Bᴴ *ᵥ x)=ip (B *ᵥ y) y ∧ ip y (Bᴴ *ᵥ x)=ip (B *ᵥ y) x := by
  have he := congrArg Matrix.trace ht
  rw [trace_add,trace_add,tr,tr,trace_mul_comm B] at he
  have hl := add_left_cancel he
  refine ⟨hl,?_,?_,(move B y x).symm⟩
  · let A := B*Bᴴ+dyad x
    have hh : A-dyad x=B*Bᴴ := add_sub_cancel_right _ _
    have hk : A-dyad y=Bᴴ*B := by unfold A; rw [ht,add_sub_cancel_right]
    have hn : ((A-dyad x)*(A-dyad x)).trace = ((A-dyad y)*(A-dyad y)).trace := by
      rw [hh,hk,← Matrix.mul_assoc,Matrix.mul_assoc B Bᴴ B,trace_mul_comm _ Bᴴ]
      simp only [Matrix.mul_assoc]
    rw [tr_deficit,tr_deficit,hl] at hn
    have hp : ip x (A *ᵥ x)=ip y (A *ᵥ y) := by
      have h := add_right_cancel hn
      have h' := sub_right_inj.mp h
      exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) h'
    rw [move,move,conjTranspose_conjTranspose,mulVec_mulVec,mulVec_mulVec,← hh,← hk,
      sub_mulVec,sub_mulVec,ip_sub,ip_sub,hp]
    rw [dyad_vec,dyad_vec,ip_mul,ip_mul,hl]
  · have hh := congrArg (fun D : Sq n => (Bᴴ*D).trace) ht
    simp only [Matrix.mul_add,trace_add,tr_mul] at hh
    rw [← Matrix.mul_assoc Bᴴ B Bᴴ,trace_mul_comm _ Bᴴ] at hh
    rw [move]
    exact add_left_cancel hh

theorem solve_pair {B : Sq n} {x y : Column n} (hn : n ≤ 3) (hx : x ≠ 0)
    (hi : Indep x y) (ht : B*Bᴴ+dyad x = Bᴴ*B+dyad y) :
    ∃ (z : Column n) (t s a : ℂ), z ≠ 0 ∧
      B *ᵥ z+t • x=a • z ∧ Bᴴ *ᵥ z+s • y=star a • z := by
  obtain ⟨hl,he,h₁,h₂⟩ := traces ht
  obtain ⟨p,b,hp,hb⟩ := choose_corner hn hx hi hl he h₁ h₂
  have hdy : dyad (p • y)=dyad y := by
    ext i j : 2
    simp only [dyad,vecMulVec_apply,Pi.star_apply,Pi.smul_apply,smul_eq_mul,star_mul]
    linear_combination y i*star (y j)*hp
  have hh : ip x x=ip (p • y) (p • y) := by rw [ip_left,ip_mul,← mul_assoc,hp,one_mul,hl]
  rw [← Matrix.mulVec_smul] at hb
  obtain ⟨z,t,a,hz,hz₁,hz₂⟩ := solve hx (show B*Bᴴ+dyad x=Bᴴ*B+dyad (p • y) by
    rw [hdy,ht]) hh hb
  rw [smul_smul] at hz₂
  exact ⟨z,t,t*p,a,hz,hz₁,hz₂⟩

end NormalStep
end OpenQuantumProblem15
