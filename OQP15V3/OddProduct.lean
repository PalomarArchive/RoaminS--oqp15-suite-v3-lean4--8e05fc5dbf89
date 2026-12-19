module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.OddSphere
public import OQP15V3.Pair

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OddSphere

abbrev Qbit := Fin 2 → ℂ
abbrev Qtrit := Fin 3 → ℂ
abbrev Bi := Fin 2 × Fin 3 → ℂ

noncomputable def axis (p : Sphere) (i : Fin 2) : ℂ :=
  if i = 0 then p.val.1 else p.val.2

theorem axis_ne (p : Sphere) : axis p ≠ 0 := by
  intro he
  have ha := congrFun he 0
  have hb := congrFun he 1
  simp [axis] at ha hb
  have hh := p.property
  simp [ha,hb] at hh

theorem det_odd (A : Sphere → Matrix (Fin 3) (Fin 3) ℂ)
    (hc : ∀ i j, Continuous fun p => A p i j)
    (ho : ∀ p, A (antipode p) = - A p) :
    ∃ p, ∃ b : Qtrit, b ≠ 0 ∧ A p *ᵥ b = 0 := by
  have h : Continuous fun p => (A p).det := by
    simp only [Matrix.det_fin_three]
    fun_prop
  obtain ⟨p,hp⟩ := odd_zero _ h (by
    intro p
    rw [ho,Matrix.det_neg]
    norm_num)
  exact ⟨p,Matrix.exists_mulVec_eq_zero_iff.mpr hp⟩

noncomputable def chooseAxis (e : Bool) (x : Qbit) :=
  if e then star x else x

theorem simultaneous (constraints : Fin 3 → Bi) (side : Fin 3 → Bool) :
    ∃ a : Qbit, ∃ b : Qtrit, a ≠ 0 ∧ b ≠ 0 ∧
      ∀ i, constraints i ⬝ᵥ Pair.prod (chooseAxis (side i) a) b = 0 := by
  let A (p : Sphere) : Matrix (Fin 3) (Fin 3) ℂ :=
    fun i j => ∑ k, constraints i (k,j) * chooseAxis (side i) (axis p) k
  have hc : ∀ i j, Continuous fun p => A p i j := by
    intro i j
    apply continuous_finsetSum
    intro k _
    apply Continuous.const_mul
    unfold chooseAxis axis
    cases side i <;> by_cases he : k = 0 <;> simp [he] <;> fun_prop
  have ho : ∀ p, A (antipode p) = - A p := by
    intro p
    have hh : axis (antipode p) = - axis p := by
      funext i
      by_cases hi : i = 0 <;> simp [axis,antipode,hi]
    ext i j : 2
    rw [Matrix.neg_apply]
    cases h : side i <;> simp [A,chooseAxis,h,hh] <;> ring
  obtain ⟨p,b,hb,h0⟩ := det_odd A hc ho
  refine ⟨axis p,b,axis_ne p,hb,fun i => ?_⟩
  have he := congrFun h0 i
  simp only [Matrix.mulVec,dotProduct,A,Finset.sum_mul,Pi.zero_apply,mul_assoc] at he
  simp only [dotProduct,Fintype.sum_prod_type,Pair.prod]
  rw [Finset.sum_comm]
  exact he

end OddSphere
end OpenQuantumProblem15
