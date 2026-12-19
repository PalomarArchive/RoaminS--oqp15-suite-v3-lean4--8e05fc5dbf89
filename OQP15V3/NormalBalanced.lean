module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.NormalTrace
public import OQP15V3.NormalTile

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace NormalStep
open PurityContact PPTStep

variable {n : ℕ}

def Balanced (R : State 2 n) (B : Sq n) (x : Column n) : Prop :=
  tile R 0 0 = B*Bᴴ+dyad x ∧ tile R 0 1=B ∧ tile R 1 0=Bᴴ ∧ tile R 1 1=1

theorem reach {R : State 2 n} {B : Sq n} {x : Column n}
    (h : Balanced R B x) (hx : x ≠ 0) (z : Column n) (t : ℂ) :
    pair (B *ᵥ z+t • x) z ∈ LinearMap.range R.mulVecLin := by
  have hn : ip x x ≠ 0 := mt (ip_self _).mp hx
  let v := (t/ip x x) • x
  have he : dyad x *ᵥ v=t • x := by
    rw [dyad_vec,show v=(t/ip x x) • x by rfl,ip_mul,div_mul_cancel₀ _ hn]
  refine ⟨pair v (z-Bᴴ *ᵥ v),?_⟩
  funext ⟨i,k⟩
  change (R *ᵥ _) (i,k) = _
  rw [action]
  fin_cases i
  · have hh : tile R 0 0 *ᵥ v+tile R 0 1 *ᵥ (z-Bᴴ *ᵥ v) = B *ᵥ z+t • x := by
      rw [h.1,h.2.1,add_mulVec,he,Matrix.mulVec_sub,mulVec_mulVec]
      abel
    exact congrFun hh k
  · have hh : tile R 1 0 *ᵥ v+tile R 1 1 *ᵥ (z-Bᴴ *ᵥ v) = z := by
      rw [h.2.2.1,h.2.2.2,one_mulVec,add_sub_cancel]
    exact congrFun hh k

noncomputable def flipFirst (R : State 2 n) := (partialTranspose R)ᵀ

theorem lifted {R : State 2 n} (hr : R.IsHermitian) (a : Fin 2 → ℂ) (z : Column n)
    (ha : a ≠ 0) (hz : z ≠ 0)
    (hp : Pair.prod a z ∈ LinearMap.range R.mulVecLin)
    (hq : Pair.prod (star a) z ∈ LinearMap.range (flipFirst R).mulVecLin) : Shared R := by
  obtain ⟨v,hv⟩ := hq
  refine ⟨a,z,ha,hz,hp,star v,?_⟩
  change flipFirst R *ᵥ v = _ at hv
  change partialTranspose R *ᵥ star v = _
  funext ⟨i,j⟩
  have he := congrArg star (congrFun hv (i,j))
  simp only [flipFirst,mulVec,dotProduct,transpose_apply,star_sum,star_mul,Pair.prod,
    Pi.star_apply,star_star] at he ⊢
  have ht := Maximal.pt_hermitian hr
  simpa only [ht.apply,mul_comm] using he

theorem shared_balanced {R : State 2 n} (hr : R.IsHermitian) (hn : n ≤ 3)
    {B : Sq n} {x y : Column n} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : Balanced R B x) (k : Balanced (flipFirst R) Bᴴ y) :
    Shared R := by
  have htr : tile (flipFirst R) 0 0 = tile R 0 0 := rfl
  have eq := h.1.symm.trans (htr.symm.trans k.1)
  rw [conjTranspose_conjTranspose] at eq
  by_cases hi : Indep x y
  · obtain ⟨z,t,s,a,hz,h₁,h₂⟩ := solve_pair hn hx hi eq
    apply lifted hr ![a,1] z (fun he => by simpa using congrFun he 1) hz
    · have hp := reach h hx z t
      rw [h₁] at hp
      convert hp using 1
      funext ⟨i,j⟩
      fin_cases i <;> simp [Pair.prod,pair]
    · have hp := reach k hy z s
      rw [h₂] at hp
      convert hp using 1
      funext ⟨i,j⟩
      fin_cases i <;> simp [Pair.prod,pair]
  · obtain ⟨p,_,he⟩ := phase hi (traces eq).1
    apply lifted hr ![1,0] x (fun he => by simpa using congrFun he 0) hx
    · have hp := reach h hx 0 1
      rw [mulVec_zero,zero_add,one_smul] at hp
      convert hp using 1
      funext ⟨i,j⟩
      fin_cases i <;> simp [Pair.prod,pair]
    · have hp := reach k hy 0 p
      rw [mulVec_zero,zero_add,← he] at hp
      convert hp using 1
      funext ⟨i,j⟩
      fin_cases i <;> simp [Pair.prod,pair]

end NormalStep
end OpenQuantumProblem15
