module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.NormalPlane

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace NormalStep
open PurityContact PPTStep

theorem one_shared (R : State 2 1) (hne : R ≠ 0) : Shared R := by
  have ht : partialTranspose R=R := by
    ext ⟨u,v⟩ ⟨k,l⟩ : 2
    rw [Subsingleton.elim v l]
    rfl
  have hv : ∃ v, R *ᵥ v ≠ 0 := by
    by_contra! h
    apply hne
    ext i j : 2
    simpa using congrFun (h (Pi.single j 1)) i
  obtain ⟨v,hv⟩ := hv
  let a := fun i => (R *ᵥ v) (i,0)
  have ha : a ≠ 0 := by
    intro hz
    apply hv
    funext ⟨i,j⟩
    rw [Subsingleton.elim j 0]
    exact congrFun hz i
  have hp : Pair.prod a (1 : Column 1) ∈ LinearMap.range R.mulVecLin := by
    refine ⟨v,?_⟩
    funext ⟨i,j⟩
    rw [Subsingleton.elim j 0]
    simp [Pair.prod,a]
  exact ⟨a,1,ha,one_ne_zero,hp,by rwa [ht,star_one]⟩

end NormalStep
end OpenQuantumProblem15
