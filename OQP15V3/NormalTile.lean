module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.NormalPlane

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.NormalStep
open PurityContact
variable {n : ℕ}

noncomputable def pair (x y : Column n) : Fin 2 × Fin n → ℂ :=
  fun p => if p.1=0 then x p.2 else y p.2

noncomputable def tile (R : State 2 n) (i j : Fin 2) : Sq n :=
  fun k l => R (i,k) (j,l)

theorem action (R : State 2 n) (x y : Column n) (i : Fin 2) (k : Fin n) :
    (R *ᵥ pair x y) (i,k) = (tile R i 0 *ᵥ x+tile R i 1 *ᵥ y) k := by
  simp [mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,pair,tile]

end OpenQuantumProblem15.NormalStep
