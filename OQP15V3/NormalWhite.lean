module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.NormalFilter
public import OQP15V3.NormalRank

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace NormalStep
open PurityContact PPTStep
variable {n : ℕ} {R : State 2 n}

def Free (R : State 2 n) : Prop :=
  ∀ (a : Fin 2 → ℂ) (b : Column n), a ≠ 0 → b ≠ 0 → R *ᵥ Pair.prod a b ≠ 0

theorem bottom_definite (hr : R.PosSemidef) (hf : Free R) : (tile R 1 1).PosDef := by
  let a : Fin 2 → ℂ := ![0,1]
  have ha : a ≠ 0 := fun h => by simpa [a] using congrFun h 1
  have hp : (tile R 1 1).PosSemidef := hr.submatrix (fun j => (1,j))
  apply hp.posDef_iff_det_ne_zero.mpr
  intro hd
  obtain ⟨b,hb,h0⟩ := exists_mulVec_eq_zero_iff.mpr hd
  apply hf a b ha hb
  apply hr.dotProduct_mulVec_zero_iff.mp
  have he : star (Pair.prod a b) ⬝ᵥ R *ᵥ Pair.prod a b = star b ⬝ᵥ tile R 1 1 *ᵥ b := by
    simp [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,Pair.prod,a,mulVec,tile]
  rw [he,h0,dotProduct_zero]

open scoped MatrixOrder in
theorem whiten {D : Sq n} (hd : D.PosDef) :
    ∃ B C : Sq n, B*C=1 ∧ C*B=1 ∧ B*D*Bᴴ=1 := by
  classical
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hd.posSemidef.nonneg
  let C := Aᴴ
  have he : D=C*Cᴴ := by unfold C; rw [conjTranspose_conjTranspose]; exact hA
  have hn := hd.posSemidef.posDef_iff_det_ne_zero.mp hd
  rw [he,det_mul] at hn
  have hC : IsUnit C.det := isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hn)
  have hl := Matrix.nonsing_inv_mul C hC
  refine ⟨C⁻¹,C,hl,Matrix.mul_nonsing_inv C hC,?_⟩
  rw [he,← Matrix.mul_assoc,hl,one_mul,← conjTranspose_mul,hl,conjTranspose_one]

theorem filtered_shared {B C : Sq n} (hr : R.PosSemidef) (hs : IsPPT R)
    (hi : B*C=1) (hj : C*B=1) (hh : B*tile R 1 1*Bᴴ=1)
    (hn : n ≤ 3) (hk : R.rank=n+1) (hk' : (partialTranspose R).rank=n+1) :
    Shared R := by
  have hu : tensor C*tensor B*R=R := by
    rw [tensor_mul,hj,tensor,one_kronecker_one,one_mul]
  have hv : tensor (adj C)*tensor (adj B)*partialTranspose R=partialTranspose R := by
    rw [tensor_mul,adj_mul,hj,adj,conjTranspose_one,transpose_one,tensor,one_kronecker_one,one_mul]
  apply lift_shared hi hu hv
  apply standard_shared (R:=filterBy B R) hn (hr.mul_mul_conjTranspose_same _)
  · rw [IsPPT,filter_pt]
    exact hs.mul_mul_conjTranspose_same _
  · rw [filter_tile,hh]
  · rw [← hk]
    have h := filter_rank C (filterBy B R)
    rw [restore hr.isHermitian hu] at h
    exact le_antisymm (filter_rank B R) h
  · rw [filter_pt,← hk']
    have h := filter_rank (adj C) (filterBy (adj B) (partialTranspose R))
    rw [restore hs.isHermitian hv] at h
    exact le_antisymm (filter_rank _ _) h

theorem unfiltered (hr : R.PosSemidef) (hs : IsPPT R) (hf : Free R)
    (hn : n ≤ 3) (hk : R.rank=n+1) (hk' : (partialTranspose R).rank=n+1) :
    Shared R := by
  obtain ⟨B,C,h₁,h₂,h₃⟩ := whiten (bottom_definite hr hf)
  exact filtered_shared hr hs h₁ h₂ h₃ hn hk hk'

theorem rank_four {R : State 2 3} (hr : R.PosSemidef) (hs : IsPPT R)
    (hk : R.rank=4) (hk' : (partialTranspose R).rank=4) (hf : ProductFree R) :
    Shared R :=
  unfiltered hr hs hf le_rfl hk hk'

end NormalStep
end OpenQuantumProblem15
