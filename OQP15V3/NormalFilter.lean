module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.NormalTile

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace NormalStep
open PurityContact PPTStep
variable {n m k : ℕ}

noncomputable def tensor (C : Matrix (Fin m) (Fin n) ℂ) :=
  (1 : Sq 2) ⊗ₖ C

noncomputable def adj (C : Matrix (Fin m) (Fin n) ℂ) := (Cᴴ)ᵀ

noncomputable def filterBy (C : Matrix (Fin m) (Fin n) ℂ) (R : State 2 n) : State 2 m :=
  tensor C * R * (tensor C)ᴴ

theorem tensor_mul (C : Matrix (Fin k) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ) :
    tensor C * tensor B = tensor (C*B) := by
  rw [tensor,tensor,tensor,← mul_kronecker_mul,one_mul]

theorem tensor_apply (C : Matrix (Fin m) (Fin n) ℂ) (a : Fin 2 → ℂ) (z : Column n) :
    tensor C *ᵥ Pair.prod a z=Pair.prod a (C *ᵥ z) := by
  funext ⟨i,j⟩
  simp [tensor,Pair.prod,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,
    mul_ite,ite_mul,Finset.mul_sum,mul_left_comm]

theorem adj_mul (C : Matrix (Fin k) (Fin m) ℂ) (B : Matrix (Fin m) (Fin n) ℂ) :
    adj C * adj B = adj (C*B) := by
  rw [adj,adj,adj,conjTranspose_mul,transpose_mul]

theorem adj_vec (C : Matrix (Fin m) (Fin n) ℂ) (x : Column n) :
    adj C *ᵥ star x=star (C *ᵥ x) := by
  funext i
  simp [adj,Matrix.mulVec,dotProduct,star_sum]

theorem filter_tile (C : Matrix (Fin m) (Fin n) ℂ) (R : State 2 n) (i j : Fin 2) :
    tile (filterBy C R) i j=C*tile R i j*Cᴴ := by
  ext s t : 2
  simp [tile,filterBy,tensor,Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type,
    Matrix.one_apply,ite_mul,mul_ite,apply_ite (star : ℂ → ℂ)]

theorem filter_pt (C : Matrix (Fin m) (Fin n) ℂ) (R : State 2 n) :
    partialTranspose (filterBy C R) = filterBy (adj C) (partialTranspose R) := by
  ext ⟨i,s⟩ ⟨j,t⟩ : 2
  change tile (filterBy C R) i j t s = tile (filterBy (adj C) (partialTranspose R)) i j s t
  rw [filter_tile,filter_tile]
  change ((C*tile R i j*Cᴴ)ᵀ) s t = (adj C*(tile R i j)ᵀ*(adj C)ᴴ) s t
  rw [transpose_mul,transpose_mul,← Matrix.mul_assoc]
  have he : (adj C)ᴴ=Cᵀ := by ext a b : 2; simp [adj]
  rw [he]
  rfl

theorem filter_rank (C : Matrix (Fin m) (Fin n) ℂ) (R : State 2 n) :
    (filterBy C R).rank ≤ R.rank :=
  (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem restore {B : Matrix (Fin m) (Fin n) ℂ} {C : Matrix (Fin n) (Fin m) ℂ}
    {R : State 2 n} (hr : R.IsHermitian) (h : tensor C * tensor B * R=R) :
    filterBy C (filterBy B R)=R := by
  rw [filterBy,filterBy,← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.mul_assoc,← conjTranspose_mul]
  have he : R*(tensor C*tensor B)ᴴ = R := by
    have hh := congrArg conjTranspose h
    rw [conjTranspose_mul,hr.eq] at hh
    exact hh
  exact he

theorem lift_image {B : Matrix (Fin m) (Fin n) ℂ} {C : Matrix (Fin n) (Fin m) ℂ}
    {R : State 2 n} (h : tensor C * tensor B * R=R)
    {a : Fin 2 → ℂ} {z : Column m} (hp : Pair.prod a z ∈ LinearMap.range (filterBy B R).mulVecLin) :
    Pair.prod a (C *ᵥ z) ∈ LinearMap.range R.mulVecLin := by
  obtain ⟨v,hv⟩ := hp
  refine ⟨(tensor B)ᴴ *ᵥ v,?_⟩
  change filterBy B R *ᵥ v = _ at hv
  change R *ᵥ _=_
  rw [← tensor_apply,← hv,filterBy,mulVec_mulVec,mulVec_mulVec,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,h]

theorem lift_shared {B : Matrix (Fin m) (Fin n) ℂ} {C : Matrix (Fin n) (Fin m) ℂ}
    {R : State 2 n} (hi : B*C=1) (h : tensor C * tensor B * R=R)
    (h' : tensor (adj C)*tensor (adj B)*partialTranspose R=partialTranspose R)
    (hs : Shared (filterBy B R)) : Shared R := by
  obtain ⟨a,z,ha,hz,hp,hq⟩ := hs
  have hc : C *ᵥ z ≠ 0 := by
    intro he
    have hh := congrArg (fun y => B *ᵥ y) he
    rw [mulVec_mulVec,hi,one_mulVec,mulVec_zero] at hh
    exact hz hh
  rw [filter_pt] at hq
  refine ⟨a,_,ha,hc,lift_image h hp,?_⟩
  rw [← adj_vec]
  exact lift_image h' hq

end NormalStep
end OpenQuantumProblem15
