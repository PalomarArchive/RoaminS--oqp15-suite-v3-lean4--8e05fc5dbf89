module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.NormalTile

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace NormalStep
open PurityContact Module

variable {n : ℕ} {R : State 2 n}

def Standard (R : State 2 n) : Prop :=
  tile R 1 1=1 ∧ tile R 1 0=(tile R 0 1)ᴴ

noncomputable def schur (R : State 2 n) :=
  tile R 0 0-tile R 0 1*(tile R 0 1)ᴴ

theorem join_rows (u : Fin 2 × Fin n → ℂ) :
    pair (fun j => u (0,j)) (fun j => u (1,j)) = u := by
  funext ⟨i,j⟩
  fin_cases i <;> simp [pair]

theorem residual_action (h : Standard R) (u : Column n) :
    R *ᵥ pair u (-((tile R 0 1)ᴴ *ᵥ u)) = pair (schur R *ᵥ u) 0 := by
  funext ⟨i,j⟩
  rw [action]
  fin_cases i
  · have hh : tile R 0 0 *ᵥ u + tile R 0 1 *ᵥ -((tile R 0 1)ᴴ *ᵥ u) =
        schur R *ᵥ u := by rw [schur,sub_mulVec,Matrix.mulVec_neg,mulVec_mulVec,sub_eq_add_neg]
    exact congrFun hh j
  · have hh : tile R 1 0 *ᵥ u + tile R 1 1 *ᵥ -((tile R 0 1)ᴴ *ᵥ u) = 0 := by
      rw [h.1,h.2,one_mulVec,add_neg_cancel]
    exact congrFun hh j

theorem residual_psd (h : Standard R) (hr : R.PosSemidef) : (schur R).PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · have hh : (tile R 0 0).IsHermitian := by
      ext i j : 2
      exact hr.isHermitian.apply _ _
    exact hh.sub (posSemidef_self_mul_conjTranspose _).isHermitian
  · intro u
    have hg := hr.dotProduct_mulVec_nonneg (pair u (-((tile R 0 1)ᴴ *ᵥ u)))
    rw [residual_action h] at hg
    simpa [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,pair] using hg

theorem kernel_rows (h : Standard R) (v : R.mulVecLin.ker) :
    v.val=pair (fun i => v.val (0,i)) (-((tile R 0 1)ᴴ *ᵥ fun i => v.val (0,i))) := by
  have hh : R *ᵥ v.val = 0 := v.property
  have he : (fun i => v.val (1,i)) = -((tile R 0 1)ᴴ *ᵥ fun i => v.val (0,i)) := by
    apply eq_neg_of_add_eq_zero_right
    funext j
    rw [← join_rows v.val] at hh
    have hg := congrFun hh (1,j)
    rw [action,h.1,h.2,one_mulVec] at hg
    exact hg
  rw [← he,join_rows]

theorem schur_rank (h : Standard R) (hk : R.rank=n+1) : (schur R).rank=1 := by
  let L : R.mulVecLin.ker →ₗ[ℂ] (schur R).mulVecLin.ker :=
    { toFun := fun v => ⟨fun i => v.val (0,i),by
        have hh : R *ᵥ v.val=0 := v.property
        rw [kernel_rows h v,residual_action h] at hh
        funext i
        exact congrFun hh (0,i)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hb : Function.Bijective L := by
    constructor
    · intro v w he
      have hh : (fun i => v.val (0,i)) = fun i => w.val (0,i) := congrArg Subtype.val he
      apply Subtype.ext
      rw [kernel_rows h v,kernel_rows h w,hh]
    · intro w
      refine ⟨⟨pair w.val (-((tile R 0 1)ᴴ *ᵥ w.val)),?_⟩,Subtype.ext rfl⟩
      change R *ᵥ _=0
      rw [residual_action h,show schur R *ᵥ w.val=0 from w.property]
      funext i
      simp [pair]
  have hd := (LinearEquiv.ofBijective L hb).finrank_eq
  have h1 := R.mulVecLin.finrank_range_add_finrank_ker
  have h2 := (schur R).mulVecLin.finrank_range_add_finrank_ker
  change R.rank+finrank ℂ R.mulVecLin.ker=finrank ℂ (Fin 2 × Fin n → ℂ) at h1
  change (schur R).rank+finrank ℂ (schur R).mulVecLin.ker=finrank ℂ (Fin n → ℂ) at h2
  rw [finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h1
  rw [finrank_pi,Fintype.card_fin] at h2
  omega

end NormalStep
end OpenQuantumProblem15
