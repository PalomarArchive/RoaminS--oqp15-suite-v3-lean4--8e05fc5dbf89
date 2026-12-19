module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.NormalWhite

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace NormalStep
open PurityContact PPTStep Module
abbrev Two := Fin 2 × Fin 2 → ℂ

theorem two_product {P : Submodule ℂ Two} (hp : 2 ≤ finrank ℂ P) :
    ∃ (a b : Column 2), a ≠ 0 ∧ b ≠ 0 ∧ Pair.prod a b ∈ P := by
  let L (i : Fin 2) : P →ₗ[ℂ] Column 2 :=
    { toFun := fun v j => v.val (i,j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  by_cases h : Function.Injective (L 0)
  · have hs : Function.Surjective (L 0) := by
      apply LinearMap.range_eq_top.mp
      apply Submodule.eq_top_of_finrank_eq
      apply le_antisymm (Submodule.finrank_le _)
      rw [LinearMap.finrank_range_of_inj h]
      simpa [Column] using hp
    let E := LinearEquiv.ofBijective (L 0) ⟨h,hs⟩
    let T := (L 1).comp E.symm.toLinearMap
    obtain ⟨t,ht⟩ := Module.End.exists_eigenvalue T
    obtain ⟨z,hz⟩ := ht.exists_hasEigenvector
    have hu : L 0 (E.symm z)=z := E.apply_symm_apply _
    have hv : L 1 (E.symm z)=t • z := hz.apply_eq_smul
    refine ⟨![1,t],z,fun hh => by simpa using congrFun hh 0,hz.2,?_⟩
    have he : Pair.prod ![1,t] z=(E.symm z).val := by
      funext ⟨i,j⟩
      fin_cases i
      · simpa [Pair.prod,L] using congrFun hu.symm j
      · simpa [Pair.prod,L] using congrFun hv.symm j
    rw [he]
    exact (E.symm z).property
  · unfold Function.Injective at h
    push Not at h
    obtain ⟨v₁,v₂,heq,hne⟩ := h
    let v := v₁-v₂
    have hv : L 0 v=0 := by rw [show v=v₁-v₂ by rfl,map_sub,heq,sub_self]
    have hn : v ≠ 0 := sub_ne_zero.mpr hne
    have he : Pair.prod ![0,1] (L 1 v)=v.val := by
      funext ⟨i,j⟩
      fin_cases i
      · simpa [Pair.prod,L] using congrFun (show L 0 v=0 from hv).symm j
      · simp [Pair.prod,L]
    refine ⟨![0,1],L 1 v,fun hh => by simpa using congrFun hh 1,?_,by rw [he]; exact v.property⟩
    intro hz
    rw [hz] at he
    exact hn (Subtype.ext (by rw [← he]; funext k; simp [Pair.prod]))

theorem two_rank {R : State 2 2} (hf : Free R) : 3 ≤ R.rank := by
  by_contra! h
  have he := R.mulVecLin.finrank_range_add_finrank_ker
  have hd : finrank ℂ (Fin 2 × Fin 2 → ℂ) = 4 := by simp
  unfold Matrix.rank at h
  have hu : 2 ≤ finrank ℂ R.mulVecLin.ker := by omega
  obtain ⟨a,b,ha,hb,hk⟩ := two_product hu
  exact hf a b ha hb hk

theorem two_full {R : State 2 2} (h : 4 ≤ R.rank) (h' : 3 ≤ (partialTranspose R).rank) :
    Shared R := by
  have ht : LinearMap.range R.mulVecLin=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    unfold Matrix.rank at h
    simpa using h
  have hu : 2 ≤ finrank ℂ (LinearMap.range (partialTranspose R).mulVecLin) := le_trans (by decide : 2 ≤ 3) h'
  obtain ⟨a,b,ha,hb,hk⟩ := two_product hu
  exact ⟨a,star b,ha,star_ne_zero.mpr hb,by rw [ht]; exact Submodule.mem_top,by rwa [star_star]⟩

theorem two_free {R : State 2 2} (hr : R.PosSemidef) (hs : IsPPT R) (hf : Free R) :
    Shared R := by
  have hf' : Free (partialTranspose R) := by
    intro a b ha hb hk
    exact hf a (star b) ha (star_ne_zero.mpr hb)
      (transfer (R:=partialTranspose R) (show IsPPT (partialTranspose R) from hr) hk)
  have h := two_rank hf
  have h' := two_rank hf'
  by_cases hu : 4 ≤ R.rank
  · exact two_full hu h'
  by_cases hv : 4 ≤ (partialTranspose R).rank
  · obtain ⟨a,b,ha,hb,hp,hq⟩ := two_full (R:=partialTranspose R) hv h
    exact ⟨a,star b,ha,star_ne_zero.mpr hb,hq,by rwa [star_star]⟩
  exact unfiltered hr hs hf (by decide) (by omega) (by omega)

end NormalStep
end OpenQuantumProblem15
