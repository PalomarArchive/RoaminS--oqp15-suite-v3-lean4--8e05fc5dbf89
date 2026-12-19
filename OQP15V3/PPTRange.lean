module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.OddProduct
public import OQP15V3.PPTEdge

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace PPTStep
open OddSphere Module PurityContact

noncomputable def row (L : Bi →ₗ[ℂ] ℂ) : Bi := fun i => L (Pi.single i 1)

theorem row_eval (L : Bi →ₗ[ℂ] ℂ) (z : Bi) : row L ⬝ᵥ z = L z := by
  have he : ∑ i, z i • (Pi.single i 1 : Bi) = z := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = L (∑ i, z i • (Pi.single i 1 : Bi)) := by
      simp only [map_sum,map_smul,smul_eq_mul,row,dotProduct]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = _ := congrArg L he

theorem equations (P : Submodule ℂ Bi) :
    ∃ c : Fin (finrank ℂ (Bi ⧸ P)) → Bi, ∀ z, z ∈ P ↔ ∀ i, c i ⬝ᵥ z = 0 := by
  let B := finBasis ℂ (Bi ⧸ P)
  refine ⟨fun i => row ((B.coord i).comp P.mkQ),fun z => ?_⟩
  simp only [row_eval,LinearMap.comp_apply,Module.Basis.coord_apply]
  constructor
  · intro hz i
    rw [show P.mkQ z = 0 from (Submodule.Quotient.mk_eq_zero P).mpr hz,map_zero]
    rfl
  · intro hz
    apply (Submodule.Quotient.mk_eq_zero P).mp
    apply B.repr.injective
    ext i
    exact (hz i).trans (by rw [map_zero]; rfl)

theorem shared_large {R : State 2 3} (h : 9 ≤ R.rank+(partialTranspose R).rank) :
    Shared R := by
  classical
  let P := LinearMap.range R.mulVecLin
  let Q := LinearMap.range (partialTranspose R).mulVecLin
  let I := Fin (finrank ℂ (Bi ⧸ P))
  let J := Fin (finrank ℂ (Bi ⧸ Q))
  have hd : finrank ℂ Bi = 6 := by simp [Bi]
  have hc : Fintype.card (I ⊕ J) ≤ Fintype.card (Fin 3) := by
    simp only [I,J,Fintype.card_sum,Fintype.card_fin]
    have hp := Submodule.finrank_quotient_add_finrank P
    have hq := Submodule.finrank_quotient_add_finrank Q
    change 9 ≤ finrank ℂ P + finrank ℂ Q at h
    change finrank ℂ (Bi ⧸ P) + finrank ℂ P = finrank ℂ Bi at hp
    change finrank ℂ (Bi ⧸ Q) + finrank ℂ Q = finrank ℂ Bi at hq
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨c,hc⟩ := equations P
  obtain ⟨d,hd⟩ := equations Q
  let v : I ⊕ J → Bi := Sum.elim c (fun j => star (d j))
  let u : I ⊕ J → Bool := Sum.elim (fun _ => false) (fun _ => true)
  obtain ⟨a,b,ha,hb,h0⟩ := simultaneous (Function.extend f v 0)
    (Function.extend f u (fun _ => false))
  have he (i : I ⊕ J) : v i ⬝ᵥ Pair.prod (chooseAxis (u i) a) b = 0 := by
    simpa only [f.injective.extend_apply] using h0 (f i)
  refine ⟨a,b,ha,hb,(hc _).mpr (fun i => he (.inl i)),(hd _).mpr (fun j => ?_)⟩
  have hj : star (d j) ⬝ᵥ Pair.prod (star a) b = 0 := he (.inr j)
  have he' := congrArg star hj
  simpa [dotProduct,Pair.prod,star_sum,mul_comm,mul_left_comm,mul_assoc] using he'

theorem small_edge (R : State 2 3) (hr : IsDensityMatrix R) (hs : IsPPT R)
    (he : ¬IsSeparable R) :
    ∃ B W : State 2 3, B.PosSemidef ∧ IsPPT B ∧ IsProductPositive W ∧
      (W*B).trace.re < 0 ∧ ¬Shared B ∧ B.rank+(partialTranspose B).rank ≤ 8 := by
  obtain ⟨B,W,hB,hP,hW,hg,h⟩ := edge_of_entangled (by decide) (by decide) hr hs he
  exact ⟨B,W,hB,hP,hW,hg,h,Nat.le_of_lt_succ (lt_of_not_ge (h ∘ shared_large))⟩

end PPTStep
end OpenQuantumProblem15
