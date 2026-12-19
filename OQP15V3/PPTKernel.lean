module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.PPTRange

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace PPTStep
open PurityContact OddSphere Module

theorem product_in {P : Submodule ℂ Bi} (hp : 3 ≤ finrank ℂ P) :
    ∃ (a : Qbit) (b : Qtrit), a ≠ 0 ∧ b ≠ 0 ∧ Pair.prod a b ∈ P := by
  classical
  have hd : finrank ℂ Bi = 6 := by simp [Bi]
  have hc : Fintype.card (Fin (finrank ℂ (Bi ⧸ P))) ≤ Fintype.card (Fin 3) := by
    simp only [Fintype.card_fin]
    have h := Submodule.finrank_quotient_add_finrank P
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨c,hc⟩ := equations P
  obtain ⟨a,b,ha,hb,h0⟩ := simultaneous (Function.extend f c 0) (fun _ => false)
  refine ⟨a,b,ha,hb,(hc _).mpr (fun i => ?_)⟩
  simpa only [f.injective.extend_apply,chooseAxis,Bool.false_eq_true,ite_false] using h0 (f i)

theorem low_kernel {R : State 2 3} (hr : R.rank ≤ 3) :
    ∃ (a : Qbit) (b : Qtrit), a ≠ 0 ∧ b ≠ 0 ∧ R *ᵥ Pair.prod a b = 0 := by
  apply product_in (P:=R.mulVecLin.ker)
  have he := R.mulVecLin.finrank_range_add_finrank_ker
  have hd : finrank ℂ (Fin 2 × Fin 3 → ℂ) = 6 := by simp
  unfold Matrix.rank at hr
  have hu : 3 ≤ finrank ℂ R.mulVecLin.ker := by omega
  exact hu

theorem transfer {m : ℕ} {R : State 2 m} (hs : IsPPT R) {a : Qbit} {b : Fin m → ℂ}
    (hk : R *ᵥ Pair.prod a b = 0) :
    partialTranspose R *ᵥ Pair.prod a (star b) = 0 := by
  apply hs.dotProduct_mulVec_zero_iff.mp
  rw [pt_product,star_star,hk,dotProduct_zero]

theorem low_pair {R : State 2 3} (hr : R.rank ≤ 3) (hs : IsPPT R) :
    ∃ (a : Qbit) (b : Qtrit), a ≠ 0 ∧ b ≠ 0 ∧ R *ᵥ Pair.prod a b = 0 ∧
      partialTranspose R *ᵥ Pair.prod a (star b) = 0 := by
  obtain ⟨a,b,ha,hb,hk⟩ := low_kernel hr
  exact ⟨a,b,ha,hb,hk,transfer hs hk⟩

end PPTStep
end OpenQuantumProblem15
