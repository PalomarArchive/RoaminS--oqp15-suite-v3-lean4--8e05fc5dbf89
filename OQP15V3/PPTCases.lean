module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.PPTBlockKernel

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace PPTStep
open PurityContact OddSphere

def MissingColumn (R : State 2 3) : Prop :=
  ∃ b : Qtrit, b ≠ 0 ∧ ∀ u : Qbit, R *ᵥ Pair.prod u b = 0

def ProductFree (R : State 2 3) : Prop :=
  ∀ (a : Qbit) (b : Qtrit), a ≠ 0 → b ≠ 0 → R *ᵥ Pair.prod a b ≠ 0

theorem flip_free {R : State 2 3} (hr : R.PosSemidef) (hf : ProductFree R) :
    ProductFree (partialTranspose R) := by
  intro a b ha hb hk
  exact hf a (star b) ha (star_ne_zero.mpr hb)
    (transfer (R:=partialTranspose R) (show IsPPT (partialTranspose R) from hr) hk)

theorem free_rank {R : State 2 3} (hf : ProductFree R) : 4 ≤ R.rank := by
  by_contra! h
  obtain ⟨a,b,ha,hb,hk⟩ := low_kernel (R:=R) (by omega)
  exact hf a b ha hb hk

theorem split_edge {R : State 2 3} (hr : R.PosSemidef) (hs : IsPPT R) (he : ¬Shared R) :
    MissingColumn R ∨ (R.rank=4 ∧ (partialTranspose R).rank=4 ∧
      ProductFree R ∧ ProductFree (partialTranspose R)) := by
  by_cases h : ProductFree R
  · have hh := flip_free hr h
    have hu : R.rank+(partialTranspose R).rank ≤ 8 :=
      Nat.le_of_lt_succ (lt_of_not_ge (he ∘ shared_large))
    have h1 := free_rank h
    have h2 := free_rank hh
    exact .inr ⟨by omega,by omega,h,hh⟩
  · unfold ProductFree at h
    push Not at h
    obtain ⟨a,b,ha,hb,hk⟩ := h
    exact .inl ⟨b,hb,entire_kernel hr hs hk ha he⟩

theorem ppt_two_three_of_cases
    (small : ∀ B : State 2 3, B.PosSemidef → IsPPT B → B ≠ 0 → MissingColumn B → Shared B)
    (four : ∀ B : State 2 3, B.PosSemidef → IsPPT B → B.rank=4 →
      (partialTranspose B).rank=4 → ProductFree B → ProductFree (partialTranspose B) → Shared B)
    (R : State 2 3) (hr : IsDensityMatrix R) (hs : IsPPT R) : IsSeparable R := by
  by_contra hn
  obtain ⟨B,W,hB,hP,_,hneg,he⟩ := edge_of_entangled (by decide) (by decide) hr hs hn
  have hb : B ≠ 0 := by intro hz; rw [hz,mul_zero,trace_zero,Complex.zero_re] at hneg; exact (lt_irrefl _) hneg
  rcases split_edge hB hP he with h|⟨h₁,h₂,h₃,h₄⟩
  · exact he (small B hB hP hb h)
  · exact he (four B hB hP h₁ h₂ h₃ h₄)

end PPTStep
end OpenQuantumProblem15
