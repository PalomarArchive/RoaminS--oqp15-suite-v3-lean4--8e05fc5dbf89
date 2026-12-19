module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.NormalCut
public import OQP15V3.NormalOne
public import OQP15V3.NormalTwo

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace NormalStep
open PurityContact PPTStep

theorem two_shared (R : State 2 2) (hr : R.PosSemidef) (hs : IsPPT R) (hne : R ≠ 0) :
    Shared R := by
  by_cases hf : Free R
  · exact two_free hr hs hf
  unfold Free at hf
  push Not at hf
  obtain ⟨a,b,ha,hb,hk⟩ := hf
  by_contra he
  exact he (shrink (n:=1) hr hs hne hb (entire_kernel hr hs hk ha he)
    (fun D _ _ hD => one_shared D hD))

theorem small_shared (R : State 2 3) (hr : R.PosSemidef) (hs : IsPPT R) (hne : R ≠ 0)
    (hm : MissingColumn R) : Shared R := by
  obtain ⟨b,hb,hk⟩ := hm
  exact shrink (n:=2) hr hs hne hb hk two_shared

end NormalStep

theorem ppt_two_three (R : PurityContact.State 2 3) (hr : IsDensityMatrix R) (hs : IsPPT R) :
    IsSeparable R :=
  PPTStep.ppt_two_three_of_cases NormalStep.small_shared
    (fun _ h k r s f _ => NormalStep.rank_four h k r s f) R hr hs

end OpenQuantumProblem15
