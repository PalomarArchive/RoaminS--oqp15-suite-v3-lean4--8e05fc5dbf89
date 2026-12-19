module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.PPTSubtraction

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace PPTStep
open PurityContact _root_.OpenQuantumProblem15.Maximal
variable {n m : ℕ} {R W : State n m}

def Shared (R : State n m) : Prop :=
  ∃ (a : Fin n → ℂ) (b : Fin m → ℂ), a ≠ 0 ∧ b ≠ 0 ∧
    Pair.prod a b ∈ LinearMap.range R.mulVecLin ∧
    Pair.prod a (star b) ∈ LinearMap.range (partialTranspose R).mulVecLin

theorem product_ne {a : Fin n → ℂ} {b : Fin m → ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Pair.prod a b ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hb
  exact Function.ne_iff.mpr ⟨(i,j),mul_ne_zero hi hj⟩

theorem pt_remove (R : State n m) (a : Fin n → ℂ) (b : Fin m → ℂ) (t : ℝ) :
    partialTranspose (remove R (Pair.prod a b) t) =
      remove (partialTranspose R) (Pair.prod a (star b)) t := by
  ext ⟨i,j⟩ ⟨k,l⟩ : 2
  simp only [remove,partialTranspose,proj,Matrix.sub_apply,Matrix.smul_apply,
    vecMulVec_apply,Pair.prod,Pi.star_apply,star_mul,star_star]
  ring

theorem reduce (hr : R.PosSemidef) (hs : IsPPT R) (hp : Shared R)
    (hw : IsProductPositive W) (hd : (W*R).trace.re < 0) :
    ∃ B : State n m, B.PosSemidef ∧ IsPPT B ∧ (W*B).trace.re < 0 ∧
      B.rank+(partialTranspose B).rank < R.rank+(partialTranspose R).rank := by
  obtain ⟨a,b,ha,hb,⟨v,hv⟩,⟨w,hw'⟩⟩ := hp
  change R *ᵥ v = Pair.prod a b at hv
  change partialTranspose R *ᵥ w = Pair.prod a (star b) at hw'
  have hn : R *ᵥ v ≠ 0 := by rw [hv]; exact product_ne ha hb
  have hn' : partialTranspose R *ᵥ w ≠ 0 := by
    rw [hw']
    exact product_ne ha (by simpa using hb)
  let t := max (form R v).re (form (partialTranspose R) w).re
  have ht := (positive_cost hr hn).trans_le (le_max_left _ (form (partialTranspose R) w).re)
  refine ⟨remove R (Pair.prod a b) t,?_,?_,?_,?_⟩
  · rw [← hv]
    exact remove_larger hr hn (le_max_left _ _)
  · rw [IsPPT,pt_remove,← hw']
    exact remove_larger hs hn' (le_max_right _ _)
  · rw [remove,Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,Complex.sub_re,
      Complex.real_smul,Complex.re_ofReal_mul,proj,mul_vecMulVec,trace_vecMulVec,
      dotProduct_comm]
    exact sub_neg.mpr ((mul_neg_of_pos_of_neg ht hd).trans_le (hw.2 a b))
  · rw [pt_remove,← hv,← hw']
    have h1 := rank_le hr.isHermitian v t
    have h2 := rank_le (show (partialTranspose R).PosSemidef from hs).isHermitian w t
    rcases max_choice (form R v).re (form (partialTranspose R) w).re with ht'|ht'
    · change t = _ at ht'
      rw [ht'] at h2 ⊢
      exact Nat.add_lt_add_of_lt_of_le (rank_lt hr hn) h2
    · change t = _ at ht'
      rw [ht'] at h1 ⊢
      exact Nat.add_lt_add_of_le_of_lt h1 (rank_lt hs hn')

theorem edge_of_entangled (hn : 0 < n) (hm : 0 < m)
    (hr : IsDensityMatrix R) (hs : IsPPT R) (he : ¬IsSeparable R) :
    ∃ B W : State n m, B.PosSemidef ∧ IsPPT B ∧ IsProductPositive W ∧
      (W*B).trace.re < 0 ∧ ¬Shared B := by
  classical
  obtain ⟨V,hv,_,hd⟩ := separate hn hm hr he
  let P (k : ℕ) := ∃ B : State n m, B.PosSemidef ∧ IsPPT B ∧ (V*B).trace.re < 0 ∧
    B.rank+(partialTranspose B).rank=k
  have hex : ∃ k, P k := ⟨_,R,hr.1,hs,hd,rfl⟩
  obtain ⟨B,hB,hP,hg,hk⟩ := Nat.find_spec hex
  refine ⟨B,V,hB,hP,hv,hg,fun h => ?_⟩
  obtain ⟨D,hD,hD',hd',hlt⟩ := reduce hB hP h hv hg
  rw [hk] at hlt
  exact (Nat.find_min hex hlt) ⟨D,hD,hD',hd',rfl⟩

end PPTStep
end OpenQuantumProblem15
