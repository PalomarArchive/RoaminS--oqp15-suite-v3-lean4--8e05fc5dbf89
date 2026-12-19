module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.NormalSchur
public import OQP15V3.NormalBalanced

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace NormalStep
open PurityContact PPTStep

variable {n : ℕ}

theorem rank_one {K : Sq n} (hk : K.PosSemidef) (hr : K.rank=1) :
    ∃ x : Column n, x ≠ 0 ∧ K=dyad x := by
  classical
  obtain ⟨U,k,hU,he⟩ := GurvitsBarnum.Contr.exists_cdiag_of_isHermitian hk.isHermitian
  let D := diagonal (fun i => (k i : ℂ))
  have hu : U ∈ Matrix.unitaryGroup _ ℂ := mem_unitaryGroup_iff'.mpr hU
  change K=U*D*star U at he
  have he' : star U*K*U=D := by
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,mem_unitaryGroup_iff'.mp hu,one_mul,
      Matrix.mul_assoc,mem_unitaryGroup_iff'.mp hu,mul_one]
  have hD : D.PosSemidef := by
    rw [← he']
    exact hk.conjTranspose_mul_mul_same U
  have hp (i) : 0 ≤ k i := by
    simpa [D] using (Complex.nonneg_iff.mp (hD.diag_nonneg (i:=i))).1
  have hd : D.rank=K.rank := by
    apply le_antisymm
    · rw [← he']
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    · rw [he]
      exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  let A := Finset.univ.filter fun i => (k i : ℂ) ≠ 0
  have hA : A.card=1 := by
    rw [hr] at hd
    unfold D at hd
    rw [rank_diagonal] at hd
    simpa only [A,Fintype.card_subtype] using hd
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hA
  have h0 (j) (hj : j ≠ i) : k j=0 := by
    by_contra hn
    have hmem : j ∈ A := by simp [A,hn]
    simp [hi,hj] at hmem
  let v : Column n := Pi.single i ((Real.sqrt (k i):ℝ):ℂ)
  have heq : D=dyad v := by
    ext j l : 2
    have hh : ((Real.sqrt (k i):ℝ):ℂ)*((Real.sqrt (k i):ℝ):ℂ)=(k i:ℂ) := by
      rw [← sq,← Complex.ofReal_pow,Real.sq_sqrt (hp i)]
    by_cases hj : j=i
    · subst j
      by_cases hl : l=i
      · subst l
        simp [D,dyad,v,vecMulVec_apply,hh]
      · simp [D,dyad,v,vecMulVec_apply,hl,Ne.symm hl]
    · simp [D,dyad,v,vecMulVec_apply,hj,h0 j hj,diagonal_apply]
  have hK : K=dyad (U *ᵥ v) := by
    rw [he,heq,dyad,dyad,mul_vecMulVec,vecMulVec_mul,star_mulVec]
    rfl
  refine ⟨_,?_,hK⟩
  intro hz
  have hzero : K=0 := by rw [hK,hz]; ext j l : 2; simp [dyad,vecMulVec_apply]
  simp [hzero] at hr

theorem standard_rank {R : State 2 n} (h : Standard R) (hr : R.PosSemidef) (hk : R.rank=n+1) :
    ∃ x : Column n, x ≠ 0 ∧ Balanced R (tile R 0 1) x := by
  obtain ⟨x,hx,he⟩ := rank_one (residual_psd h hr) (schur_rank h hk)
  exact ⟨x,hx,by rw [← he,schur]; abel,rfl,h.2,h.1⟩

theorem standard_shared {R : State 2 n} (hn : n ≤ 3) (hr : R.PosSemidef)
    (hs : IsPPT R) (hD : tile R 1 1=1) (hk : R.rank=n+1) (hk' : (partialTranspose R).rank=n+1) :
    Shared R := by
  have ht : Standard R := ⟨hD,by ext i j : 2; exact (hr.isHermitian.apply _ _).symm⟩
  have hu : Standard (flipFirst R) := by
    constructor
    · exact hD
    · ext i j : 2
      exact (hr.isHermitian.apply _ _).symm
  obtain ⟨x,hx,hx'⟩ := standard_rank ht hr hk
  obtain ⟨y,hy,hy'⟩ := standard_rank hu hs.transpose (by rw [flipFirst,rank_transpose,hk'])
  rw [show tile (flipFirst R) 0 1 = (tile R 0 1)ᴴ from ht.2] at hy'
  exact shared_balanced hr.isHermitian hn hx hy hx' hy'

end NormalStep
end OpenQuantumProblem15
