module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.RankTwoBase

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace PPTStep
open PurityContact _root_.OpenQuantumProblem15.Maximal
variable {n m : ℕ} {R : State n m} {v p : Vec n m}

noncomputable def remove (R : State n m) (p : Vec n m) (t : ℝ) :=
  t • R - proj p

theorem positive_cost (hr : R.PosSemidef) (hp : R *ᵥ v ≠ 0) : 0 < (form R v).re := by
  have hh := Complex.nonneg_iff.mp (hr.dotProduct_mulVec_nonneg v)
  exact lt_of_le_of_ne hh.1 (fun h => hp (hr.dotProduct_mulVec_zero_iff.mp
    (Complex.ext h.symm hh.2.symm)))

theorem killed (hr : R.PosSemidef) (v : Vec n m) :
    remove R (R *ᵥ v) (form R v).re *ᵥ v = 0 := by
  obtain ⟨ha,hb⟩ := form_real hr.isHermitian v
  rw [remove,proj,sub_mulVec,smul_mulVec,dyad_vec,ha,hb,Complex.ofReal_re,← Complex.coe_smul,sub_self]

theorem remove_psd (hr : R.PosSemidef) (hp : R *ᵥ v ≠ 0) :
    (remove R (R *ᵥ v) (form R v).re).PosSemidef := by
  let t := (form R v).re
  let q := R *ᵥ v
  let C := remove R q t
  let D : State n m := t • 1 - vecMulVec v (star q)
  have hc : C.IsHermitian := (hr.isHermitian.smul
    (show IsSelfAdjoint t from star_trivial _)).sub (proj_hermitian q)
  have hrD : R * D = C := by
    rw [show D = t • 1 - vecMulVec v (star q) by rfl,mul_sub,Matrix.mul_smul,mul_one,
      mul_vecMulVec]
    rfl
  have hcv : C *ᵥ v = 0 := killed hr v
  have hz : C * vecMulVec v (star q) = 0 := by
    rw [mul_vecMulVec,hcv]
    ext i j : 2
    simp
  have hd : Dᴴ*C = t • C := by
    have hh := congrArg conjTranspose hz
    rw [conjTranspose_mul,hc.eq,conjTranspose_zero] at hh
    rw [show D = t • 1 - vecMulVec v (star q) by rfl,conjTranspose_sub,
      conjTranspose_smul,star_trivial,conjTranspose_one,sub_mul,hh,sub_zero,
      Matrix.smul_mul,one_mul]
  have h := hr.conjTranspose_mul_mul_same D
  rw [Matrix.mul_assoc,hrD,hd] at h
  have ht : 0 < t := positive_cost hr hp
  have hh := h.smul (inv_nonneg.mpr ht.le)
  rw [inv_smul_smul₀ ht.ne'] at hh
  exact hh

theorem remove_larger (hr : R.PosSemidef) (hp : R *ᵥ v ≠ 0)
    {t : ℝ} (ht : (form R v).re ≤ t) : (remove R (R *ᵥ v) t).PosSemidef := by
  have h := (hr.smul (sub_nonneg.mpr ht)).add (remove_psd hr hp)
  rw [remove,sub_smul,← add_sub_assoc,sub_add_cancel] at h
  exact h

theorem kernel_in (hr : R.IsHermitian) (v : Vec n m) (t : ℝ) :
    R.mulVecLin.ker ≤ (remove R (R *ᵥ v) t).mulVecLin.ker := by
  intro z hz
  change R *ᵥ z = 0 at hz
  change remove R (R *ᵥ v) t *ᵥ z = 0
  rw [remove,proj,sub_mulVec,smul_mulVec,dyad_vec,star_mulVec,hr.eq,← dotProduct_mulVec,
    hz,dotProduct_zero,zero_smul,smul_zero,sub_zero]

theorem rank_le (hr : R.IsHermitian) (v : Vec n m) (t : ℝ) :
    (remove R (R *ᵥ v) t).rank ≤ R.rank := by
  have h := Submodule.finrank_mono (kernel_in hr v t)
  have h1 := R.mulVecLin.finrank_range_add_finrank_ker
  have h2 := (remove R (R *ᵥ v) t).mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega

theorem rank_lt (hr : R.PosSemidef) (hp : R *ᵥ v ≠ 0) :
    (remove R (R *ᵥ v) (form R v).re).rank < R.rank := by
  have hi := kernel_in hr.isHermitian v (form R v).re
  have hj : ¬ (remove R (R *ᵥ v) (form R v).re).mulVecLin.ker ≤ R.mulVecLin.ker := by
    intro he
    exact hp (he (show v ∈ (remove R (R *ᵥ v) (form R v).re).mulVecLin.ker from killed hr v))
  have h := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hi hj)
  have h1 := R.mulVecLin.finrank_range_add_finrank_ker
  have h2 := (remove R (R *ᵥ v) (form R v).re).mulVecLin.finrank_range_add_finrank_ker
  unfold Matrix.rank
  omega

end PPTStep
end OpenQuantumProblem15
