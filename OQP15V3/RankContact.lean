module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.CompressRank

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ}

noncomputable def L (W : State n m) (a : Fin n → ℂ) (b : Fin m → ℂ)
    (x : Fin n → ℂ) (y : Fin m → ℂ) :=
  star (Pair.prod a b) ⬝ᵥ W.mulVec (Pair.prod x y)

theorem adj {W : State n m} (hh : W.IsHermitian) (a b x y) :
    star (L W a b x y) = L W x y a b := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Finset.mul_sum,star_sum,star_mul,star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hh.apply]
  ring

theorem rev_L (W : State n m) (a b x y) : L (rev W) b a y x = L W a b x y := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Finset.mul_sum,rev,Pair.prod]
  apply Fintype.sum_equiv (Equiv.prodComm _ _)
  intro i
  apply Fintype.sum_equiv (Equiv.prodComm _ _)
  intro j
  simp [mul_comm]

theorem same (W : State n m) (x b y) :
    L W x b x y = star b ⬝ᵥ eval W x *ᵥ y := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Finset.mul_sum,Finset.sum_mul,eval,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,piece,Fintype.sum_prod_type,Pair.prod,star_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem cross {A : Matrix (Fin m) (Fin m) ℂ} (ha : A.rank ≤ 1) (b y : Fin m → ℂ) :
    (star b ⬝ᵥ A *ᵥ b) * (star y ⬝ᵥ A *ᵥ y) =
      (star b ⬝ᵥ A *ᵥ y) * (star y ⬝ᵥ A *ᵥ b) := by
  change Module.finrank ℂ (LinearMap.range A.mulVecLin) ≤ 1 at ha
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp ha
  have aux (z : Fin m → ℂ) : ∃ c : ℂ, c • v.val = A *ᵥ z := by
    obtain ⟨c,hc⟩ := hv ⟨A.mulVecLin z,z,rfl⟩
    exact ⟨c,congrArg Subtype.val hc⟩
  obtain ⟨c,hc⟩ := aux b
  obtain ⟨d,hd⟩ := aux y
  rw [← hc,← hd]
  simp only [dotProduct_smul,smul_eq_mul]
  ring

open GurvitsBarnum.Contr in
theorem gram {W : State n m} (hw : IsProductPositive W) (ht : W.trace = 1)
    (he : (W*W).trace.re = 1) (x b y) :
    L W x b x b * L W x y x y = L W x b x y * star (L W x b x y) := by
  rw [adj hw.1,same,same,same,same]
  by_cases hx : x = 0
  · simp [hx,eval]
  have hv : vn x ≠ 0 := by
    unfold vn
    simpa using hx
  let c : ℂ := (vn x : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hv)
  have hn : star (c • x) ⬝ᵥ (c • x) = 1 := by
    rw [star_dot_self_eq,vn_smul]
    simp [c,Real.norm_of_nonneg (vn_nonneg x),hv]
  have h := cross (equality_rank hw ht he _ hn) b y
  have eh : eval W (c • x) = (star c * c) • eval W x := by
    simp only [eval,Pi.smul_apply,smul_eq_mul,star_mul,Finset.smul_sum,smul_smul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      congr 1
      ring
  rw [eh] at h
  simp only [smul_mulVec,dotProduct_smul,smul_eq_mul] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (star_ne_zero.mpr hc) hc))
  linear_combination h

theorem gram' {W : State n m} (hw : IsProductPositive W) (ht : W.trace = 1)
    (he : (W*W).trace.re = 1) (b a x) :
    L W a b a b * L W x b x b = L W a b x b * star (L W a b x b) := by
  have ht' : (rev W).trace = W.trace :=
    (Equiv.prodComm _ _).sum_comp (fun i => W i i)
  have he' : (rev W*rev W).trace = (W*W).trace := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,rev]
    apply Fintype.sum_equiv (Equiv.prodComm _ _)
    intro i
    exact (Equiv.prodComm _ _).sum_comp (fun j => W i.swap j * W j i.swap)
  simpa only [rev_L] using gram (rev_bp hw) (ht'.trans ht) (by rwa [he']) b a x

end Compress
end OpenQuantumProblem15
