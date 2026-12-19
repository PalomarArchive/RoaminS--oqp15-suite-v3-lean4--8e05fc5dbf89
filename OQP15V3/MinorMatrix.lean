module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Determinant
public import OQP15V3.Resample
public import OQP15V3.ClassBase
public import OQP15V3.Blocks

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Spill
open Blocks (Sq)
open Radial Design PurityContact Compress
variable {n m : ℕ}

noncomputable def K (M : Sq m) (b : Fin m) : Sq m :=
  fun i j => M b b*M i j - M i b*M b j

theorem k_eval (M : Sq m) (b : Fin m) (u : Fin m → ℂ) :
    br (K M b) u u = delta M b u := by
  rw [delta,axis_br]
  have h1 : br M (axis b) u = ∑ j, M b j*u j := by
    simp [br,axis,Pi.single_apply,dotProduct,mulVec,apply_ite (star : ℂ → ℂ)]
  have h2 : br M u (axis b) = ∑ i, star (u i)*M i b := by
    simp [br,axis,Pi.single_apply,dotProduct,mulVec,mul_ite]
  rw [h1,h2,mul_comm (∑ j, M b j*u j)]
  rw [Finset.sum_mul]
  simp only [br,K,dotProduct,mulVec,Pi.star_apply,Finset.mul_sum,sub_mul,
    mul_sub,Finset.sum_sub_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring


theorem k_pos {M : Sq m} (hm : M.PosSemidef) (b : Fin m) : (K M b).PosSemidef := by
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j : 2
    rw [conjTranspose_apply]
    simp only [K,star_sub,star_mul,hm.isHermitian.apply]
    ring
  intro u
  change 0 ≤ br (K M b) u u
  rw [k_eval]
  exact positive hm _ _

noncomputable def cut (M : Sq m) (b : Fin m) : Sq m :=
  fun i j => if i=b then 0 else if j=b then 0 else M i j

theorem cut_eval (M : Sq m) (b : Fin m) (u : Fin m → ℂ) :
    br (cut M b) u u = br M (dropAt b u) (dropAt b u) := by
  simp only [br,dotProduct,mulVec,Pi.star_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : i=b <;> by_cases hj : j=b <;> simp [cut,dropAt,hi,hj]

theorem cut_k (M : Sq m) (b : Fin m) : cut (K M b) b = K M b := by
  ext i j : 2
  by_cases hi : i=b <;> by_cases hj : j=b <;> simp [cut,K,hi,hj,mul_comm]

end OpenQuantumProblem15.Spill
