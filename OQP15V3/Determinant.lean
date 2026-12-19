module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.FourierCost
public import OQP15V3.ClassBase
public import OQP15V3.Blocks

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Spill
open Blocks (Sq)
open Radial Design PurityContact Compress
variable {n m : ℕ}

noncomputable def axis (i : Fin m) : Fin m → ℂ := Pi.single i 1

noncomputable def br (M : Sq m) (u v : Fin m → ℂ) := star u ⬝ᵥ M *ᵥ v
noncomputable def delta (M : Sq m) (b : Fin m) (u : Fin m → ℂ) :=
  br M (axis b) (axis b)*br M u u - br M (axis b) u * br M u (axis b)

theorem axis_br (A : Sq m) (i j : Fin m) : br A (axis i) (axis j) = A i j := by
  simp [br,axis,dotProduct,mulVec,Pi.single_apply,ite_mul,mul_ite,
    apply_ite (star : ℂ → ℂ)]

theorem positive {M : Sq m} (h : M.PosSemidef) (b : Fin m) (u : Fin m → ℂ) :
    0 ≤ delta M b u := by
  let B : Matrix (Fin m) (Fin 2) ℂ := fun i j => ![axis b i,u i] j
  have ht := (h.conjTranspose_mul_mul_same B).det_nonneg
  rw [Matrix.det_fin_two] at ht
  have he (i j) : (Bᴴ*M*B) i j = br M (fun k => B k i) (fun k => B k j) := by
    rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply,conjTranspose_apply,br,mulVec,dotProduct,Pi.star_apply]
  simp only [he] at ht
  exact ht

noncomputable def block (W : State n m) (u v : Fin m → ℂ) : Sq n :=
  fun i j => br (piece W i j) u v

theorem block_eval (W : State n m) (y : Fin n → ℂ) (u v : Fin m → ℂ) :
    br (Compress.eval W y) u v = br (block W u v) y y := by
  simp only [br,Compress.eval,Matrix.sum_mulVec,dotProduct_sum,smul_mulVec,
    dotProduct_smul,smul_eq_mul]
  change _ = ∑ i, star (y i)*(∑ j, br (piece W i j) u v * y j)
  simp only [Finset.mul_sum,br]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem br_add (M : Sq n) (y : Fin n → ℂ) (o : Fin n) (t : ℂ) :
    br M (y + t • axis o) (y + t • axis o) =
      poly (M o o) (br M y (axis o)) (br M (axis o) y) (br M y y) t := by
  rw [← axis_br M o o]
  simp only [poly,br,mulVec_add,mulVec_smul,star_add,star_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem station {X : Sq n} {o : Fin n} {y : Fin n → ℂ} (hy : y o=0)
    (hz : ∀ i, i ≠ o → X o i = 0) : br X (axis o) y=0 := by
  simp [axis,br,dotProduct,mulVec,Pi.single_apply,apply_ite (star : ℂ → ℂ)]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : i=o
  · simp [h,hy]
  simp [hz i h]

theorem station' {X : Sq n} {o : Fin n} {y : Fin n → ℂ} (hy : y o=0)
    (hz : ∀ i, i ≠ o → X o i = 0) (hh : X.IsHermitian) : br X y (axis o)=0 := by
  rw [show br X y (axis o)=star (br X (axis o) y) by
        have h (a b : Fin n → ℂ) : star (star a ⬝ᵥ b) = star b ⬝ᵥ a := by simp [dotProduct,mul_comm]
        rw [br,br,h,star_mulVec,hh.eq,dotProduct_mulVec],station hy hz,star_zero]

end OpenQuantumProblem15.Spill
