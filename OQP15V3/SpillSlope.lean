module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Determinant
public import OQP15V3.Resample
public import OQP15V3.Frequency
public import OQP15V3.ClassBase

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Spill
open Radial Design PurityContact Compress
variable {n m : ℕ}

variable {W : State n m} {o : Fin n} {b : Fin m}
noncomputable def slope (W : State n m) (o : Fin n) (u : Fin m → ℂ) (i : Fin n) :=
  if i=o then 0 else star (br (piece W o i) u u)

theorem slope_eq (W : State n m) (o : Fin n) (u : Fin m → ℂ) (y : Fin n → ℂ) :
    br (block W u u) (axis o) (dropAt o y) = star (slope W o u) ⬝ᵥ y := by
  simp [axis,br,dotProduct,mulVec,Pi.single_apply,apply_ite (star : ℂ → ℂ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i=o
  · simp [dropAt,h,slope]
  simp [block,slope,h,dropAt,br]

theorem slope_cost (hw : IsProductPositive W)
    (hz : ∀ i, i ≠ o → W (o,b) (i,b)=0)
    (hy : ∀ j, j ≠ b → W (o,b) (o,j)=0)
    (u : Fin m → ℂ) (hu : u b = 0) (y : Fin n → ℂ) :
    let F (t : ℂ) := delta (Compress.eval W (dropAt o y+t • axis o)) b u
    4*‖W (o,b) (o,b)*(star (slope W o u) ⬝ᵥ y)‖ ≤
      (mean F (Real.sqrt 2)).re + 4*(F 0).re := by
  intro F
  let A := block W (axis b) (axis b)
  let B := block W u u
  let C := block W (axis b) u
  let D := block W u (axis b)
  let q := dropAt o y
  have he (i j) : A i j = W (i,b) (j,b) := axis_br (piece W i j) b b
  have ha : A.IsHermitian := by
    ext i j : 2
    rw [conjTranspose_apply,he,he,hw.1.apply]
  have hq : q o = 0 := by simp [q,dropAt]
  have hh (i) (hi : i ≠ o) : A o i = 0 := (he o i).trans (hz i hi)
  have hc : C o o = 0 := station (X:=piece W o o) hu hy
  have hd : D o o = 0 := station' (X:=piece W o o) hu hy (piece_pos hw o).isHermitian
  rw [← slope_eq,← he o o]
  apply extract F (fun _ => positive (psd hw _) _ _) (A o o) (br A q q)
    (B o o) (br B q (axis o)) (br B (axis o) q) (br B q q)
    (br C q (axis o)) (br C (axis o) q) (br C q q)
    (br D q (axis o)) (br D (axis o) q) (br D q q)
  intro t
  unfold F delta
  simp only [block_eval,br_add]
  unfold C at hc
  unfold D at hd
  rw [station hq hh,station' hq hh ha,hc,hd]

theorem slope_sum (hw : IsProductPositive W)
    (hz : ∀ i, i ≠ o → W (o,b) (i,b)=0)
    (hy : ∀ j, j ≠ b → W (o,b) (o,j)=0)
    (u : Fin m → ℂ) (hu : u b = 0) :
    (Fintype.card (Sample (Fin n)):ℝ)^2*‖W (o,b) (o,b)‖^2*
      (∑ i, ‖slope W o u i‖^2) ≤
      8*(∑ a : Sample (Fin n), (delta (Compress.eval W (x a)) b u).re)^2 := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun a _ => slope_cost hw hz hy u hu (x a)
  have H := resample o (fun y => delta (Compress.eval W y) b u)
  unfold axis at h
  dsimp only at h H
  rw [H] at h
  simp only [norm_mul,← Finset.mul_sum] at h
  have hn := pow_le_pow_left₀ (by positivity) h 2
  linarith only [hn,mul_le_mul_of_nonneg_left (lin_lower (slope W o u)) (sq_nonneg ‖W (o,b) (o,b)‖)]

end OpenQuantumProblem15.Spill
