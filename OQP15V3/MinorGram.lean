module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.MinorCost
public import OQP15V3.ClassBase

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.MinorCost
open PurityContact Blocks GurvitsBarnum.Contr
variable {m : ℕ} {u v w : Fin m → ℂ}

variable {n : ℕ} {W : State n m}

noncomputable def mix (X : Fin n → Sq m) (z : Fin n → ℂ) : Sq m :=
  ∑ i, z i • X i

noncomputable def price (X : Fin n → Sq m) : Sq n :=
  fun i j => (X j * (X i)ᴴ).trace

theorem mix_cost (X : Fin n → Sq m) (z : Fin n → ℂ) :
    (star z ⬝ᵥ price X *ᵥ z).re = F2 (mix X z) := by
  rw [← F2_trace]
  simp only [mix,price,conjTranspose_sum,conjTranspose_smul,Matrix.sum_mul,
    Matrix.smul_mul,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,dotProduct,
    mulVec,Pi.star_apply,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

noncomputable def legs (X : Fin n → Sq m) (u : Fin m → ℂ) :
    Matrix (Fin m) (Fin n) ℂ := fun i j => (X j *ᵥ u) i
noncomputable def arms (X : Fin n → Sq m) (u : Fin m → ℂ) :
    Matrix (Fin m) (Fin n) ℂ := fun i j => star ((X j)ᴴ *ᵥ u) i

theorem legs_eval (X : Fin n → Sq m) (z : Fin n → ℂ) :
    (legs X u) *ᵥ z = mix X z *ᵥ u := by
  rw [mix,Matrix.sum_mulVec]
  simp only [smul_mulVec]
  funext i
  change ∑ j, legs X u i j * z j = _
  simp only [legs,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem arms_eval (X : Fin n → Sq m) (z : Fin n → ℂ) :
    (arms X u) *ᵥ z = star ((mix X z)ᴴ *ᵥ u) := by
  rw [mix,conjTranspose_sum,Matrix.sum_mulVec]
  simp only [conjTranspose_smul,smul_mulVec,star_sum,star_smul,star_star]
  funext i
  change ∑ j, arms X u i j * z j = _
  simp only [arms,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]

theorem star_vn (x : Fin m → ℂ) : vn (star x) = vn x := by
  apply (sq_eq_sq₀ (vn_nonneg _) (vn_nonneg _)).mp
  rw [vn_sq,star_star,dotProduct_comm,vn_sq]

theorem gram_eval (Z : Matrix (Fin m) (Fin n) ℂ) (z : Fin n → ℂ) :
    (star z ⬝ᵥ (Zᴴ*Z) *ᵥ z).re = vn (Z *ᵥ z)^2 := by
  rw [vn_sq,star_mulVec,← dotProduct_mulVec,mulVec_mulVec]

theorem gram_sum (Z : Matrix (Fin m) (Fin n) ℂ) :
    (Zᴴ*Z).trace.re = ∑ i, vn (fun j => Z j i)^2 := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.re_sum,vn_sq,
    dotProduct,Pi.star_apply]

end OpenQuantumProblem15.MinorCost
