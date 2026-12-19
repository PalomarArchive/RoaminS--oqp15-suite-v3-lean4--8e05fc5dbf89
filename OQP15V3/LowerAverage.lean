module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Wick

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Radial

theorem lower_average {α : Type} [Fintype α] (f : α → ℝ) (hf : ∀ i, 0 ≤ f i)
    (V : ℝ) (hv : 0 ≤ V)
    (h2 : ∑ i, f i ^ 2 = (Fintype.card α : ℝ)*V)
    (h4 : ∑ i, f i ^ 4 = (Fintype.card α : ℝ)*(2*V^2)) :
    (Fintype.card α : ℝ)^2*V ≤ 2*(∑ i, f i)^2 := by
  rcases hv.eq_or_lt with he|hv
  · rw [← he,mul_zero]
    positivity
  let r := Real.sqrt (2*V)
  have hr : r^2=2*V := Real.sq_sqrt (by positivity)
  have hp : 0 < r := Real.sqrt_pos.2 (by positivity)
  have h (i : α) : 3*r^2*f i^2 - f i^4 ≤ 2*r^3*f i := by
    have e := mul_nonneg (mul_nonneg (hf i) (sq_nonneg (f i-r))) (by linarith [hf i] : 0 ≤ f i+2*r)
    linarith only [e]
  have e := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,h2,h4,pow_succ r 2,hr] at e
  have g : (Fintype.card α : ℝ)*V ≤ r*(∑ i, f i) := by
    apply le_of_mul_le_mul_left _ hv
    linarith only [e]
  have k := pow_le_pow_left₀ (by positivity) g 2
  rw [mul_pow,mul_pow,hr] at k
  apply le_of_mul_le_mul_right _ hv
  linarith only [k]

end OpenQuantumProblem15.Radial

