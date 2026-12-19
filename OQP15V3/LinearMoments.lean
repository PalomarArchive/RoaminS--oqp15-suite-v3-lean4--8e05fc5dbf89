module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.LowerAverage

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Radial

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem lin2 (v : ι → ℂ) :
    ∑ a : Sample ι, ‖star v ⬝ᵥ x a‖^2 =
      (Fintype.card (Sample ι) : ℝ) * ∑ i, ‖v i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
    ← Complex.mul_conj',← Complex.star_def,dotProduct,Pi.star_apply,star_sum,star_mul,star_star]
  let g (i j : ι) (a : Sample ι) := (v i*star (v j))*(x a j*star (x a i))
  have he (a : Sample ι) : (∑ i, star (v i)*x a i)*(∑ j, star (x a j)*v j) =
      ∑ i, ∑ j, g i j a := by
    rw [Finset.mul_sum]
    simp only [Finset.sum_mul,g]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [he]
  rw [Finset.sum_comm]
  have h (i : ι) : ∑ a, ∑ j, g i j a = ∑ j, ∑ a, g i j a := Finset.sum_comm
  simp_rw [h]
  simp only [g,← Finset.mul_sum,second_moment]
  simp [mul_comm]
  rw [Finset.mul_sum]

theorem lin4 (v : ι → ℂ) :
    ∑ a : Sample ι, ‖star v ⬝ᵥ x a‖^4 =
      (Fintype.card (Sample ι) : ℝ) * (2*(∑ i, ‖v i‖^2)^2) := by
  let C := vecMulVec v (star v)
  have he (a : Sample ι) : star (x a) ⬝ᵥ C.mulVec (x a) =
      ((‖star v ⬝ᵥ x a‖^2:ℝ):ℂ) := by
    have e : C *ᵥ x a = (star v ⬝ᵥ x a) • v := by
      funext i
      simp only [C,mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e,dotProduct_smul,smul_eq_mul,Complex.ofReal_pow,← Complex.mul_conj']
    simp only [dotProduct,Complex.star_def,map_sum,map_mul,Pi.star_apply,starRingEnd_self_apply,
      mul_comm]
  have h := quad C
  have ht : C.trace = ((∑ i, ‖v i‖^2 : ℝ) : ℂ) := Bridge.trace_vecMulVec_self_star _
  have hs : ∑ i, ∑ j, ‖C i j‖^2 = (∑ i, ‖v i‖^2)^2 := by
    simp only [C,vecMulVec_apply,norm_mul,Pi.star_apply,norm_star,mul_pow,← Finset.mul_sum,
      ← Finset.sum_mul]
    rw [sq (∑ i, ‖v i‖^2)]
  rw [hs,ht] at h
  simp only [he,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),← pow_mul] at h
  convert h using 1
  ring

theorem lin_lower (v : ι → ℂ) :
    (Fintype.card (Sample ι) : ℝ)^2 * (∑ i, ‖v i‖^2) ≤
      2*(∑ a : Sample ι, ‖star v ⬝ᵥ x a‖)^2 :=
  lower_average _ (fun _ => norm_nonneg _) _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (lin2 v) (lin4 v)

end OpenQuantumProblem15.Radial
