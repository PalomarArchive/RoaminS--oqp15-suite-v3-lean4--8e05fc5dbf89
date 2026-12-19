module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Radial

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Radial

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem wick (f : ι → ι → ι → ι → ℂ) :
    (∑ a : Sample ι, ∑ i, ∑ j, ∑ k, ∑ l, f i j k l *
      (x a i * star (x a j) * (x a k * star (x a l)))) =
    (Fintype.card (Sample ι) : ℂ) * ((∑ i, ∑ k, f i i k k) + (∑ i, ∑ k, f i k k i)) := by
  let g (i j k l : ι) (a : Sample ι) := f i j k l *
    (x a i * star (x a j) * (x a k * star (x a l)))
  have e (i j k l : ι) : ∑ a, g i j k l a =
      (Fintype.card (Sample ι) : ℂ) *
      ((if i=j then if k=l then f i j k l else 0 else 0) +
       (if i=l then if k=j then f i j k l else 0 else 0)) := by
    unfold g
    rw [← Finset.mul_sum,fourth_moment]
    simp only [ite_and]
    split_ifs <;> ring
  change (∑ a, ∑ i, ∑ j, ∑ k, ∑ l, g i j k l a) = _
  rw [Finset.sum_comm]
  have c (i j k : ι) : ∑ a, ∑ l, g i j k l a = ∑ l, ∑ a, g i j k l a := Finset.sum_comm
  have b (i j : ι) : ∑ a, ∑ k, ∑ l, g i j k l a = ∑ k, ∑ a, ∑ l, g i j k l a := Finset.sum_comm
  have d (i : ι) : ∑ a, ∑ j, ∑ k, ∑ l, g i j k l a =
      ∑ j, ∑ a, ∑ k, ∑ l, g i j k l a := Finset.sum_comm
  simp_rw [d,b,c,e,← Finset.mul_sum,Finset.sum_add_distrib]
  simp [Finset.sum_ite_irrel]

theorem quad (C : Matrix ι ι ℂ) :
    ∑ a : Sample ι, ‖star (x a) ⬝ᵥ C.mulVec (x a)‖^2 =
      (Fintype.card (Sample ι) : ℝ) * (‖C.trace‖^2 + ∑ i, ∑ j, ‖C i j‖^2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_pow,← Complex.mul_conj',← Complex.star_def]
  let f (i j k l : ι) := C l k * star (C i j)
  have e (a : Sample ι) :
      (star (x a) ⬝ᵥ C.mulVec (x a)) * star (star (x a) ⬝ᵥ C.mulVec (x a)) =
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l *
        (x a i * star (x a j) * (x a k * star (x a l))) := by
    simp only [dotProduct,mulVec,Pi.star_apply,Finset.mul_sum,star_sum,star_mul,star_star]
    rw [Finset.sum_comm (f:=fun i j => star (x a i) * (C i j * x a j))]
    simp only [Finset.sum_mul,f]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  simp_rw [e]
  rw [wick]
  simp only [f,Matrix.trace,diag_apply,star_sum,Finset.sum_mul,Finset.mul_sum]

end OpenQuantumProblem15.Radial
