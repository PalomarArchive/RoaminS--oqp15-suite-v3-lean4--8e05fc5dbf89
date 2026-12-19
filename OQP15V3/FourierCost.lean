module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.LinearMoments
public import OQP15V3.ClassBase

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Spill
open Radial Design PurityContact Compress
variable {n m : ℕ}

noncomputable def poly (a b c d t : ℂ) := a*(t*star t) + b*t + c*star t + d
noncomputable def mean (f : ℂ → ℂ) (r : ℝ) :=
  ∑ j : Fin 4, f ((r:ℂ)*phase j)
noncomputable def mode (f : ℂ → ℂ) (r : ℝ) :=
  ∑ j : Fin 4, phase j*f ((r:ℂ)*phase j)

theorem mean_product (a b c d e f g h : ℂ) (r : ℝ) :
    mean (fun t => poly a b c d t*poly e f g h t) r =
      4*(a*e*r^4+(a*h+b*g+c*f+d*e)*r^2+d*h) := by
  norm_num [mean,poly,Fin.sum_univ_succ,phase,Complex.star_def]
  ring_nf
  norm_num [Complex.I_sq,show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul],
    show Complex.I^4 = 1 by rw [show (4:ℕ)=2*2 from rfl,pow_mul,Complex.I_sq];norm_num]
  ring

theorem mode_product (a b c d e f g h : ℂ) (r : ℝ) :
    mode (fun t => poly a b c d t*poly e f g h t) r =
      4*((a*g+c*e)*r^3+(c*h+d*g)*r) := by
  norm_num [mode,poly,Fin.sum_univ_succ,phase,Complex.star_def]
  ring_nf
  norm_num [Complex.I_sq,show Complex.I^3 = -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul],
    show Complex.I^4 = 1 by rw [show (4:ℕ)=2*2 from rfl,pow_mul,Complex.I_sq];norm_num]
  ring

theorem mode_bound (f : ℂ → ℂ) (h : ∀ t, 0 ≤ f t) (r : ℝ) :
    ‖mode f r‖ ≤ (mean f r).re := by
  rw [mean,Complex.re_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖phase i‖ = 1 := by
    have e := Design.unit i
    rw [Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,← Complex.ofReal_one,
      Complex.ofReal_inj] at e
    nlinarith [norm_nonneg (phase i)]
  rw [norm_mul,h1,one_mul]
  have e := Complex.nonneg_iff.mp (h ((r:ℂ)*phase i))
  have he : ∀ z : ℂ, 0 ≤ z.re → 0 = z.im → ‖z‖ ≤ z.re := by
    intro z hz h'
    apply le_of_sq_le_sq _ hz
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,← h']
    exact le_of_eq (by ring)
  exact he _ e.1 e.2

end OpenQuantumProblem15.Spill
