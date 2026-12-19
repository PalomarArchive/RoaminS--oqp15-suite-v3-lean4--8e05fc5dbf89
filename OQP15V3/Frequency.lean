module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.FourierCost
public import OQP15V3.ClassBase

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Spill
open Radial Design PurityContact Compress
variable {n m : ℕ}

theorem energy (F : ℂ → ℂ) (h : ∀ t, 0 ≤ F t) (A B L K : ℂ)
    (he : ∀ r : ℝ, mean F r=4*(A*r^4+B*r^2+F 0))
    (hf : ∀ r : ℝ, mode F r=4*(L*r^3+K*r)) :
    4*‖L‖ ≤ (mean F (Real.sqrt 2)).re + 4*(F 0).re := by
  have hr : (↑(Real.sqrt 2):ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have hr4 : (↑(Real.sqrt 2):ℂ)^4 = 4 := by rw [show (4:ℕ)=2*2 from rfl,pow_mul,hr];norm_num
  have e : mode F 2 - 2*mode F 1 = 24*L := by rw [hf,hf]; push_cast; ring
  have hh := norm_sub_le (mode F 2) (2*mode F 1)
  rw [e,norm_mul,norm_mul] at hh
  norm_num at hh
  have g : 6*(mean F (Real.sqrt 2)+4*F 0) =
      mean F 2 + 2*mean F 1 + 6*mean F 1 + 12*F 0 := by
    simp only [he,hr4,hr]
    push_cast
    ring
  have gg := congrArg Complex.re g
  norm_num [Complex.mul_re,Complex.mul_im] at gg
  linarith only [gg,hh,mode_bound F h 2,mode_bound F h 1,norm_nonneg (mode F 1),
    (Complex.nonneg_iff.mp (h 0)).1]

theorem extract (F : ℂ → ℂ) (h : ∀ t, 0 ≤ F t)
    (a b c d e f g k p q r s : ℂ)
    (hF : ∀ t, F t = poly a 0 0 b t * poly c d e f t - poly 0 g k p t * poly 0 q r s t) :
    4*‖a*e‖ ≤ (mean F (Real.sqrt 2)).re + 4*(F 0).re := by
  apply energy F h (a*c) (a*f+b*c-g*r-k*q) _ (b*e-k*s-p*r)
  · intro l
    have hh : mean F l = mean (fun t => poly a 0 0 b t * poly c d e f t) l -
        mean (fun t => poly 0 g k p t * poly 0 q r s t) l := by
      simp only [mean,hF,Finset.sum_sub_distrib]
    rw [hh,mean_product,mean_product,hF]
    simp only [poly,star_zero]
    ring
  intro l
  have hh : mode F l = mode (fun t => poly a 0 0 b t * poly c d e f t) l -
      mode (fun t => poly 0 g k p t * poly 0 q r s t) l := by
    simp only [mode,hF,mul_sub,Finset.sum_sub_distrib]
  rw [hh,mode_product,mode_product]
  ring

end OpenQuantumProblem15.Spill
