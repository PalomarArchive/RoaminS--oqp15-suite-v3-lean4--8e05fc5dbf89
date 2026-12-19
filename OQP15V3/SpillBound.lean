module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.SpillControl
public import OQP15V3.Coupling
public import OQP15V3.ClassBase
public import OQP15V3.Blocks

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Spill
open Blocks (Sq)
open Radial Design PurityContact Compress
variable {n m : ℕ}

variable {W : State n m} {o : Fin n} {b : Fin m}

noncomputable def G2 (W : State n m) (o : Fin n) (b : Fin m) :=
  spill W o b + spill (rev W) b o

theorem g_bound (hw : IsProductPositive W) (ht : W.trace=1)
    (hz : ∀ i, i ≠ o → W (o,b) (i,b)=0)
    (hy : ∀ j, j ≠ b → W (o,b) (o,j)=0) :
    (W (o,b) (o,b)).re^2 * G2 W o b ≤ 16*(1-(W*W).trace.re)^2 := by
  have he := congrArg Complex.re (paired W)
  rw [ht,one_pow] at he
  norm_num [Complex.mul_re] at he
  have h := energy_bound hw hz hy
  have h' := energy_bound (rev_bp hw) hy hz
  have ha : ‖W (o,b) (o,b)‖^2 = (W (o,b) (o,b)).re^2 := by
    have e := congrArg Complex.im (hw.1.apply (o,b) (o,b))
    simp only [Complex.star_def,Complex.conj_im] at e
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    have hi : (W (o,b) (o,b)).im=0 := by linarith
    rw [hi]
    ring
  rw [ha] at h
  rw [show rev W (b,o) (b,o)=W (o,b) (o,b) from rfl,ha] at h'
  unfold G2
  have hh : ((total W).re+(total (rev W)).re)^2=(2*(1-(W*W).trace.re))^2 := by
    congr 1
  linarith only [h,h',hh,mul_nonneg (total_nonneg hw) (total_nonneg (rev_bp hw))]

end OpenQuantumProblem15.Spill
