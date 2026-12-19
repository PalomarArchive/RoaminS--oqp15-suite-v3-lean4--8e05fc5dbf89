module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Classify
public import OQP15V3.Blocks

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Repair
open Compress PurityContact
variable {n m : ℕ} {W : State n m}


set_option maxHeartbeats 1300000 in
theorem average (hw : IsProductPositive W) (x a : Fin n → ℂ) (y b : Fin m → ℂ) :
    0 ≤ (L W x y x y).re + (L W a y a y).re + (L W x b x b).re +
      (L W a b a b).re + 2*(L W a b x y).re := by
  let f (z : ℂ) := L W (x+z • a) (y+star z • b) (x+z • a) (y+star z • b)
  have hf (z) : 0 ≤ (f z).re := hw.2 _ _
  let D := L W x y x y + L W a y a y + L W x b x b +
    L W a b a b + L W a b x y + L W x y a b
  have he (z : ℂ) (hz : star z * z = 1) : f z+f (-z) =
      2*(D + z^2*L W x b a y+(star z)^2*L W a y x b) := by
    simp only [f,D,star_neg,star_star,add0,add1,add2,add3,scale0,scale1,scale2,scale3]
    linear_combination 2*(L W a y a y + L W x b x b +
      (star z*z+1)*L W a b a b + L W a b x y + L W x y a b)*hz
  have e : f 1+f (-1)+(f Complex.I+f (-Complex.I)) = 4*D := by
    rw [he 1 (by simp),he Complex.I (by simp)]
    simp only [star_one,one_pow,Complex.star_def,Complex.conj_I,neg_sq,Complex.I_sq]
    ring
  have g : L W x y a b = star (L W a b x y) := (adj hw.1 _ _ _ _).symm
  have hi := congrArg Complex.re e
  unfold D at hi
  rw [g] at hi
  norm_num [Complex.add_re,Complex.mul_re,Complex.star_def] at hi
  linarith only [hi,hf 1,hf (-1),hf Complex.I,hf (-Complex.I)]

end OpenQuantumProblem15.Repair
