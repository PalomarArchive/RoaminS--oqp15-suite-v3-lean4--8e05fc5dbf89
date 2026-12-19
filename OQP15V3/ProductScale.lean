module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.ProductAngles
public import OQP15V3.Blocks

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Repair
open Compress PurityContact
variable {n m : ℕ} {W : State n m}


theorem scale_test (hw : IsProductPositive W) (x a : Fin n → ℂ) (y b : Fin m → ℂ)
    (t r : ℝ) :
    let z := L W a b x y
    0 ≤ (L W x y x y).re + t^2*(L W a y a y).re + r^2*‖z‖^2*(L W x b x b).re +
      t^2*r^2*‖z‖^2*(L W a b a b).re + 2*t*r*‖z‖^2 := by
  intro z
  have he (v w : Fin n → ℂ) (p q : Fin m → ℂ) (l k : ℂ) :
      L W (l • v) (k • p) (l • w) (k • q) =
      (↑(‖l‖^2):ℂ)*(↑(‖k‖^2):ℂ)*L W v p w q := by
    rw [scale0,scale1,scale2,scale3,Complex.ofReal_pow,Complex.ofReal_pow,
      ← Complex.mul_conj',← Complex.mul_conj',Complex.star_def]
    ring
  have e (l k : ℂ) :
      (L W (l • a) (k • b) (l • a) (k • b)).re =
      ‖l‖^2*‖k‖^2*(L W a b a b).re := by
    rw [he,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  have h := average hw x ((t:ℂ) • a) y (((r:ℂ)*z) • b)
  have f : (L W ((t:ℂ) • a) (((r:ℂ)*z) • b) x y).re = t*r*‖z‖^2 := by
    rw [scale0,scale1,star_mul,show L W a b x y=z from rfl,Complex.star_def,
      Complex.conj_ofReal,Complex.conj_ofReal,
      mul_comm (starRingEnd ℂ z) (r:ℂ),mul_assoc (r:ℂ),
      Complex.conj_mul',← Complex.ofReal_pow,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
      Complex.ofReal_re,mul_assoc]
  have h1 := he a a y y t 1
  have h2 := he x x b b 1 ((r:ℂ)*z)
  simp only [one_smul,norm_one,one_pow,Complex.ofReal_one,mul_one,one_mul] at h1 h2
  rw [h1,h2,e,f,Complex.re_ofReal_mul,Complex.re_ofReal_mul] at h
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at h
  linarith only [h]

theorem test (hw : IsProductPositive W) (x a : Fin n → ℂ) (y b : Fin m → ℂ)
    (t : ℝ) (ht : 0 ≤ t) :
    t*‖L W a b x y‖^2 ≤
      ((L W x b x b).re+t*(L W a b a b).re)*((L W x y x y).re+t*(L W a y a y).re) := by
  let z := L W a b x y
  let A := (L W a y a y).re
  let B := (L W x b x b).re
  let H := (L W x y x y).re
  let c := (L W a b a b).re
  have h : ∀ r : ℝ, 0 ≤ H+t*A + r^2*‖z‖^2*B+t*r^2*‖z‖^2*c + 2*Real.sqrt t*r*‖z‖^2 := by
    intro r
    have hh := scale_test hw x a y b (Real.sqrt t) r
    rw [Real.sq_sqrt ht] at hh
    exact hh
  have h0 : 0 ≤ H + t*A := by simpa using h 0
  have h1 : 0 ≤ B := hw.2 _ _
  have h2 : 0 ≤ c := hw.2 _ _
  rcases (norm_nonneg z).eq_or_lt with hz|hz
  · change t*‖z‖^2 ≤ (B+t*c)*(H+t*A)
    rw [← hz,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
    exact mul_nonneg (by positivity) h0
  have hh := Blocks.discriminant (H+t*A) (Real.sqrt t*‖z‖^2) (‖z‖^2*(B+t*c)) (by
    intro s r
    by_cases hs : s=0
    · subst s; simp only [zero_pow (by decide : (2:ℕ)≠0),zero_mul,mul_zero,zero_add]; positivity
    have g := mul_nonneg (sq_nonneg s) (h (r/s))
    field_simp at g
    linarith only [g])
  rw [mul_pow,Real.sq_sqrt ht] at hh
  apply le_of_mul_le_mul_left _ (pow_pos hz 2)
  change ‖z‖^2*(t*‖z‖^2) ≤ ‖z‖^2*((B+t*c)*(H+t*A))
  linarith only [hh]

end OpenQuantumProblem15.Repair
