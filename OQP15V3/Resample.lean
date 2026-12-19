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

abbrev Digit := Fin 2 × Fin 4

noncomputable def dropAt (i : Fin n) (y : Fin n → ℂ) : Fin n → ℂ := Function.update y i 0

def exchange (i : Fin n) : Equiv.Perm (Sample (Fin n) × Digit) :=
  let f : Sample (Fin n) × Digit → Sample (Fin n) × Digit :=
    fun p => ((Function.update p.1.1 i p.2.1,Function.update p.1.2 i p.2.2),(p.1.1 i,p.1.2 i))
  { toFun := f, invFun := f
    left_inv := by rintro ⟨⟨a,b⟩,c,d⟩; simp [f]
    right_inv := by rintro ⟨⟨a,b⟩,c,d⟩; simp [f] }

theorem replace_coord (i : Fin n) (a : Sample (Fin n)) (b : Digit) :
    x (exchange i (a,b)).1 = dropAt i (x a) + (rad b.1 * phase b.2) • Pi.single i 1 := by
  funext j
  by_cases h : j=i
  · subst j; simp [exchange,x,z,dropAt]
  simp [exchange,x,z,dropAt,h]

theorem resample (i : Fin n) (F : (Fin n → ℂ) → ℂ) :
    let T := fun (a : Sample (Fin n)) (r : ℂ) => F (dropAt i (x a) + r • Pi.single i 1)
    ∑ a, ((mean (T a) (Real.sqrt 2)).re + 4*(T a 0).re) =
      8*∑ a : Sample (Fin n), (F (x a)).re := by
  intro T
  have hh (a : Sample (Fin n)) :
      (∑ b : Digit, (T a (rad b.1 * phase b.2)).re) =
        (mean (T a) (Real.sqrt 2)).re + 4*(T a 0).re := by
    rw [Fintype.sum_prod_type,Fin.sum_univ_two,mean,Complex.re_sum]
    simp [rad,add_comm]
  simp_rw [← hh]
  have h := Equiv.sum_comp (exchange i) (fun p => (F (x p.1)).re)
  conv at h => lhs; rw [Fintype.sum_prod_type]
  conv at h => rhs; rw [Fintype.sum_prod_type]
  simp only [replace_coord] at h
  simpa only [Digit,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,show (2:ℝ)*4=8 by norm_num,← Finset.mul_sum] using h

end OpenQuantumProblem15.Spill
