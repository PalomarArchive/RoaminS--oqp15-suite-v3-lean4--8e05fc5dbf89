module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Frobenius

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Design

noncomputable def phase : Fin 4 → ℂ := ![1,Complex.I,-1,-Complex.I]

theorem turn (i : Fin 4) : phase (i+1) = Complex.I * phase i := by
  fin_cases i <;> norm_num [phase,Fin.add_def,Complex.I_sq]

theorem unit (i : Fin 4) : phase i * star (phase i) = 1 := by
  fin_cases i <;> norm_num [phase, Complex.star_def,Complex.I_sq]

variable {n : Type} [Fintype n] [DecidableEq n]
abbrev Labels (n : Type) := n → Fin 4
noncomputable def z (a : Labels n) (i : n) := phase (a i)

noncomputable def shift (i : n) : Equiv.Perm (Labels n) :=
  Equiv.addRight (fun j => if j=i then 1 else 0)

omit [Fintype n] in
theorem shift_at (a : Labels n) (i : n) : z (shift i a) i = Complex.I * z a i := by
  change phase (a i + if i=i then 1 else 0) = Complex.I * phase (a i)
  simp [turn]

omit [Fintype n] in
theorem shift_ne (a : Labels n) {i j : n} (h : j ≠ i) : z (shift i a) j = z a j := by
  change phase (a j + if j=i then 1 else 0) = phase (a j)
  simp [h]

theorem cancel (e : Equiv.Perm (Labels n)) (f : Labels n → ℂ) (c : ℂ)
    (hc : c ≠ 1) (hf : ∀ a, f (e a) = c * f a) : ∑ a, f a = 0 := by
  have E := Equiv.sum_comp e f
  simp only [hf, ← Finset.mul_sum] at E
  exact (mul_eq_zero.mp (show (c-1) * (∑ a, f a) = 0 by rw [sub_mul,one_mul,E,sub_self])).resolve_left
    (sub_ne_zero.mpr hc)

theorem second (i j : n) :
    ∑ a : Labels n, z a i * star (z a j) =
      if i=j then (Fintype.card (Labels n) : ℂ) else 0 := by
  by_cases h : i=j
  · subst j
    simp only [z,unit]
    simp
  simp only [h, ↓reduceIte]
  apply cancel (shift i) _ Complex.I (by intro e; have t := congrArg Complex.im e; norm_num at t)
  intro a
  rw [shift_at,shift_ne a (Ne.symm h),mul_assoc]

noncomputable def mon (i j k l : n) (a : Labels n) : ℂ :=
  z a i * star (z a j) * (star (z a k) * z a l)

theorem unpaired (i j k l : n) (hj : i ≠ j) (hk : i ≠ k) :
    ∑ a, mon i j k l a = 0 := by
  by_cases hl : l=i
  · subst l
    apply cancel (shift i) _ (-1) (by norm_num)
    intro a
    rw [mon,shift_at,shift_ne a (Ne.symm hj),shift_ne a (Ne.symm hk),mon]
    linear_combination z a i ^ 2 * star (z a j) * star (z a k) * Complex.I_sq
  · apply cancel (shift i) _ Complex.I (by intro e; have t := congrArg Complex.im e; norm_num at t)
    intro a
    rw [mon,shift_at,shift_ne a (Ne.symm hj),shift_ne a (Ne.symm hk),shift_ne a hl,mon]
    ring

/-- Fourth moment of the phase cube, corrected by the coordinate axes. -/
theorem flip (i j k l : n) :
    ∑ a, mon i j k l a =
      (if i=j ∧ k=l then (Fintype.card (Labels n) : ℂ) else 0) +
      (if i=k ∧ j=l then (Fintype.card (Labels n) : ℂ) else 0) -
      (if i=j ∧ i=k ∧ i=l then (Fintype.card (Labels n) : ℂ) else 0) := by
  by_cases hj : i=j
  · subst j
    have e (a : Labels n) : mon i i k l a = z a l * star (z a k) := by
      rw [mon,show z a i * star (z a i) = 1 from unit _,one_mul,mul_comm]
    simp only [e, second]
    by_cases h : i=k
    · subst k
      simp [eq_comm]
    simp [h,eq_comm (a := l) (b := k)]
  by_cases hk : i=k
  · subst k
    have e (a : Labels n) : mon i j i l a = z a l * star (z a j) := by
      calc
        _ = z a i * star (z a i) * (z a l * star (z a j)) := by unfold mon; ring
        _ = _ := by rw [show z a i * star (z a i) = 1 from unit _,one_mul]
    simp only [e,second]
    simp [hj,eq_comm (a := l) (b := j)]
  simp [unpaired i j k l hj hk,hj,hk]

end OpenQuantumProblem15.Design
