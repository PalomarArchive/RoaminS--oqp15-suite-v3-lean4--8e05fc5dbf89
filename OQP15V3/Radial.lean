module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Design

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Radial

open Design
abbrev Bits (ι : Type) := ι → Fin 2
abbrev Sample (ι : Type) := Bits ι × Labels ι

noncomputable def rad (b : Fin 2) : ℂ := if b = 0 then 0 else ↑(Real.sqrt 2)
theorem real_rad (b : Fin 2) : star (rad b) = rad b := by
  simp [rad,apply_ite star]

theorem toggle (b : Fin 2) : rad b ^ 2 + rad (b+1) ^ 2 = 2 := by
  have e : (↑(Real.sqrt 2) : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  fin_cases b <;> norm_num [Fin.add_def,rad,e]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def x (a : Sample ι) (i : ι) := rad (a.1 i) * z a.2 i

noncomputable def toggleAt (i : ι) : Equiv.Perm (Bits ι) :=
  Equiv.addRight (fun j => if j=i then 1 else 0)

theorem weighted (i : ι) (f : Bits ι → ℂ) (hf : ∀ a, f (toggleAt i a) = f a) :
    ∑ a, rad (a i)^2 * f a = ∑ a, f a := by
  have h := Equiv.sum_comp (toggleAt i) (fun a => rad (a i)^2 * f a)
  have he : (∑ a, rad (a i)^2 * f a) + (∑ a, rad (toggleAt i a i)^2 * f (toggleAt i a)) =
      2 * ∑ a, f a := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : toggleAt i a i = a i + 1 := by simp [toggleAt]
    rw [hf,e,← add_mul,toggle]
  rw [h] at he
  linear_combination he / 2

theorem second_rad (i : ι) :
    ∑ a : Bits ι, rad (a i)^2 = (Fintype.card (Bits ι) : ℂ) := by
  simpa using weighted i (fun _ => 1) (fun _ => rfl)

theorem fourth_rad (i j : ι) :
    ∑ a : Bits ι, rad (a i)^2 * rad (a j)^2 =
      (Fintype.card (Bits ι) : ℂ) * (if i=j then 2 else 1) := by
  by_cases h : i=j
  · subst j
    have e (b : Fin 2) : rad b ^ 2 * rad b ^ 2 = rad b ^ 2 * 2 := by
      by_cases hb : b=0
      · simp [rad,hb]
      have hs : rad b ^ 2 = 2 := by
        rw [rad,ite_eq_right hb,← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      rw [hs]
    simp only [e, ← Finset.sum_mul,second_rad,ite_true]
  · rw [weighted i (fun a => rad (a j)^2) (by intro a; simp [toggleAt,Ne.symm h]),
      second_rad,ite_eq_right h,mul_one]

theorem second_moment (i j : ι) :
    ∑ a : Sample ι, x a i * star (x a j) =
      if i=j then (Fintype.card (Sample ι) : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  have e (a : Bits ι) (b : Labels ι) :
      x (a,b) i * star (x (a,b) j) = rad (a i) * rad (a j) * (z b i * star (z b j)) := by
    simp only [x,star_mul,real_rad]
    ring
  simp only [e,← Finset.mul_sum,Design.second]
  by_cases h : i=j
  · subst j
    simp only [ite_true,← sq,← Finset.sum_mul,second_rad,Sample,Fintype.card_prod,Nat.cast_mul]
  simp [h]

theorem fourth_moment (i j k l : ι) :
    ∑ a : Sample ι, x a i * star (x a j) * (x a k * star (x a l)) =
      (if i=j ∧ k=l then (Fintype.card (Sample ι) : ℂ) else 0) +
      (if i=l ∧ k=j then (Fintype.card (Sample ι) : ℂ) else 0) := by
  rw [Fintype.sum_prod_type]
  have e (a : Bits ι) (b : Labels ι) :
      x (a,b) i * star (x (a,b) j) * (x (a,b) k * star (x (a,b) l)) =
      (rad (a i) * rad (a j) * (rad (a k) * rad (a l))) * mon i j l k b := by
    simp only [x,star_mul,real_rad,mon]
    ring
  simp only [e,← Finset.mul_sum,Design.flip]
  by_cases h : i=j ∧ k=l
  · obtain ⟨rfl,rfl⟩ := h
    simp only [← sq,← Finset.sum_mul,fourth_rad,Sample,Fintype.card_prod,Nat.cast_mul]
    by_cases h : i=k
    · subst k
      simp
      ring
    simp [h,Ne.symm h]
  by_cases t : i=l ∧ k=j
  · obtain ⟨rfl,rfl⟩ := t
    have hne : i ≠ k := fun he => h ⟨he,he.symm⟩
    have eq (a : Bits ι) :
        rad (a i)*rad (a k)*(rad (a k)*rad (a i)) = rad (a i)^2*rad (a k)^2 := by ring
    simp only [eq,← Finset.sum_mul,fourth_rad,Sample,Fintype.card_prod,Nat.cast_mul]
    simp [hne,hne.symm]
  have h' : ¬ (i=j ∧ l=k) := fun he => h ⟨he.1,he.2.symm⟩
  have t' : ¬ (i=l ∧ j=k) := fun he => t ⟨he.1,he.2.symm⟩
  have u : ¬ (i=j ∧ i=l ∧ i=k) := fun he => h ⟨he.1,he.2.2.symm.trans he.2.1⟩
  simp only [ite_eq_right h,ite_eq_right t,ite_eq_right h',ite_eq_right t',ite_eq_right u,add_zero,sub_zero,
    mul_zero,Finset.sum_const_zero]

end OpenQuantumProblem15.Radial
