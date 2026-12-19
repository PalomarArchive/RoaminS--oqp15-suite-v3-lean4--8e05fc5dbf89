module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.PPTCases

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace NormalStep
variable {n : ℕ}

abbrev Column (n : ℕ) := Fin n → ℂ
abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def ip (x y : Column n) := star x ⬝ᵥ y

theorem flip (x y : Column n) : star (ip x y) = ip y x := by
  simp [ip,dotProduct,star_sum,mul_comm]

theorem ip_add (x y z : Column n) : ip x (y+z) = ip x y+ip x z := by
  rw [ip,ip,ip,dotProduct_add]

theorem ip_sub (x y z : Column n) : ip x (y-z) = ip x y-ip x z := by
  rw [ip,ip,ip,dotProduct_sub]

theorem ip_mul (x y : Column n) (a : ℂ) : ip x (a • y) = a*ip x y := by
  rw [ip,ip,dotProduct_smul,smul_eq_mul]

theorem ip_left (x y : Column n) (a : ℂ) : ip (a • x) y = star a*ip x y := by
  rw [← flip,ip_mul,star_mul,flip,mul_comm]

theorem ip_diff (x y z : Column n) : ip (x-y) z = ip x z-ip y z := by
  rw [← flip,ip_sub,star_sub,flip,flip]

theorem ip_plus (x y z : Column n) : ip (x+y) z = ip x z+ip y z := by
  rw [← flip,ip_add,star_add,flip,flip]

theorem ip_zero (x : Column n) : ip x 0=0 := dotProduct_zero _

theorem ip_self (x : Column n) : ip x x = 0 ↔ x=0 := dotProduct_star_self_eq_zero

def Indep (x y : Column n) : Prop :=
  ∀ a b : ℂ, a • x+b • y=0 → a=0 ∧ b=0

theorem gram_zero {x y : Column n} (hi : Indep x y) {a b : ℂ}
    (h : a*ip x x+b*ip x y=0) (k : a*ip y x+b*ip y y=0) : a=0 ∧ b=0 := by
  have hx : ip x (a • x+b • y)=0 := by rw [ip_add,ip_mul,ip_mul,h]
  have hy : ip y (a • x+b • y)=0 := by rw [ip_add,ip_mul,ip_mul,k]
  exact hi a b ((ip_self _).mp (by rw [ip_plus,ip_left,ip_left,hx,hy,mul_zero,mul_zero,add_zero]))

theorem project {x y : Column n} (hx : x ≠ 0) (hi : Indep x y) (u : Column n) :
    ∃ a b : ℂ, ip x (u-a • x-b • y) = 0 ∧ ip y (u-a • x-b • y) = 0 := by
  let d := ip x x*ip y y-ip x y*ip y x
  have hd : d ≠ 0 := by
    intro he
    have hh := gram_zero hi (a:=-ip x y) (b:=ip x x) (by ring)
      (by unfold d at he; linear_combination he)
    exact hx ((ip_self _).mp hh.2)
  refine ⟨(ip x u*ip y y-ip y u*ip x y)/d,(ip y u*ip x x-ip x u*ip y x)/d,?_,?_⟩
  all_goals
    simp only [ip_sub,ip_mul]
    field_simp
    unfold d
    ring

theorem line {x y u v : Column n} (hn : n ≤ 3) (hi : Indep x y)
    (hx : ip x u=0) (hy : ip y u=0) (hx' : ip x v=0) (hy' : ip y v=0) :
    ¬ Indep u v := by
  intro huv
  have hh : LinearIndependent ℂ (![x,y,u,v] : Fin 4 → Column n) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp [Fin.sum_univ_succ] at hg
    have he := congrArg (ip x) hg
    have hf := congrArg (ip y) hg
    simp only [ip_add,ip_mul,ip_zero,hx,hy,hx',hy',mul_zero,add_zero] at he hf
    obtain ⟨h0,h1⟩ := gram_zero hi he hf
    rw [h0,h1,zero_smul,zero_smul,zero_add,zero_add] at hg
    obtain ⟨h2,h3⟩ := huv _ _ hg
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have h := hh.fintype_card_le_finrank
  simp [Column] at h
  omega

theorem phase {u v : Column n} (h : ¬Indep u v) (he : ip u u=ip v v) :
    ∃ p : ℂ, star p*p=1 ∧ u=p • v := by
  by_cases hv : v=0
  · rw [hv,ip_zero] at he
    exact ⟨1,by simp,by rw [hv,smul_zero]; exact (ip_self _).mp he⟩
  have hne : ip v v ≠ 0 := mt (ip_self _).mp hv
  unfold Indep at h
  push Not at h
  obtain ⟨a,b,hab,hh⟩ := h
  have ha : a ≠ 0 := by
    intro hz
    rw [hz,zero_smul,zero_add] at hab
    exact hh hz ((smul_eq_zero.mp hab).resolve_right hv)
  let p := -b/a
  have hp : u=p • v := by
    have hz : a • (u-p • v)=0 := by
      rw [smul_sub,smul_smul,show a*p = -b by unfold p; field_simp,neg_smul,sub_neg_eq_add,hab]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left ha)
  refine ⟨p,?_,hp⟩
  rw [hp,ip_left,ip_mul,← mul_assoc] at he
  exact mul_right_cancel₀ hne (he.trans (one_mul _).symm)

end NormalStep
end OpenQuantumProblem15
