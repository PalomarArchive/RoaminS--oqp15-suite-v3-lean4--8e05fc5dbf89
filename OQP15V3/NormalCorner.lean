module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.NormalPlane

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace NormalStep
variable {n : ℕ}

theorem orthogonal {x y u v : Column n} {a b : ℂ}
    (hl : ip x x = ip y y) (hx : ip x u = ip v y) (hy : ip y u = ip v x)
    (hu : ip x (u-a • x-b • y) = 0) (hu' : ip y (u-a • x-b • y) = 0) :
    ip x (v-star b • x-star a • y) = 0 ∧ ip y (v-star b • x-star a • y) = 0 := by
  simp only [ip_sub,ip_mul,hx,hy] at hu hu'
  have he := congrArg star hu
  have he' := congrArg star hu'
  simp only [star_sub,star_mul,flip,star_zero,hl] at he he'
  simp only [ip_sub,ip_mul,hl]
  exact ⟨by linear_combination he',by linear_combination he⟩

theorem residual_norm {x y u v : Column n} {a b : ℂ}
    (he : ip u u=ip v v) (hx : ip x u=ip v y) (hy : ip y u=ip v x)
    (hu : ip x (u-a • x-b • y)=0) (hu' : ip y (u-a • x-b • y)=0)
    (hv : ip x (v-star b • x-star a • y)=0) (hv' : ip y (v-star b • x-star a • y)=0) :
    ip (u-a • x-b • y) (u-a • x-b • y) =
      ip (v-star b • x-star a • y) (v-star b • x-star a • y) := by
  have hh (X : Column n) (r s : ℂ)
      (h : ip x (X-r • x-s • y)=0) (k : ip y (X-r • x-s • y)=0) :
      ip (X-r • x-s • y) (X-r • x-s • y)=ip X (X-r • x-s • y) := by
    rw [ip_diff,ip_diff,ip_left,ip_left,h,k,mul_zero,mul_zero,sub_zero,sub_zero]
  rw [hh u a b hu hu',hh v _ _ hv hv']
  have hs := flip (v-star b • x-star a • y) (v-star b • x-star a • y)
  rw [hh v _ _ hv hv'] at hs
  rw [← hs]
  simp only [ip_sub,ip_mul,star_sub,star_mul,star_star,flip,he]
  have h := congrArg star hx
  have k := congrArg star hy
  rw [flip,flip] at h k
  rw [h,k]
  ring

theorem choose_corner {x y u v : Column n} (hn : n ≤ 3) (hx0 : x ≠ 0) (hi : Indep x y)
    (hl : ip x x=ip y y) (he : ip u u=ip v v) (hx : ip x u=ip v y) (hy : ip y u=ip v x) :
    ∃ p b₀ : ℂ, star p*p=1 ∧ u+b₀ • (p • y) = p • v+star b₀ • x := by
  obtain ⟨a,b,hu,hu'⟩ := project hx0 hi u
  obtain ⟨hv,hv'⟩ := orthogonal hl hx hy hu hu'
  obtain ⟨p,hp,hd⟩ := phase (line hn hi hu hu' hv hv') (residual_norm he hx hy hu hu' hv hv')
  refine ⟨p,star a-star p*b,hp,?_⟩
  rw [star_sub,star_mul,star_star,star_star,sub_smul,sub_smul,smul_smul (star p*b) p,
    show star p*b*p=b by rw [mul_right_comm,hp,one_mul],mul_comm (star b) p,mul_smul,
    smul_comm (star a) p]
  rw [smul_sub,smul_sub] at hd
  rw [show u = p • v-p • (star b • x)-p • (star a • y)+b • y+a • x by
    rw [← hd]; abel]
  abel

end NormalStep
end OpenQuantumProblem15
