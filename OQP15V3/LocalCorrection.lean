module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.ProductScale
public import OQP15V3.Blocks

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Repair
open Compress PurityContact
variable {n m : ℕ} {W : State n m}


theorem minimize {A B H c Z r : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hh : 0 ≤ H) (hc : 0 < c) (hr : 0 < r)
    (h : ∀ t : ℝ, 0 ≤ t → t*Z ≤ (B+t*c)*(H+t*A)) :
    Z ≤ (1+r)*c*H+(1+r⁻¹)*B*A := by
  rcases hb.eq_or_lt with he|hb'
  · subst B
    have hu : Z ≤ c*H := by
      by_contra! hz
      let t := (Z-c*H)/(2*(c*A+1))
      have ht : 0 < t := div_pos (sub_pos.mpr hz) (by positivity)
      have e : t*(2*(c*A+1))=Z-c*H := div_mul_cancel₀ _ (by positivity)
      have h' := h t ht.le
      linarith only [h',mul_pos ht ht,mul_nonneg (sq_nonneg t) (mul_nonneg hc.le ha),congrArg (fun u => t*u) e]
    linarith only [hu,mul_nonneg (mul_pos hr hc).le hh]
  let t := B/(r*c)
  have ht : 0 < t := by unfold t; positivity
  apply le_of_mul_le_mul_left _ ht
  apply (h t ht.le).trans
  exact le_of_eq (by unfold t; field_simp; ring)

theorem local_correction (hw : IsProductPositive W) (x a : Fin n → ℂ) (y b : Fin m → ℂ)
    {r : ℝ} (hr : 0 < r) (hc : 0 < (L W a b a b).re) :
    ‖L W a b x y‖^2 ≤
      (1+r)*(L W a b a b).re*(L W x y x y).re +
      (1+r⁻¹)*(L W x b x b).re*(L W a y a y).re :=
  minimize (hw.2 a y) (hw.2 x b) (hw.2 x y) hc hr (test hw x a y b)

end OpenQuantumProblem15.Repair
