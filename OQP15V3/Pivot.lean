module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.CompressRank

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress

noncomputable def norm2 (z : ℂ) := z * star z

theorem scalar_split (c d A B M N H : ℂ)
    (hM : c*H = norm2 M)
    (h : ∀ t : ℂ, c*(star t*t)*(d+t*N+star t*star N+star t*t*H) =
      norm2 (star t*A+t*B+star t*t*M)) :
    (c*d = norm2 A ∧ B = 0) ∨ (c*d = norm2 B ∧ A = 0) := by
  have he (t : ℂ) : c*d*star t*t = norm2 (star t*A+t*B) := by
    have hu := h t
    have hv := h (-t)
    simp only [norm2,star_add,star_mul,star_star,star_neg] at hu hv hM ⊢
    linear_combination hu / 2 + hv / 2 - (star t)^2*t^2*hM
  have h1 := he 1
  have h2 := he Complex.I
  have h3 := he (1+Complex.I)
  simp only [norm2,star_add,star_mul,star_one,Complex.star_def,
    map_neg,Complex.conj_I] at h1 h2 h3
  ring_nf at h1 h2 h3
  simp only [Complex.I_sq] at h2 h3
  have hz : A * star B = 0 := by
    rw [Complex.star_def]
    linear_combination (norm := ring_nf) (-1/4 + Complex.I/4)*h1 + (1/4+Complex.I/4)*h2 - Complex.I/4*h3
    simp only [Complex.I_sq]
    ring
  rcases mul_eq_zero.mp hz with ha|hb
  · right
    refine ⟨?_,ha⟩
    simpa [ha] using he 1
  · left
    have hb' := star_eq_zero.mp hb
    exact ⟨by simpa [hb'] using he 1,hb'⟩

end Compress
end OpenQuantumProblem15
