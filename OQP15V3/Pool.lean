module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Equalize

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.MinorCost
open PurityContact Blocks GurvitsBarnum.Contr
variable {m : ℕ} {u v w : Fin m → ℂ}

theorem pool (H A B : Sq m) (ha : A.IsHermitian) (hb : B.IsHermitian)
    (a b : (Fin m → ℂ) → ℝ)
    (ea : ∀ x, (star x ⬝ᵥ A *ᵥ x).re = a x^2)
    (eb : ∀ x, (star x ⬝ᵥ B *ᵥ x).re = b x^2)
    (na : ∀ x, 0 ≤ a x) (nb : ∀ x, 0 ≤ b x)
    (h : ∀ x, 2*a x*b x ≤ (star x ⬝ᵥ H *ᵥ x).re)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (h1 : A.trace.re=s^2) (h2 : B.trace.re=t^2) :
    2*s*t ≤ H.trace.re := by
  let D := t^2 • A - s^2 • B
  have hh : D.IsHermitian := (ha.smul (show IsSelfAdjoint (t^2) from star_trivial _)).sub
    (hb.smul (show IsSelfAdjoint (s^2) from star_trivial _))
  have he : D.trace.re=0 := by
    simp only [D,trace_sub,trace_smul,Complex.real_smul,Complex.sub_re,Complex.re_ofReal_mul,h1,h2]
    ring
  obtain ⟨r,e,avg⟩ := equalize D hh he
  have hc : 0 < (Fintype.card (Design.Labels (Fin m)):ℝ) := by positivity
  rcases hs.eq_or_lt with h0|hs'
  · have g := Finset.sum_nonneg (s:=Finset.univ) fun i _ =>
      (mul_nonneg (mul_nonneg (by norm_num) (na _)) (nb _)).trans (h (r i))
    rw [avg] at g
    rw [← h0,mul_zero,zero_mul]
    exact nonneg_of_mul_nonneg_right g hc
  have g (i) : 2*t*(star (r i) ⬝ᵥ A *ᵥ r i).re ≤ s*(star (r i) ⬝ᵥ H *ᵥ r i).re := by
    have d := e i
    unfold D at d
    rw [sub_mulVec,smul_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,dotProduct_smul,
      Complex.sub_re,Complex.real_smul,Complex.real_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
      ea,eb,← mul_pow,← mul_pow] at d
    have h' := (sq_eq_sq₀ (mul_nonneg ht (na _)) (mul_nonneg hs (nb _))).mp (sub_eq_zero.mp d)
    rw [ea]
    linarith only [mul_le_mul_of_nonneg_left (h (r i)) hs,congrArg (fun z => z*a (r i)) h']
  have hh' := Finset.sum_le_sum (s:=Finset.univ) fun i _ => g i
  rw [← Finset.mul_sum,← Finset.mul_sum,avg,avg,h1] at hh'
  apply le_of_mul_le_mul_left _ (mul_pos hs' hc)
  linarith only [hh']

end OpenQuantumProblem15.MinorCost
