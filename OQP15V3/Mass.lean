module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.SpectralEffect

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Budget
open GurvitsBarnum.Contr
variable {n m : ℕ}

theorem trace_bound {A : Mat n m} (hp : A.PosSemidef) :
    (A.trace.re • (1 : Mat n m) - A).PosSemidef := by
  obtain ⟨U,d,hu,he⟩ := exists_cdiag_of_isHermitian hp.isHermitian
  let D := diagonal (fun i => (d i:ℂ))
  have hh : U ∈ unitaryGroup _ ℂ := mem_unitaryGroup_iff'.mpr hu
  have uu : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hh
  change A = U * D * Uᴴ at he
  have ed : Uᴴ*A*U = D := by
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul,
      Matrix.mul_assoc,hu,Matrix.mul_one]
  have hD := hp.conjTranspose_mul_mul_same U
  rw [ed] at hD
  have h0 (i) : 0 ≤ d i := by
    simpa [D] using (Complex.nonneg_iff.mp (hD.diag_nonneg (i:=i))).1
  have ht : A.trace.re = ∑ i, d i := by
    rw [he,trace_mul_cycle,hu,Matrix.one_mul]
    simp [D,Complex.re_sum]
  have hn : (A.trace.re • (1 : Mat n m) - D).PosSemidef := by
    have e : A.trace.re • (1 : Mat n m) - D =
        diagonal (fun i => ((A.trace.re-d i : ℝ):ℂ)) := by
      ext i j : 2
      by_cases h : i=j
      · subst j; simp [D,Complex.real_smul]
      simp [D,h]
    rw [e]
    apply posSemidef_diagonal_iff.mpr
    intro i
    exact_mod_cast sub_nonneg.mpr (show d i ≤ A.trace.re by
      rw [ht]
      exact Finset.single_le_sum (f:=d) (fun j _ => h0 j) (Finset.mem_univ _))
  have h := hn.mul_mul_conjTranspose_same U
  rw [mul_sub,Matrix.mul_smul,Matrix.mul_one,sub_mul,Matrix.smul_mul,uu,← he] at h
  exact h

theorem third {W P : Mat n m} {a q : ℝ}
    (hP : P ∈ Effects n m) (hs : P*P=P) (hc : W*P=P*W)
    (ht : (W*P).trace.re = -q) (ha : 0 ≤ a)
    (hb : (W + a • (1 : Mat n m)).PosSemidef) :
    q ≤ 3*a ∧ (-(W*P) - (q-2*a) • P).PosSemidef := by
  let C := W*P + a • P
  have he : P*(W+a • (1 : Mat n m))*Pᴴ = C := by
    rw [hP.1.isHermitian.eq,mul_add,← hc,Matrix.mul_smul,mul_one,add_mul,
      Matrix.mul_assoc,hs,Matrix.smul_mul,hs]
  have hp := hb.mul_mul_conjTranspose_same P
  rw [he] at hp
  have htC : C.trace.re ≤ 3*a-q := by
    rw [show C=W*P+a • P from rfl,trace_add,trace_smul,Complex.add_re,ht,
      Complex.real_smul,Complex.re_ofReal_mul]
    linarith only [mul_le_mul_of_nonneg_left hP.2.2 ha]
  refine ⟨sub_nonneg.mp ((Complex.nonneg_iff.mp hp.trace_nonneg).1.trans htC),?_⟩
  have h := (trace_bound hp).mul_mul_conjTranspose_same P
  have hC : P*C*P=C := by
    unfold C
    rw [mul_add,← Matrix.mul_assoc,← hc,Matrix.mul_assoc,hs,Matrix.mul_smul,hs,
      add_mul,Matrix.mul_assoc,hs,Matrix.smul_mul,hs]
  rw [hP.1.isHermitian.eq,mul_sub,sub_mul,hC,Matrix.mul_smul,mul_one,Matrix.smul_mul,hs] at h
  have h' := h.add (hP.1.smul (sub_nonneg.mpr htC))
  convert h' using 1
  unfold C
  module

end Budget
end OpenQuantumProblem15
end
