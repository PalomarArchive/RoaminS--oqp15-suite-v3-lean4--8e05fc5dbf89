module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.ClassBase

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ}

theorem rank_of_defect {A : Matrix (Fin m) (Fin m) ℂ}
    (ha : A.PosSemidef) (hz : (defect A A).re ≤ 0) : A.rank ≤ 1 := by
  classical
  obtain ⟨V,d,hV,he⟩ := GurvitsBarnum.Contr.exists_cdiag_of_isHermitian ha.isHermitian
  let D := diagonal (fun i => (d i:ℂ))
  have hu : V ∈ unitaryGroup _ ℂ := mem_unitaryGroup_iff'.mpr hV
  change A = V * D * star V at he
  have ee : Vᴴ * A * V = D := by
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hV,Matrix.one_mul,
      Matrix.mul_assoc,mem_unitaryGroup_iff'.mp hu,Matrix.mul_one]
  have hD := ha.conjTranspose_mul_mul_same V
  rw [ee] at hD
  have lo (i) : 0 ≤ d i := by
    simpa [D] using (Complex.nonneg_iff.mp (hD.diag_nonneg (i:=i))).1
  have ht : A.trace = ((∑ i, d i:ℝ):ℂ) := by
    rw [he,trace_mul_cycle,mem_unitaryGroup_iff'.mp hu,Matrix.one_mul]
    simp [D]
  rw [defect,ht,he,Bridge.trace_conj_mul_conj hu] at hz
  have hh : (D*D).trace.re = ∑ i, d i*d i := by
    unfold D
    rw [diagonal_mul_diagonal,trace_diagonal]
    simp only [Complex.re_sum,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [Complex.sub_re,← Complex.ofReal_mul,Complex.ofReal_re,hh,Finset.sum_mul,
    ← Finset.sum_sub_distrib] at hz
  have hl (i) : 0 ≤ d i * (∑ j, d j) - d i * d i :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f:=d) (fun j _ => lo j) (Finset.mem_univ i)) (lo i))
  have hi (i j) (hij : i ≠ j) : d i*d j = 0 := by
    have hu' := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun i => d i*(∑ j, d j)-d i*d i) (fun i _ => hl i) (Finset.mem_univ i)
    have he' : d i+d j ≤ ∑ j, d j := by
      have hh' := Finset.sum_le_sum_of_subset_of_nonneg (f:=d)
        (Finset.subset_univ ({i,j} : Finset _)) (fun k _ _ => lo k)
      simpa [hij] using hh'
    apply le_antisymm _ (mul_nonneg (lo _) (lo _))
    linarith only [hu'.trans hz,mul_le_mul_of_nonneg_left he' (lo i)]
  rw [he]
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
  unfold D
  rw [rank_diagonal]
  let S := {i // (d i:ℂ) ≠ 0}
  have hs : Subsingleton S := by
    constructor
    intro i j
    apply Subtype.ext
    by_contra hne
    exact (mul_ne_zero (show d i.val ≠ 0 by simpa using i.property)
      (show d j.val ≠ 0 by simpa using j.property)) (hi _ _ hne)
  exact Fintype.card_le_one_iff_subsingleton.mpr hs

theorem equality_rank {W : State n m} (hw : IsProductPositive W) (ht : W.trace = 1)
    (he : (W*W).trace.re = 1) (x : Fin n → ℂ) (hx : star x ⬝ᵥ x = 1) :
    (eval W x).rank ≤ 1 := by
  have hn : Nonempty (Fin n) := by
    by_contra! h
    simp [dotProduct] at hx
  obtain ⟨i⟩ := hn
  apply rank_of_defect (psd hw x)
  simpa [he] using rotated hw ht i x hx

end Compress
end OpenQuantumProblem15
