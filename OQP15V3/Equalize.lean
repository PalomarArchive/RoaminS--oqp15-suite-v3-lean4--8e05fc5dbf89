module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Blocks
public import OQP15V3.Design

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.MinorCost
open PurityContact Blocks GurvitsBarnum.Contr
variable {m : ℕ} {u v w : Fin m → ℂ}

open Design

theorem phase_average (H : Sq m) :
    ∑ a : Labels (Fin m), star (z a) ⬝ᵥ H *ᵥ z a =
      (Fintype.card (Labels (Fin m)):ℂ) * H.trace := by
  let f (i j : Fin m) (a : Labels (Fin m)) := H i j * (z a j * star (z a i))
  have he (a : Labels (Fin m)) :
      star (z a) ⬝ᵥ H *ᵥ z a = ∑ i, ∑ j, f i j a := by
    simp only [dotProduct,mulVec,Pi.star_apply,Finset.mul_sum,f]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [he]
  rw [Finset.sum_comm]
  have h (i) : ∑ a, ∑ j, f i j a = ∑ j, ∑ a, f i j a := Finset.sum_comm
  simp_rw [h]
  simp only [f,← Finset.mul_sum,second]
  simp [Matrix.trace,mul_comm,Finset.mul_sum]

theorem equalize (H : Sq m) (hh : H.IsHermitian) (ht : H.trace.re=0) :
    ∃ r : Labels (Fin m) → Fin m → ℂ,
      (∀ a, (star (r a) ⬝ᵥ H *ᵥ r a).re=0) ∧
      ∀ X : Sq m, ∑ a, (star (r a) ⬝ᵥ X *ᵥ r a).re =
        (Fintype.card (Labels (Fin m)):ℝ) * X.trace.re := by
  obtain ⟨U,d,hu,he⟩ := exists_cdiag_of_isHermitian hh
  let D := diagonal (fun i => (d i:ℂ))
  change H = U * D * star U at he
  rw [star_eq_conjTranspose] at he
  have ht' : D.trace.re=0 := by rwa [he,trace_mul_cycle,hu,one_mul] at ht
  have hu' : U*Uᴴ=1 := mem_unitaryGroup_iff.mp (mem_unitaryGroup_iff'.mpr hu)
  have e (X : Sq m) (a : Labels (Fin m)) :
      star (U *ᵥ z a) ⬝ᵥ X *ᵥ (U *ᵥ z a) = star (z a) ⬝ᵥ (Uᴴ*X*U) *ᵥ z a := by
    rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc]
  refine ⟨fun a => U *ᵥ z a,?_,?_⟩
  · intro a
    rw [e,he,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,one_mul,Matrix.mul_assoc,hu,mul_one]
    have h (i : Fin m) : star (z a i)*((d i:ℂ)*z a i)=(d i:ℂ) := by
      rw [mul_comm,mul_assoc,show z a i * star (z a i)=1 from Design.unit _,mul_one]
    simp only [D,mulVec_diagonal,dotProduct,Pi.star_apply,h]
    simpa only [D,trace_diagonal] using ht'
  intro X
  simp only [e,← Complex.re_sum,phase_average]
  rw [trace_mul_cycle,hu',one_mul,← Complex.ofReal_natCast,Complex.re_ofReal_mul]

end OpenQuantumProblem15.MinorCost
