module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Pair
public import OQP15V3.Tangent
public import OQP15V3.Align

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
def rankOne {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => v i * star (v j)

noncomputable def canonicalVec1 (i : Fin 3 × Fin 3) : ℂ :=
  match i.1.val, i.2.val with
  | 0, 1 => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  | 1, 0 => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  | _, _ => 0

noncomputable def canonicalVec2 (i : Fin 3 × Fin 3) : ℂ :=
  match i.1.val, i.2.val with
  | 0, 2 => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  | 2, 0 => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  | _, _ => 0

noncomputable def canonicalWitnessVec (i : Fin 3 × Fin 3) : ℂ :=
  match i.1.val, i.2.val with
  | 0, 0 => ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  | 1, 1 => (-(1 / 2 : ℝ) : ℂ)
  | 2, 2 => (-(1 / 2 : ℝ) : ℂ)
  | _, _ => 0

noncomputable def canonicalSupportingWitness : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  partialTranspose (rankOne canonicalWitnessVec)


open PurityContact
variable {n m : ℕ}

namespace PurityContact
theorem mass (v : Vec n m) : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Bridge.trace_vecMulVec_self_star,trace_vecMulVec,dotProduct_comm]

theorem normalize {v : Vec n m} (hv : v ≠ 0) :
    ∃ c : ℝ, star (c • v) ⬝ᵥ (c • v) = 1 := by
  let s := ∑ i, ‖v i‖^2
  have hs : 0 < s := Bridge.sum_norm_sq_pos hv
  refine ⟨(Real.sqrt s)⁻¹,?_⟩
  rw [star_smul,star_trivial,smul_dotProduct,dotProduct_smul,mass,
    Complex.real_smul,Complex.real_smul,← mul_assoc,← sq,← Complex.ofReal_pow,
    inv_pow,Real.sq_sqrt hs.le]
  exact_mod_cast inv_mul_cancel₀ hs.ne'

theorem pt_product (R : State n m) (a : Fin n → ℂ) (b : Fin m → ℂ) :
    star (Pair.prod a b) ⬝ᵥ (partialTranspose R *ᵥ Pair.prod a b) =
    star (Pair.prod a (star b)) ⬝ᵥ (R *ᵥ Pair.prod a (star b)) := by
  simp only [Pair.prod,partialTranspose,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Pi.star_apply,star_mul,star_star,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Finset.sum_comm (f:=fun j k =>
    ∑ l, b j * star (a i) * (R (i,j) (k,l) * (a k * star (b l))))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring


end PurityContact
namespace Maximal
noncomputable def proj (x : Vec n m) : State n m := vecMulVec x (star x)
structure Frame (e X : Vec n m) : Prop where
  le : star e ⬝ᵥ e = 1
  ri : star X ⬝ᵥ X = 1
  lr : star e ⬝ᵥ X = 0
  rl : star X ⬝ᵥ e = 0

theorem proj_conj (v : Vec n m) (U : State n m) :
    U * proj v * star U = proj (U *ᵥ v) := by
  rw [proj,proj,mul_vecMulVec,vecMulVec_mul,star_mulVec]
  rfl

theorem proj_hermitian (v : Vec n m) : (proj v).IsHermitian :=
  (posSemidef_vecMulVec_self_star v).isHermitian

theorem pt_hermitian {W : State n m} (hw : W.IsHermitian) : (partialTranspose W).IsHermitian := by
  ext i j : 2
  exact hw.apply (i.1,j.2) (j.1,i.2)


end Maximal

namespace OrbitVariation
variable {U : State n m}
theorem move_inner (hU : U ∈ unitaryGroup _ ℂ) (x y) :
    star (U *ᵥ x) ⬝ᵥ U *ᵥ y = star x ⬝ᵥ y := by
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,
    show Uᴴ*U = 1 from mem_unitaryGroup_iff'.mp hU,one_mulVec]


end OrbitVariation

namespace Kondra
theorem dot_flip (x y : Vec n m) : star x ⬝ᵥ y = star (star y ⬝ᵥ x) := by
  simp only [dotProduct,star_sum,Pi.star_apply,star_mul,star_star]


end Kondra

namespace Schmidt
open Compress
theorem rev_mul (H R : State n m) : rev (H*R) = rev H * rev R := by
  ext i j : 2
  exact ((Equiv.prodComm _ _).sum_comp (fun k => H i.swap k * R k j.swap)).symm

theorem rev_trace (R : State n m) : (rev R).trace = R.trace :=
  (Equiv.prodComm _ _).sum_comp (fun k => R k k)

noncomputable def mat (v : Vec n m) : Matrix (Fin n) (Fin m) ℂ := fun i j => v (i,j)
theorem mat_action (B : Blocks.Sq n) (C : Blocks.Sq m) (v : Vec n m) :
    mat ((B ⊗ₖ C) *ᵥ v) = B*mat v*Cᵀ := by
  ext i j : 2
  simp only [mat,mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,
    Matrix.mul_apply,transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem rotate_pair {U : State n m} (hu : U ∈ unitaryGroup _ ℂ) (W R : State n m) :
    (U*W*star U*(U*R*star U)).trace = (W*R).trace := by
  have he : U*W*star U*(U*R*star U) = U*(W*R)*star U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U,mem_unitaryGroup_iff'.mp hu,Matrix.one_mul]
  rw [he,trace_mul_cycle,mem_unitaryGroup_iff'.mp hu,one_mul]

theorem rotated_bp (B : Blocks.Sq n) (C : Blocks.Sq m) {W : State n m} (hw : IsProductPositive W) :
    IsProductPositive ((B ⊗ₖ C)*W*star (B ⊗ₖ C)) := by
  refine ⟨?_,fun a b => ?_⟩
  · rw [IsHermitian]
    change ((B ⊗ₖ C)*W*(B ⊗ₖ C)ᴴ)ᴴ = _
    rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,hw.1.eq,
      ← Matrix.mul_assoc]
    rfl
  let T := B ⊗ₖ C
  have he : Tᴴ *ᵥ Pair.prod a b = Pair.prod (Bᴴ *ᵥ a) (Cᴴ *ᵥ b) := by
    funext ⟨i,j⟩
    simp only [T,conjTranspose_kronecker,Pair.prod,mulVec,dotProduct,Fintype.sum_prod_type,
      kroneckerMap_apply,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  change 0 ≤ (star (Pair.prod a b) ⬝ᵥ ((T*W*Tᴴ) *ᵥ Pair.prod a b)).re
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    show star (Pair.prod a b) ᵥ* T = star (Tᴴ *ᵥ Pair.prod a b) by
      rw [star_mulVec,conjTranspose_conjTranspose],he]
  exact hw.2 _ _

end Schmidt

namespace RankTwo
open _root_.OpenQuantumProblem15.Maximal OrbitVariation
abbrev Mat := State 3 3
abbrev V := Vec 3 3
def Bound : Prop := ∀ W : Mat, IsProductPositive W → W.trace = 1 →
  ∀ x y : V, Frame x y →
  -(Real.sqrt 2)⁻¹ ≤ (form W x).re + (form W y).re

def Classification : Prop :=
  ∀ W : Mat, IsProductPositive W → W.trace = 1 → ∀ x y : V, Frame x y →
    (form W x).re+(form W y).re = -(Real.sqrt 2)⁻¹ →
    ∃ v : V, v ≠ 0 ∧ W = partialTranspose (proj v)


end RankTwo

end OpenQuantumProblem15
