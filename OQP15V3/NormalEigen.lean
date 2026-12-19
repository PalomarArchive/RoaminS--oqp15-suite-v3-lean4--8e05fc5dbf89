module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.PPTCases

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace NormalStep

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem eigen_pair (A : Matrix ι ι ℂ) [Nonempty ι] (hn : Aᴴ * A = A * Aᴴ) :
    ∃ (ev : ℂ) (z : ι → ℂ), z ≠ 0 ∧ A *ᵥ z = ev • z ∧ Aᴴ *ᵥ z = star ev • z := by
  obtain ⟨t,ht⟩ := Module.End.exists_eigenvalue A.mulVecLin
  obtain ⟨z,hz⟩ := ht.exists_hasEigenvector
  have he : A *ᵥ z = t • z := hz.apply_eq_smul
  refine ⟨t,z,hz.2,he,?_⟩
  let B := A-t • 1
  have hb : B *ᵥ z = 0 := by
    rw [show B=A-t • 1 by rfl,sub_mulVec,smul_mulVec,one_mulVec,he,sub_self]
  have hs : Bᴴ*B=B*Bᴴ := by
    unfold B
    simp only [conjTranspose_sub,conjTranspose_smul,conjTranspose_one,
      Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one,hn,
      smul_sub,smul_smul,mul_comm (star t) t]
    abel
  have hc : Bᴴ *ᵥ z = 0 := by
    apply (self_mul_conjTranspose_mulVec_eq_zero B z).mp
    rw [← hs,← mulVec_mulVec,hb,mulVec_zero]
  rw [show B=A-t • 1 by rfl,conjTranspose_sub,conjTranspose_smul,
    conjTranspose_one,sub_mulVec,smul_mulVec,one_mulVec] at hc
  exact sub_eq_zero.mp hc

noncomputable def col (x : ι → ℂ) : Matrix ι Unit ℂ := fun i _ => x i
noncomputable def corner (b : ℂ) : Matrix Unit Unit ℂ := fun _ _ => b

noncomputable def block (B : Matrix ι ι ℂ) (x y : ι → ℂ) (b : ℂ) :=
  fromBlocks B (col x) (col y)ᴴ (corner b)

omit [DecidableEq ι] in
theorem block_normal {B : Matrix ι ι ℂ} {x y : ι → ℂ} {b : ℂ}
    (ht : B*Bᴴ+vecMulVec x (star x) = Bᴴ*B+vecMulVec y (star y))
    (hl : star x ⬝ᵥ x = star y ⬝ᵥ y)
    (hu : Bᴴ *ᵥ x+b • y = B *ᵥ y+star b • x) :
    (block B x y b)ᴴ * block B x y b = block B x y b * (block B x y b)ᴴ := by
  have h (z : ι → ℂ) : col z * (col z)ᴴ = vecMulVec z (star z) := by
    ext i j : 2
    simp [Matrix.mul_apply,col,vecMulVec_apply]
  have he : Bᴴ*col x + col y * corner b = B*col y + col x * (corner b)ᴴ := by
    ext i j : 2
    simpa [Matrix.mul_apply,col,corner,mulVec,dotProduct,mul_comm] using congrFun hu i
  have he' := congrArg conjTranspose he
  simp only [conjTranspose_add,conjTranspose_mul,conjTranspose_conjTranspose] at he'
  unfold block
  rw [fromBlocks_conjTranspose,conjTranspose_conjTranspose,fromBlocks_multiply,fromBlocks_multiply,
    h,h,ht,he,he']
  congr 1
  ext i j : 2
  simpa [Matrix.mul_apply,col,corner,dotProduct,mul_comm] using
    congrArg (fun z : ℂ => z+star b*b) hl

theorem solve {B : Matrix ι ι ℂ} {x y : ι → ℂ} {b : ℂ} (hx : x ≠ 0)
    (ht : B*Bᴴ+vecMulVec x (star x) = Bᴴ*B+vecMulVec y (star y))
    (hl : star x ⬝ᵥ x = star y ⬝ᵥ y)
    (hu : Bᴴ *ᵥ x+b • y = B *ᵥ y+star b • x) :
    ∃ (z : ι → ℂ) (t a : ℂ), z ≠ 0 ∧
      B *ᵥ z+t • x=a • z ∧ Bᴴ *ᵥ z+t • y=star a • z := by
  obtain ⟨a,v,hv,hv1,hv2⟩ := eigen_pair _ (block_normal ht hl hu)
  let z := v ∘ Sum.inl
  let t := v (.inr ())
  have h₁ : B *ᵥ z+t • x=a • z := by
    rw [block,fromBlocks_mulVec] at hv1
    funext i
    simpa [col,mulVec,dotProduct,t,z,mul_comm] using congrFun hv1 (.inl i)
  have h₂ : Bᴴ *ᵥ z+t • y=star a • z := by
    rw [block,fromBlocks_conjTranspose,conjTranspose_conjTranspose,fromBlocks_mulVec] at hv2
    funext i
    simpa [col,mulVec,dotProduct,t,z,mul_comm] using congrFun hv2 (.inl i)
  refine ⟨z,t,a,?_,h₁,h₂⟩
  intro hz
  rw [hz,mulVec_zero,zero_add,smul_zero] at h₁
  have ht0 := (smul_eq_zero.mp h₁).resolve_right hx
  apply hv
  funext k
  rcases k with i|⟨⟩
  · exact congrFun hz i
  · exact ht0

end NormalStep
end OpenQuantumProblem15
