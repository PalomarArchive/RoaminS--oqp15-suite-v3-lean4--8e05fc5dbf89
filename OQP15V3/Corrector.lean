module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.LocalCorrection
public import OQP15V3.CornerTensor
public import OQP15V3.Blocks

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Repair
open Compress PurityContact
variable {n m : ℕ} {W : State n m}


variable {o : Fin n} {b : Fin m}
noncomputable def peak (W : State n m) (o : Fin n) (b : Fin m) :=
  (W (o,b) (o,b)).re

noncomputable def J (W : State n m) (o : Fin n) (b : Fin m) (r : ℝ) :=
  r • W + ((1+r⁻¹)/peak W o b) • tensor W o b

theorem tensor_h (hw : IsProductPositive W) (o : Fin n) (b : Fin m) :
    (tensor W o b).IsHermitian := by
  rw [tensor,IsHermitian,conjTranspose_kronecker,(piece_pos (rev_bp hw) b).isHermitian.eq,
    (piece_pos hw o).isHermitian.eq]

theorem J_bp (hw : IsProductPositive W) {r : ℝ} (hr : 0 < r) (hc : 0 < peak W o b) :
    IsProductPositive (J W o b r) := by
  refine ⟨(hw.1.smul (show IsSelfAdjoint r from star_trivial _)).add
    ((tensor_h hw o b).smul (show IsSelfAdjoint ((1+r⁻¹)/peak W o b) from star_trivial _)),?_⟩
  intro x y
  change 0 ≤ (L (J W o b r) x y x y).re
  simp only [J,L,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,
    Complex.real_smul,Complex.add_re,Complex.re_ofReal_mul]
  have h := tensor_eval hw o b x y
  unfold L at h
  rw [h]
  exact add_nonneg (mul_nonneg hr.le (hw.2 x y))
    (mul_nonneg (by positivity) (mul_nonneg (hw.2 _ _) (hw.2 _ _)))

theorem corrected (hw : IsProductPositive W) {r : ℝ} (hr : 0 < r) (hc : 0 < peak W o b) :
    IsProductPositive (W - (peak W o b)⁻¹ • rank W o b + J W o b r) := by
  have hh : (rank W o b).IsHermitian := (posSemidef_vecMulVec_self_star _).isHermitian
  refine ⟨(hw.1.sub (hh.smul (show IsSelfAdjoint (peak W o b)⁻¹ from star_trivial _))).add
    (J_bp hw hr hc).1,?_⟩
  intro x y
  change 0 ≤ (L (W - (peak W o b)⁻¹ • rank W o b + J W o b r) x y x y).re
  have he : (L W (axis o) (axis b) (axis o) (axis b)).re=peak W o b :=
    congrArg Complex.re (entry W o b o b)
  have h := local_correction hw x (axis o) y (axis b) hr (he.symm ▸ hc)
  have h1 := tensor_eval hw o b x y
  have h2 := rank_eval hw.1 o b x y
  rw [he,← h2,mul_assoc (1+r⁻¹),← h1] at h
  simp only [J,L,add_mulVec,sub_mulVec,smul_mulVec,dotProduct_add,dotProduct_sub,dotProduct_smul,
    Complex.real_smul,Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul]
  unfold L at h
  field_simp at h ⊢
  linarith only [h]

end OpenQuantumProblem15.Repair
