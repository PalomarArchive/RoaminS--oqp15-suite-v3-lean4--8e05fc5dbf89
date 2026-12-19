module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Classify
public import OQP15V3.SpillGrid

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Repair
open Compress PurityContact
variable {n m : ℕ} {W : State n m}


variable {o : Fin n} {b : Fin m}
noncomputable def tensor (W : State n m) (o : Fin n) (b : Fin m) :=
  piece (rev W) b b ⊗ₖ piece W o o

noncomputable def col (W : State n m) (o : Fin n) (b : Fin m) :=
  W *ᵥ Pair.prod (axis o) (axis b)

noncomputable def rank (W : State n m) (o : Fin n) (b : Fin m) :=
  vecMulVec (col W o b) (star (col W o b))

theorem col_apply (W : State n m) (o : Fin n) (b : Fin m) (p) :
    col W o b p = W p (o,b) := by
  simp [col,Pair.prod,axis,Pi.single_apply,mulVec,dotProduct,Fintype.sum_prod_type,
    mul_ite]

theorem rank_eval (hw : W.IsHermitian) (o : Fin n) (b : Fin m) (x y) :
    (L (rank W o b) x y x y).re = ‖L W (axis o) (axis b) x y‖^2 := by
  rw [rank,dyad_L,col,norm2]
  change (L W x y (axis o) (axis b)*star (L W x y (axis o) (axis b))).re = _
  rw [← adj hw (axis o) (axis b) x y,star_star,Complex.star_def,Complex.conj_mul',
    ← Complex.ofReal_pow,Complex.ofReal_re]

theorem slice_eval (W : State n m) (o : Fin n) (y : Fin m → ℂ) :
    L W (axis o) y (axis o) y = star y ⬝ᵥ piece W o o *ᵥ y := by
  rw [same]
  simp [eval,axis,Pi.single_apply,mul_ite,ite_smul,apply_ite (star : ℂ → ℂ)]

theorem tensor_eval (hw : IsProductPositive W) (o : Fin n) (b : Fin m) (x y) :
    (L (tensor W o b) x y x y).re =
      (L W x (axis b) x (axis b)).re*(L W (axis o) y (axis o) y).re := by
  let A := piece (rev W) b b
  let B := piece W o o
  have he : L (tensor W o b) x y x y = (star x ⬝ᵥ A *ᵥ x)*(star y ⬝ᵥ B *ᵥ y) := by
    rw [L,tensor]
    simp only [Pair.prod,mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,
      Pi.star_apply,star_mul,A,B]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_mul_mul_comm (star (x i)) _ (star (y j)),Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h := (Complex.nonneg_iff.mp ((piece_pos hw o).dotProduct_mulVec_nonneg y)).2
  rw [he,← rev_L W x (axis b),slice_eval,slice_eval,Complex.mul_re]
  unfold A B
  rw [← h,mul_zero,sub_zero]

end OpenQuantumProblem15.Repair
