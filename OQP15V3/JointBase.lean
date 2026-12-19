module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.CorrectorTrace
public import OQP15V3.RankTwoBase
public import OQP15V3.Band

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.JointTest
open PurityContact Blocks MinorCost GurvitsBarnum.Contr Finset
variable {n m : ℕ} {R W : State n m} {o : Fin n} {b : Fin m}

abbrev Slot (n m : ℕ) := Fin n × Fin m

noncomputable def axis (p : Slot n m) : Vec n m := Pi.single p 1
noncomputable def E (p : Slot n m) := vecMulVec (axis p) (star (axis p))

noncomputable def ip (x y : Vec n m) := star x ⬝ᵥ y
noncomputable def val (W : State n m) (p : Slot n m) := (W p p).re

theorem axis_ip (p : Slot n m) (y : Vec n m) : ip (axis p) y = y p := by
  simp [axis,ip,dotProduct,Pi.single_apply,apply_ite (star : ℂ → ℂ)]

theorem axis_apply (p : Slot n m) (R : State n m) (i) :
    (R *ᵥ axis p) i = R i p := by simp [axis,mulVec,dotProduct,Pi.single_apply,mul_ite]

theorem flip_ip (x y : Vec n m) : ip x y = star (ip y x) := Kondra.dot_flip x y
theorem self_ip (x : Vec n m) : ip x x = ((vn x ^2:ℝ):ℂ) := star_dot_self_eq x

theorem adj_ip (hw : W.IsHermitian) (x y : Vec n m) :
    ip x (W *ᵥ y) = star (ip y (W *ᵥ x)) := by
  rw [flip_ip,ip,star_mulVec,hw.eq,ip,dotProduct_mulVec]

theorem dy (x y z : Vec n m) :
    vecMulVec x (star y) *ᵥ z = ip y z • x := by
  funext i
  simp only [ip,mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem tr_dy (W : State n m) (x y : Vec n m) :
    (W * vecMulVec x (star y)).trace = ip y (W *ᵥ x) := by
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]; rfl

theorem tr_E (W : State n m) (p) : (W * E p).trace = W p p := by
  rw [E,tr_dy,axis_ip,axis_apply]

theorem E_tr (p : Slot n m) : (E p).trace = 1 := by
  simpa using tr_E (1 : State n m) p

theorem E_eq (p : Slot n m) : E p * E p = E p := by
  rw [E,mul_vecMulVec,dy,axis_ip,show axis p p=1 by simp [axis],one_smul]

theorem E_h (p : Slot n m) : (E p).IsHermitian :=
  (posSemidef_vecMulVec_self_star _).isHermitian

theorem coord (x : Vec n m) (p : Slot n m) (hx : x p=0) :
    E p *ᵥ x = 0 := by rw [E,dy,axis_ip,hx,zero_smul]

theorem diag_real (hw : W.IsHermitian) (p) : W p p = (val W p:ℂ) := by
  have h := congrArg Complex.im (hw.apply p p)
  simp only [Complex.star_def,Complex.conj_im] at h
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

theorem vn_sum (x : Vec n m) : vn x^2 = ∑ p, ‖x p‖^2 := by
  simp only [vn_sq,dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_mul',
    ← Complex.ofReal_pow,Complex.re_sum,Complex.ofReal_re]

theorem hsq (hw : W.IsHermitian) : (W*W).trace.re = F2 W := by
  rw [← F2_trace,hw.eq]

theorem dy_norm (x : Vec n m) :
    F2 (vecMulVec x (star x)) = (vn x^2)^2 := by
  simp only [F2,vecMulVec_apply,norm_mul,Pi.star_apply,norm_star,mul_pow,← Finset.mul_sum,
    ← Finset.sum_mul,vn_sum]
  ring

theorem inner_le (A B : State n m) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : F2 A ≤ a^2) (hB : F2 B ≤ b^2) : |(A*B).trace.re| ≤ a*b := by
  apply (Complex.abs_re_le_norm _).trans
  apply le_of_sq_le_sq _ (mul_nonneg ha hb)
  rw [mul_pow]
  exact (Bridge.norm_trace_mul_sq_le _ _).trans
    (mul_le_mul hA hB (F2_nn _) (sq_nonneg _))

end OpenQuantumProblem15.JointTest
