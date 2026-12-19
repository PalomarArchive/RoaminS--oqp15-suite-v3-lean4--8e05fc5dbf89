module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.JointTail
public import OQP15V3.RankTwoBase
public import OQP15V3.Band

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.JointTest
open PurityContact Blocks MinorCost GurvitsBarnum.Contr Finset
variable {n m : ℕ} {R W : State n m} {o : Fin n} {b : Fin m}

noncomputable def target (R : State n m) (o : Fin n) (b : Fin m) (H : ℝ) :=
  ((1+H):ℝ) • axis (o,b) - ff R o b

theorem target_head (R : State n m) (o : Fin n) (b : Fin m) (H : ℝ) :
    target R o b H (o,b) = (↑(1+H):ℂ) := by
  simp [target,axis,ff,Complex.real_smul]

theorem target_size (R : State n m) (o : Fin n) (b : Fin m) (H : ℝ) :
    vn (target R o b H)^2 = (1+H)^2+vn (ff R o b)^2 := by
  have hh : star (axis (o,b)) ⬝ᵥ ff R o b=0 :=
    (axis_ip (o,b) (ff R o b)).trans (by simp [ff])
  have hg : star (ff R o b) ⬝ᵥ axis (o,b)=0 := by
    rw [Kondra.dot_flip,hh,star_zero]
  have h : star (axis (o,b)) ⬝ᵥ axis (o,b)=1 := (axis_ip _ _).trans (by simp [axis])
  rw [vn_sq,target,star_sub,star_smul,star_trivial (1+H)]
  simp only [sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,h,hh,hg,
    smul_zero,sub_zero,Complex.real_smul,Complex.sub_re,Complex.re_ofReal_mul,Complex.one_re,
    Complex.zero_re,← vn_sq]
  ring

theorem target_pay (hr : R.PosSemidef) {H : ℝ} (h : 0 ≤ H) (hR : F2 (err R (o,b)) ≤ H^2) :
    let y := target R o b H
    (ip y (R *ᵥ y)).re ≤ (1+H)*((1+H)*val R (o,b)-vn (ff R o b)^2) := by
  have e := ff_ip R o b
  have he := adj_ip hr.isHermitian (axis (o,b)) (ff R o b)
  rw [e,Complex.star_def,Complex.conj_ofReal] at he
  have hu := test_upper _ h hR (ff R o b) (by simp [ff])
  have hd : (ip (axis (o,b)) (R *ᵥ axis (o,b))).re=val R (o,b) := by
    rw [axis_ip,axis_apply];rfl
  unfold ip at e he hu hd
  dsimp only [target,ip]
  rw [star_sub,star_smul,star_trivial (1+H)]
  simp only [mulVec_sub,Matrix.mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,e,he,Complex.sub_re,Complex.real_smul,Complex.re_ofReal_mul,
    Complex.ofReal_re,hd]
  linarith only [hu]

theorem direct_le (hr : R.PosSemidef) {H : ℝ} (h : 0 ≤ H) (hR : F2 (err R (o,b)) ≤ H^2) :
    vn (ff R o b)^2 ≤ (1+H)*val R (o,b) := by
  have h0 := (Complex.nonneg_iff.mp
    (hr.dotProduct_mulVec_nonneg (target R o b H))).1
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (h0.trans (target_pay hr h hR)) (by positivity))

end OpenQuantumProblem15.JointTest
