module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.JointBase
public import OQP15V3.RankTwoBase
public import OQP15V3.Band

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.JointTest
open PurityContact Blocks MinorCost GurvitsBarnum.Contr Finset
variable {n m : ℕ} {R W : State n m} {o : Fin n} {b : Fin m}

noncomputable def err (R : State n m) (p) := R - 1 + E p

theorem err_h (hr : R.IsHermitian) (p) : (err R p).IsHermitian :=
  (hr.sub isHermitian_one).add (E_h p)

theorem norm_err {t D : ℝ} (hd : (Fintype.card (Slot n m):ℝ)=t+1)
    (hr : R.IsHermitian) (ht : R.trace.re=t) (hq : (R*R).trace.re=D+t) (p) :
    F2 (err R p) = D+2*val R p := by
  rw [← hsq (err_h hr p)]
  unfold err val
  simp only [add_mul,mul_add,sub_mul,mul_sub,mul_one,one_mul,E_eq,trace_add,trace_sub,
    trace_mul_comm (E p) R,tr_E,E_tr,trace_one,Complex.add_re,Complex.sub_re,
    Complex.one_re,Complex.natCast_re,ht,hq]
  change (Fintype.card (Fin n × Fin m):ℝ)=_ at hd
  linarith

theorem test_upper (p : Slot n m) {H : ℝ} (h : 0 ≤ H) (hR : F2 (err R p) ≤ H^2)
    (x : Vec n m) (hx : x p=0) :
    (ip x (R *ᵥ x)).re ≤ (1+H)*vn x^2 := by
  have hh := (le_abs_self _).trans (inner_le _ _ _ _ h (sq_nonneg _) hR (dy_norm x).le)
  rw [tr_dy,err,add_mulVec,sub_mulVec,one_mulVec,coord x p hx,add_zero,ip,dotProduct_sub,
    Complex.sub_re,← vn_sq] at hh
  unfold ip
  linarith only [hh]

noncomputable def ff (R : State n m) (o : Fin n) (b : Fin m) : Vec n m :=
  fun p => if p.1=o then 0 else if p.2=b then 0 else R p (o,b)

theorem ff_sz (hr : R.IsHermitian) (o : Fin n) (b : Fin m) :
    vn (ff R o b) = direct R o b := by
  apply (sq_eq_sq₀ (vn_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _),vn_sum]
  change _ = Spill.tailSum o b (fun p => ‖R (o,b) p‖^2)
  rw [← Spill.tail_restrict]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p.1=o
  · simp [ff,h]
  by_cases k : p.2=b
  · simp [ff,k]
  simp only [ff,ite_eq_right h,ite_eq_right k]
  rw [← hr.apply,norm_star]

theorem ff_ip (R : State n m) (o : Fin n) (b : Fin m) :
    ip (ff R o b) (R *ᵥ axis (o,b)) = (↑(vn (ff R o b)^2):ℂ) := by
  rw [← self_ip]
  unfold ip dotProduct
  refine sum_congr rfl fun p _ => ?_
  rw [axis_apply]
  by_cases h : p.1=o <;> by_cases k : p.2=b <;> simp [ff,h,k]

theorem direct_pt (R : State n m) (o : Fin n) (b : Fin m) :
    direct (partialTranspose R) o b = crossed R o b := rfl

theorem pt_diag (R : State n m) (p) : val (partialTranspose R) p = val R p := rfl

theorem pt_tr (R : State n m) : (partialTranspose R).trace = R.trace := rfl

end OpenQuantumProblem15.JointTest
