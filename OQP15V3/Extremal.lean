module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.BPDuality
public import OQP15V3.Compactness

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Budget
open PurityContact

variable {n m : ℕ}

def Effects (n m : ℕ) : Set (Mat n m) :=
  {P | P.PosSemidef ∧ (1-P).PosSemidef ∧ P.trace.re ≤ 3}

theorem compact_effects : IsCompact (Effects n m) := by
  let B : Set (Mat n m) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0:ℂ) 3
  have hb : IsCompact B := isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply hb.of_isClosed_subset
  · exact closed_psd.inter ((closed_psd.preimage (continuous_const.sub continuous_id)).inter
      (isClosed_le (Complex.continuous_re.comp cont_trace) continuous_const))
  intro P hp i _ j _
  rw [Metric.mem_closedBall,dist_zero_right]
  have hw : IsProductPositive P :=
    ⟨hp.1.isHermitian,GurvitsBarnum.IsBlockPositive.of_posSemidef hp.1⟩
  have h := bp_frobenius_sq_le_trace_sq P hw
  rw [Bridge.re_trace_mul_self hw.1] at h
  have hi := Finset.single_le_sum (s := Finset.univ) (f := fun a => ∑ b, ‖P a b‖^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hj := Finset.single_le_sum (s := Finset.univ) (f := fun b => ‖P i b‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have ht := (Complex.nonneg_iff.mp hp.1.trace_nonneg).1
  nlinarith [hj.trans (hi.trans h),hp.2.2]

theorem normalized {V : Mat n m} (hv : IsProductPositive V) :
    V = 0 ∨ ∃ W : Mat n m, IsProductPositive W ∧ W.trace.re = 1 ∧
      0 < V.trace.re ∧ V = V.trace.re • W := by
  have ht := GurvitsBarnum.Witness.trace_re_nonneg_of_blockPositive
    (fun _ hφ h1 => GurvitsBarnum.contractionBound_of_isPositiveMap hφ h1) hv.1 hv.2
  rcases ht.eq_or_lt with he|hp
  · left
    have h := bp_frobenius_sq_le_trace_sq V hv
    rw [Bridge.re_trace_mul_self hv.1,← he] at h
    ext i j : 2
    have hi := Finset.single_le_sum (s := Finset.univ) (f := fun a => ∑ b, ‖V a b‖^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hj := Finset.single_le_sum (s := Finset.univ) (f := fun b => ‖V i b‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    exact norm_eq_zero.mp (by nlinarith [hj.trans (hi.trans h)])
  right
  refine ⟨V.trace.re⁻¹ • V,⟨?_,?_⟩,?_,hp,?_⟩
  · rw [IsHermitian,conjTranspose_smul,hv.1.eq,star_trivial]
  · intro a b
    rw [Matrix.smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul]
    exact mul_nonneg (inv_nonneg.mpr ht) (hv.2 a b)
  · rw [trace_smul,Complex.real_smul,Complex.re_ofReal_mul,inv_mul_cancel₀ hp.ne']
  · rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]

theorem extremal (h : ¬ Three n m) :
    ∃ (W P : Mat n m) (q : ℝ), IsProductPositive W ∧ W.trace.re = 1 ∧
      P ∈ Effects n m ∧ 1 < q ∧ (W*P).trace.re = -q ∧
      ∀ V : Mat n m, IsProductPositive V → ∀ Q ∈ Effects n m,
        0 ≤ q * V.trace.re + (V*Q).trace.re := by
  unfold Three at h
  push Not at h
  obtain ⟨V,hv,Q,hq,hc,ht,hneg⟩ := h
  rw [mul_add,mul_one,trace_add,Complex.add_re] at hneg
  rcases normalized hv with he|⟨X,hx,hxt,hp,he⟩
  · simp [he] at hneg
  have hQ : Q ∈ Effects n m := ⟨hq,hc,ht⟩
  let f : Mat n m × Mat n m → ℝ := fun p => (p.1*p.2).trace.re
  have cf : Continuous f :=
    Complex.continuous_re.comp (cont_trace.comp (continuous_fst.mul continuous_snd))
  obtain ⟨⟨W,P⟩,⟨⟨hw,hwt⟩,heP⟩,hf⟩ :=
    (compact_bp.prod compact_effects).exists_isMinOn
      ⟨(X,Q),⟨hx,hxt⟩,hQ⟩ cf.continuousOn
  have lower (Y : Mat n m) (hy : IsProductPositive Y) (hy1 : Y.trace.re=1)
      (S : Mat n m) (hs : S ∈ Effects n m) :
      (W*P).trace.re ≤ (Y*S).trace.re := hf (a := (Y,S)) ⟨⟨hy,hy1⟩,hs⟩
  refine ⟨W,P,-(W*P).trace.re,hw,hwt,heP,?_,by rw [neg_neg],?_⟩
  · have eq : (V*Q).trace.re = V.trace.re*(X*Q).trace.re := by
      conv_lhs => rw [he,Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [eq,hneg,mul_le_mul_of_nonneg_left (lower X hx hxt Q hQ) hp.le]
  intro Z hz S hs
  rcases normalized hz with ez|⟨Y,hy,hy1,hz0,ez⟩
  · simp [ez]
  have eq : (Z*S).trace.re = Z.trace.re*(Y*S).trace.re := by
    conv_lhs => rw [ez,Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
  linarith only [eq,mul_le_mul_of_nonneg_left (lower Y hy hy1 S hs) hz0.le]

theorem local_bp {W : State n m} (hw : IsProductPositive W)
    (U : Matrix (Fin n) (Fin n) ℂ) :
    let V := U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
    IsProductPositive (Vᴴ * W * V) := by
  let V := U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  change IsProductPositive (Vᴴ * W * V)
  refine ⟨?_,?_⟩
  · rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,
      hw.1.eq,conjTranspose_conjTranspose,Matrix.mul_assoc]
  intro a b
  let x := GurvitsBarnum.kroneckerVec a b
  have he : V *ᵥ x = GurvitsBarnum.kroneckerVec (U *ᵥ a) b := by
    funext ⟨i,j⟩
    simp [V,x,GurvitsBarnum.kroneckerVec,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,
      mul_ite,ite_mul,Finset.sum_mul,mul_assoc]
  change 0 ≤ (star x ⬝ᵥ ((Vᴴ * W * V) *ᵥ x)).re
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    ← star_mulVec,he]
  exact hw.2 _ _


theorem stationary {W P : Mat n m} {q : ℝ} (hw : IsProductPositive W)
    (ht : W.trace.re = 1) (he : (W*P).trace.re = -q)
    (hf : ∀ V : Mat n m, IsProductPositive V → 0 ≤ q * V.trace.re + (V*P).trace.re)
    (B : Matrix (Fin n) (Fin n) ℂ) :
    let D := B ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
    q * (Dᴴ*W + W*D).trace.re + ((Dᴴ*W + W*D)*P).trace.re = 0 := by
  let D := B ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  let X := Dᴴ*W + W*D
  let Y := Dᴴ*W*D
  let b := q * X.trace.re + (X*P).trace.re
  have hh : b / 2 = 0 := by
    apply ThreeBudget.stationarity (q * Y.trace.re + (Y*P).trace.re)
    intro t
    have hu := local_bp hw (1 + t • B)
    have hD : ((1 + t • B) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) = 1 + t • D := by
      rw [add_kronecker,one_kronecker_one,smul_kronecker]
    dsimp only at hu
    rw [hD] at hu
    have hid : (1 + t • D)ᴴ * W * (1 + t • D) = W + t • X + t^2 • Y := by
      simp only [X,Y,conjTranspose_add,conjTranspose_one,conjTranspose_smul,star_trivial,
        add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul]
      module
    rw [hid] at hu
    have hn := hf _ hu
    simp only [add_mul,Matrix.smul_mul,trace_add,trace_smul,Complex.add_re,Complex.real_smul,
      Complex.re_ofReal_mul,ht,he] at hn
    unfold b
    linarith only [hn]
  exact (div_eq_zero_iff.mp hh).resolve_right (by norm_num)

end Budget
end OpenQuantumProblem15
end
