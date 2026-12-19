module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Frobenius

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact

abbrev State (n m : ℕ) := Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ
variable {n m : ℕ}

theorem separate (hn : 0 < n) (hm : 0 < m) {R : State n m}
    (hr : IsDensityMatrix R) (hns : ¬ IsSeparable R) :
    ∃ W : State n m, IsProductPositive W ∧ W.trace.re = 1 ∧ (W * R).trace.re < 0 := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨V,hv,hp,hneg⟩ := GurvitsBarnum.exists_blockPositive_separating hr.1.isHermitian
    (fun h => hns (Bridge.isSeparable_of_gurvitsBarnum h hr.2))
  have hv0 : 0 ≤ V.trace.re := GurvitsBarnum.Witness.trace_re_nonneg_of_blockPositive
    (fun _ hφ h1 => GurvitsBarnum.contractionBound_of_isPositiveMap hφ h1) hv hp
  have ht : 0 < V.trace.re := by
    refine lt_of_le_of_ne hv0 ?_
    intro he
    have hs := GurvitsBarnum.sum_norm_sq_le_trace_sq_of_blockPositive hv hp
    rw [← he,zero_pow (by decide : (2:ℕ) ≠ 0)] at hs
    have hc := (Bridge.norm_trace_mul_sq_le V R).trans
      (mul_nonpos_of_nonpos_of_nonneg hs (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _))
    exact (sq_pos_of_pos (norm_pos_iff.mpr (show (V*R).trace ≠ 0 from fun h =>
      by rw [h,Complex.zero_re] at hneg; exact (lt_irrefl _) hneg))).not_ge hc
  refine ⟨V.trace.re⁻¹ • V,⟨?_,?_⟩,?_,?_⟩
  · rw [IsHermitian,conjTranspose_smul,hv.eq,star_trivial]
  · intro a b
    change 0 ≤ (star (GurvitsBarnum.kroneckerVec a b) ⬝ᵥ
      (V.trace.re⁻¹ • V).mulVec (GurvitsBarnum.kroneckerVec a b)).re
    rw [Matrix.smul_mulVec,dotProduct_smul]
    simpa [Complex.real_smul] using mul_nonneg (inv_nonneg.mpr ht.le) (hp a b)
  · rw [Matrix.trace_smul,Complex.real_smul]
    simp [ht.ne']
  · rw [Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul]
    simpa using mul_neg_of_pos_of_neg (inv_pos.mpr ht) hneg

noncomputable def residual (W R : State n m) (p : ℝ) : State n m :=
  W + p • R - 1

theorem residual_identity {W R : State n m} (hw : W.trace.re = 1)
    (hr : R.trace = 1) (p : ℝ) :
    (residual W R p * residual W R p).trace.re =
      (W*W).trace.re + p^2*(R*R).trace.re + 2*p*(W*R).trace.re -
        2 - 2*p + (n:ℝ)*m := by
  have hc : (R*W).trace = (W*R).trace := trace_mul_comm _ _
  simp only [residual,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one,
    Matrix.smul_mul,Matrix.mul_smul,trace_add,trace_sub,trace_smul,trace_one,
    Fintype.card_prod,Fintype.card_fin,hc,hr,Complex.real_smul]
  simp [hw]
  ring

/-- A detecting witness near the purity sphere must nearly saturate the Frobenius
inequality and be close to the same contact matrix. The bound controls their sum. -/
theorem near (hn : 2 ≤ n) (hm : 2 ≤ m) {R : State n m} {η : ℝ}
    (hr : IsDensityMatrix R) (hns : ¬ IsSeparable R)
    (hb : (R*R).trace.re ≤ 1 / ((n:ℝ)*m-1)+η) :
    ∃ W : State n m, IsProductPositive W ∧ W.trace.re = 1 ∧ (W*R).trace.re < 0 ∧
      0 ≤ 1-(W*W).trace.re ∧
      1-(W*W).trace.re + (∑ i, ∑ j, ‖residual W R ((n:ℝ)*m-1) i j‖^2) <
        ((n:ℝ)*m-1)^2*η := by
  obtain ⟨W,hw,ht,hneg⟩ := separate (by omega : 0 < n) (by omega : 0 < m) hr hns
  refine ⟨W,hw,ht,hneg,?_,?_⟩
  · have h := bp_frobenius_sq_le_trace_sq W hw
    rw [ht,one_pow] at h
    exact sub_nonneg.mpr h
  · let p := (n:ℝ)*m-1
    have hp : 0 < p := by
      have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
      have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
      unfold p
      nlinarith
    have hH : (residual W R p).IsHermitian := by
      rw [residual,IsHermitian,conjTranspose_sub,conjTranspose_add,conjTranspose_smul,
        hw.1.eq,hr.1.isHermitian.eq,star_trivial,conjTranspose_one]
    rw [← Bridge.re_trace_mul_self hH,residual_identity ht hr.2]
    have h := mul_le_mul_of_nonneg_left hb (sq_nonneg p)
    have hdiv : p^2 * (1/p) = p := by field_simp
    change p ^ 2 * (R * R).trace.re ≤ p ^ 2 * (1 / p + η) at h
    rw [mul_add,hdiv] at h
    have hlt := mul_neg_of_pos_of_neg hp hneg
    unfold p at h hlt ⊢
    linarith only [h,hlt]

noncomputable def box (n m : ℕ) : Set (State n m) :=
  Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0:ℂ) 1

theorem compact_box : IsCompact (box n m) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _

theorem bp_box {W : State n m} (hw : IsProductPositive W) (ht : W.trace.re = 1) :
    W ∈ box n m := by
  intro i _ j _
  rw [Metric.mem_closedBall,dist_zero_right]
  have hb := bp_frobenius_sq_le_trace_sq W hw
  rw [Bridge.re_trace_mul_self hw.1,ht,one_pow] at hb
  have hi := Finset.single_le_sum (s := Finset.univ) (f := fun a => ∑ b, ‖W a b‖^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hj := Finset.single_le_sum (s := Finset.univ) (f := fun b => ‖W i b‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [hj.trans (hi.trans hb)]

theorem density_box {R : State n m} (hr : IsDensityMatrix R) : R ∈ box n m := by
  apply bp_box ⟨hr.1.isHermitian,?_⟩ (by rw [hr.2,Complex.one_re])
  intro a b
  exact (Complex.nonneg_iff.mp (hr.1.dotProduct_mulVec_nonneg _)).1

theorem cont_form (v : Fin n × Fin m → ℂ) :
    Continuous (fun R : State n m => star v ⬝ᵥ R.mulVec v) := by
  simp only [mulVec,dotProduct]
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_id : Continuous (id : State n m → _)).matrix_elem i j).mul continuous_const

theorem closed_herm : IsClosed {W : State n m | W.IsHermitian} := by
  have hc : Continuous (fun R : State n m => Rᴴ) :=
    continuous_matrix fun i j =>
      ((continuous_id : Continuous (id : State n m → _)).matrix_elem j i).star
  exact isClosed_eq hc continuous_id

theorem closed_all {α : Type*} {β : Sort*} [TopologicalSpace α] {p : α → β → Prop}
    (h : ∀ b, IsClosed {x | p x b}) : IsClosed {x | ∀ b, p x b} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem closed_bp : IsClosed {W : State n m | IsProductPositive W} := by
  have h : IsClosed {W : State n m | ∀ (a : Fin n → ℂ) (b : Fin m → ℂ),
      0 ≤ (star (fun p : Fin n × Fin m => a p.1 * b p.2) ⬝ᵥ
          W.mulVec (fun p => a p.1 * b p.2)).re} :=
    closed_all fun a => closed_all fun b =>
      isClosed_le continuous_const (Complex.continuous_re.comp (cont_form _))
  exact closed_herm.inter h

theorem cont_pt : Continuous (partialTranspose : State n m → State n m) :=
  continuous_matrix fun i j => continuous_id.matrix_elem (i.1,j.2) (j.1,i.2)

theorem cont_trace : Continuous (Matrix.trace : State n m → ℂ) :=
  continuous_finsetSum _ fun i _ => continuous_id.matrix_elem i i

theorem closed_psd : IsClosed {R : State n m | R.PosSemidef} := by
  simp only [posSemidef_iff_dotProduct_mulVec]
  have h : IsClosed {R : State n m | ∀ v, 0 ≤ star v ⬝ᵥ R.mulVec v} := by
    simp only [Complex.nonneg_iff]
    refine closed_all fun v => ?_
    exact (isClosed_le continuous_const (Complex.continuous_re.comp (cont_form v))).inter
      (isClosed_eq continuous_const (Complex.continuous_im.comp (cont_form v)))
  exact closed_herm.inter h

theorem closed_density : IsClosed {R : State n m | IsDensityMatrix R} :=
  closed_psd.inter (isClosed_eq cont_trace continuous_const)

theorem closed_appt : IsClosed {R : State n m | IsAbsolutelyPPT R} := by
  unfold IsAbsolutelyPPT
  refine closed_all fun U => ?_
  by_cases hu : U ∈ Matrix.unitaryGroup _ ℂ
  · simp only [hu,true_implies]
    have hc : Continuous (fun X : State n m => U * X * star U) :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact closed_psd.preimage (cont_pt.comp hc)
  · simp [hu]

open GurvitsBarnum.Contr in
theorem normalize_factor {a : Fin n → ℂ} (ha : a ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ star (c • a) ⬝ᵥ (c • a) = 1 := by
  have hn : vn a ≠ 0 := by unfold vn; simpa using ha
  refine ⟨(vn a:ℂ)⁻¹,inv_ne_zero (Complex.ofReal_ne_zero.mpr hn),?_⟩
  rw [star_dot_self_eq,vn_smul]
  simp [Real.norm_of_nonneg (vn_nonneg a),hn]


theorem compact_bp :
    IsCompact {W : State n m | IsProductPositive W ∧ W.trace.re = 1} :=
  compact_box.of_isClosed_subset (closed_bp.inter
    (isClosed_eq (Complex.continuous_re.comp cont_trace) continuous_const))
    (fun _ hw => bp_box hw.1 hw.2)

theorem compact_appt :
    IsCompact {R : State n m | IsDensityMatrix R ∧ IsAbsolutelyPPT R} :=
  compact_box.of_isClosed_subset (closed_density.inter closed_appt) (fun _ hr => density_box hr.1)

end PurityContact
end OpenQuantumProblem15
end
