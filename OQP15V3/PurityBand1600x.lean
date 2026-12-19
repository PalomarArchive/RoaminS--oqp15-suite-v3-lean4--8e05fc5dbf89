module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.SpillSharp158
public import OQP15V3.CorrectorTrace
public import OQP15V3.SwapBand
public import OQP15V3.Remainder
public import OQP15V3.JointTail
public import OQP15V3.RankTwoBase
public import OQP15V3.Band

@[expose] public section

/-!
# Universal 1,600x Purity Collar Beyond Gurvits–Barnum (`PROOF_v158.md`)

Certifies Theorem 1 (`OpenQuantumProblem15.purity_beyond_gurvits_barnum_1600x`):
for all `2 ≤ N`, `2 ≤ M` with `n = min N M` and `D = N * M`, every APPT density matrix `ρ`
on `ℂ^N ⊗ ℂ^M` satisfying
  `Tr(ρ²) ≤ 1 / (D - 1) + 1 / (25 n² (D - 1)²)`
is absolutely separable.

Helper structure in Section 1 adapts `RowData`, `RowBudget`, `ResidualModel`, `ResidualBlocks`,
and `ResidualCore` from `OQP15V2` (Apache-2.0, Romain Kocupyr) for use with the 12x sharper
bounds `Spill158.peak_lower_158` and `Spill158.g_bound_158`.
-/

open scoped Matrix Kronecker ComplexOrder
open Matrix

namespace OpenQuantumProblem15.PurityBand158

open JointTest
open Spill hiding axis
open PurityContact Blocks MinorCost GurvitsBarnum.Contr
open Profile
open Finset hiding val

variable {n m : ℕ} {R W : State n m} {o : Fin n} {b : Fin m}

/-! ## Section 1: Stationary Block Profile & Rank-1 Residual Model (adapted from `OQP15V2`) -/

def Stationary (W : State n m) (o : Fin n) (b : Fin m) : Prop :=
  (∀ i, i ≠ o → W (o, b) (i, b) = 0) ∧ (∀ j, j ≠ b → W (o, b) (o, j) = 0)

theorem Stationary.rev' (hs : Stationary W o b) : Stationary (rev W) b o :=
  ⟨hs.2, hs.1⟩

theorem Stationary.pt (hw : W.IsHermitian) (hs : Stationary W o b) :
    Stationary (partialTranspose W) o b := by
  constructor
  · intro i hi; exact hs.1 i hi
  · intro j hj
    change W (o, j) (o, b) = 0
    rw [← hw.apply (o, j) (o, b), hs.2 j hj, star_zero]

private theorem col_reverse (hw : W.IsHermitian) (o : Fin n) (b : Fin m) :
    crossed (rev W) b o = crossed W o b := by
  unfold crossed
  rw [sum_comm]
  refine congrArg Real.sqrt (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_)
  change ‖W (i, b) (o, j)‖ ^ 2 = _
  rw [← hw.apply, norm_star]

private theorem leg (hs : Stationary W o b) :
    (∑ i ∈ univ.erase o, F2 (piece W o i)) =
      direct W o b ^ 2 + crossed W o b ^ 2 + spill W o b := by
  rw [direct, crossed, Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _), spill,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h := hs.1 i (mem_erase.mp hi).1
  rw [show Compress.piece W o i = piece W o i from rfl]
  rw [Spill.cut_sq, F2, ← add_sum_erase _ (fun j => ∑ k, ‖piece W o i j k‖ ^ 2) (mem_univ b)]
  have he (j) := add_sum_erase univ (fun k => ‖piece W o i j k‖ ^ 2) (mem_univ b)
  simp_rw [← he]
  rw [sum_add_distrib]
  simp only [piece, h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, add_assoc]

theorem cost_all (hw : W.IsHermitian) (hs : Stationary W o b) :
    F2 W = F2 (piece W o o) + F2 (piece (rev W) b b) - val W (o, b) ^ 2 +
      F2 (core W o b) + 2 * G2 W o b + 2 * direct W o b ^ 2 + 2 * crossed W o b ^ 2 := by
  have g := grid o b (cost W)
  have h := grid o b (tailCost W o b)
  rw [tail_total hw, tail_core, ← add_sum_erase _ (fun i => tailCost W o b (i, b)) (mem_univ o),
    ← add_sum_erase _ (fun j => tailCost W o b (o, j)) (mem_univ b), tail_spill] at h
  have hr : ∑ i ∈ univ.erase o, tailCost W o b (i, b) = spill (rev W) b o := by
    rw [← tail_spill]
    exact sum_congr rfl fun i _ => tail_rev _ _ _ _
  rw [hr] at h
  have h0 {d e : ℕ} (X : State d e) (l : Fin d) :
      (∑ j, cost X (l, j)) = F2 (piece X l l) + ∑ i ∈ univ.erase l, F2 (piece X l i) := by
    conv_rhs => rw [add_sum_erase univ (fun i => F2 (piece X l i)) (mem_univ l)]
    simp only [F2, piece, cost, Fintype.sum_prod_type]
    rw [sum_comm]
  have h1 := h0 W o
  have h2 := h0 (rev W) b
  have he (i) : cost (rev W) (b, i) = cost W (i, b) :=
    (Equiv.prodComm _ _).sum_comp (fun j => ‖W (i, b) j‖ ^ 2)
  rw [leg hs] at h1
  simp only [he, leg hs.rev', col_reverse hw, show direct (rev W) b o = direct W o b from
    congrArg Real.sqrt sum_comm] at h2
  have hc := cost_head hw hs.1 hs.2
  change F2 W + _ = _ at g
  unfold G2 val
  rw [show Compress.rev W = rev W from rfl]
  linarith only [g, h, h1, h2, hc]

private theorem spill_le (hw : IsProductPositive W) (hm : 0 < m) (o : Fin n) (b : Fin m) :
    spill W o b ≤ flank W o b * (core W o b).trace.re := by
  let Y := masked W 1 (veil b)
  have hy : IsProductPositive Y := masked_bp hw _ _
  have he (i j) : piece Y i j = Spill.cut (piece W i j) b := by
    ext x y : 2
    by_cases h : x = b <;> by_cases k : y = b <;>
      simp [Y, piece, masked, veil, GurvitsBarnum.kroneckerVec, Spill.cut, h, k]
  have h1 (i) : blockTr Y i = ∑ j ∈ univ.erase b, (W (i, j) (i, j)).re := by
    rw [blockTr, he, Matrix.trace, Complex.re_sum, ← add_sum_erase _ _ (mem_univ b)]
    simp only [diag_apply, Spill.cut, ite_true, Complex.zero_re, zero_add]
    exact sum_congr rfl fun j hj => by simp [piece, (mem_erase.mp hj).1]
  have h2 : (core W o b).trace.re = tailSum o b (fun p => (W p p).re) := by
    rw [Matrix.trace, Complex.re_sum, ← tail_restrict]
    refine sum_congr rfl fun ⟨i, j⟩ _ => ?_
    by_cases h : i = o <;> by_cases k : j = b <;>
      simp [core, masked, GurvitsBarnum.kroneckerVec, veil, h, k]
  have H := sum_le_sum (s := univ.erase o) fun i _ => F2_piece hm hy o i
  simp only [← Finset.mul_sum, h1, he] at H
  rw [h2, Repair.flank_eq]
  exact H

private theorem corner_bound (hw : IsProductPositive W) (hs : Stationary W o b) :
    F2 (piece W o o) ≤ val W (o, b) ^ 2 + flank W o b ^ 2 := by
  have hd : 2 * val W (o, b) * flank W o b ≤ debt W o o :=
    MinorCost.diagonal_cost (piece_pos hw o) b hs.2
  unfold debt val flank at *
  linarith

private theorem bp_size (hw : IsProductPositive W) : F2 W ≤ W.trace.re ^ 2 := by
  rw [← hsq hw.1]
  exact bp_frobenius_sq_le_trace_sq W hw

private theorem bp_trace (hw : IsProductPositive W) : 0 ≤ W.trace.re := by
  rw [← blockTr_sum]
  exact sum_nonneg fun i _ => blockTr_pos hw i

theorem residual_bound (hn : 0 < n) (hm : 0 < m) (hw : IsProductPositive W)
    (hs : Stationary W o b) :
    F2 W ≤ val W (o, b) ^ 2 + (W.trace.re - val W (o, b)) ^ 2 +
      2 * direct W o b ^ 2 + 2 * crossed W o b ^ 2 := by
  have h1 := corner_bound hw hs
  have h2 := corner_bound (rev_bp hw) hs.rev'
  have h3 := spill_le hw hm o b
  have h4 := spill_le (rev_bp hw) hn b o
  have he : (core (rev W) b o).trace = (core W o b).trace := by
    have e : core (rev W) b o = rev (core W o b) := by
      ext ⟨i, j⟩ ⟨k, l⟩ : 2
      simp only [core, masked, rev, GurvitsBarnum.kroneckerVec, Prod.swap, mul_comm]
    rw [e]
    exact (Equiv.prodComm _ _).sum_comp (fun i => core W o b i i)
  rw [he] at h4
  have h5 := bp_size (show IsProductPositive (core W o b) from masked_bp hw _ _)
  rw [cost_all hw.1 hs, G2, show Compress.rev W = rev W from rfl]
  rw [show val (rev W) (b, o) = val W (o, b) from rfl] at h2
  have ha := mul_nonneg (Band.flank_nn hw o b) (Band.flank_nn (rev_bp hw) b o)
  rw [core_trace] at h3 h4 h5
  unfold val at *
  linarith only [h1, h2, h3, h4, h5, ha]

noncomputable def model (W : State n m) (o : Fin n) (b : Fin m) : State n m :=
  (val W (o, b))⁻¹ • Repair.rank W o b

noncomputable def restW (W : State n m) (o : Fin n) (b : Fin m) : State n m :=
  W - model W o b

private theorem model_pos (hc : 0 < val W (o, b)) : (model W o b).PosSemidef :=
  (posSemidef_vecMulVec_self_star _).smul (inv_nonneg.mpr hc.le)

private theorem model_sq (W : State n m) (o : Fin n) (b : Fin m) :
    F2 (model W o b) = (model W o b).trace.re ^ 2 := by
  have he (z : Vec n m) : (vecMulVec z (star z)).trace.re = vn z ^ 2 := by
    rw [trace_vecMulVec, dotProduct_comm, vn_sq]
  have hs (c : ℝ) (X : State n m) : F2 (c • X) = c ^ 2 * F2 X := by
    simp only [F2, Matrix.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  rw [model, Repair.rank, hs, dy_norm, trace_smul, Complex.real_smul, Complex.re_ofReal_mul,
    he, mul_pow]

private theorem model_trace (hw : W.IsHermitian) (hs : Stationary W o b) :
    (model W o b).trace.re = (val W (o, b))⁻¹ * (val W (o, b) ^ 2 + direct W o b ^ 2) := by
  have hh : vn (Repair.col W o b) ^ 2 = cost W (o, b) := by
    rw [vn_sum, cost]
    refine sum_congr rfl fun p _ => ?_
    rw [Repair.col_apply, ← hw.apply, norm_star]
  rw [model, Repair.rank, trace_smul, Complex.real_smul, Complex.re_ofReal_mul, trace_vecMulVec,
    dotProduct_comm, ← vn_sq, hh, cost_head hw hs.1 hs.2, direct,
    Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)]
  rfl

private theorem mod_apply (W : State n m) (o : Fin n) (b : Fin m) (p q) :
    model W o b p q = ((val W (o, b) : ℂ))⁻¹ * (W p (o, b) * star (W q (o, b))) := by
  rw [model, Repair.rank, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv,
    vecMulVec_apply, Pi.star_apply, Repair.col_apply, Repair.col_apply]

private theorem rem_head (hw : W.IsHermitian) (hc : 0 < val W (o, b)) (p) :
    restW W o b (o, b) p = 0 := by
  have h : (val W (o, b) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [restW, Matrix.sub_apply, mod_apply, hw.apply, diag_real hw, ← mul_assoc,
    inv_mul_cancel₀ h, one_mul, sub_self]

private theorem rem_left (hw : W.IsHermitian) (hs : Stationary W o b)
    {p : Slot n m} (hp : (p.1 = o ∨ p.2 = b) ∧ p ≠ (o, b)) (q) :
    restW W o b p q = W p q := by
  have he : W p (o, b) = 0 := by
    rcases p with ⟨i, j⟩
    change (i = o ∨ j = b) ∧ (i, j) ≠ (o, b) at hp
    rw [← hw.apply]
    rcases hp.1 with h | h
    · subst i; rw [hs.2 _ (by tauto), star_zero]
    · subst j; rw [hs.1 _ (by tauto), star_zero]
  rw [restW, Matrix.sub_apply, mod_apply, he, zero_mul, mul_zero, sub_zero]

private theorem rem_stationary (hw : W.IsHermitian) (hc : 0 < val W (o, b)) :
    Stationary (restW W o b) o b :=
  ⟨fun _ _ => rem_head hw hc _, fun _ _ => rem_head hw hc _⟩

private theorem rem_direct (hw : W.IsHermitian) (hc : 0 < val W (o, b)) :
    direct (restW W o b) o b = 0 := by
  unfold direct
  have h0 : ∑ i ∈ univ.erase o, ∑ j ∈ univ.erase b, ‖restW W o b (o, b) (i, j)‖ ^ 2 = 0 :=
    sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by simp [rem_head hw hc]
  rw [h0, Real.sqrt_zero]

private theorem rem_cross (hw : W.IsHermitian) (hs : Stationary W o b) :
    crossed (restW W o b) o b = crossed W o b := by
  unfold crossed
  refine congrArg Real.sqrt (sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_)
  rw [rem_left hw hs ⟨Or.inl rfl, by simp [(mem_erase.mp hj).1]⟩]

private theorem rest_rev (W : State n m) (o : Fin n) (b : Fin m) :
    restW (rev W) b o = rev (restW W o b) := by
  ext p q : 2
  change rev W p q - model (rev W) b o p q = W p.swap q.swap - model W o b p.swap q.swap
  rw [mod_apply, mod_apply]
  rfl

private theorem rem_flank (hw : W.IsHermitian) (hs : Stationary W o b) :
    flank (restW W o b) o b = flank W o b := by
  rw [Repair.flank_eq, Repair.flank_eq]
  refine sum_congr rfl fun j hj => ?_
  rw [rem_left hw hs ⟨Or.inl rfl, by simp [(mem_erase.mp hj).1]⟩]

private theorem rem_spill (hw : W.IsHermitian) (hs : Stationary W o b) :
    spill (restW W o b) o b = spill W o b := by
  rw [← tail_spill, ← tail_spill]
  refine sum_congr rfl fun j hj => ?_
  unfold tailCost
  rw [show restW W o b (o, j) = W (o, j) from
    funext (rem_left hw hs ⟨Or.inl rfl, by simp [(mem_erase.mp hj).1]⟩)]

private theorem rem_diag (hw : IsProductPositive W) (hs : Stationary W o b)
    (hc : 0 < val W (o, b)) :
    F2 (piece (restW W o b) o o) ≤ flank W o b ^ 2 := by
  have he : F2 (piece W o o) = val W (o, b) ^ 2 + F2 (piece (restW W o b) o o) := by
    have hu : ‖W (o, b) (o, b)‖ ^ 2 = val W (o, b) ^ 2 := by
      rw [diag_real hw.1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h : ∑ j, ‖W (o, b) (o, j)‖ ^ 2 = val W (o, b) ^ 2 := by
      rw [← hu]
      exact sum_eq_single_of_mem b (mem_univ _) fun j _ hj => by simp [hs.2 j hj]
    unfold F2 piece
    rw [← add_sum_erase _ (fun i => ∑ j, ‖W (o, i) (o, j)‖ ^ 2) (mem_univ b),
      ← add_sum_erase _ (fun i => ∑ j, ‖restW W o b (o, i) (o, j)‖ ^ 2) (mem_univ b), h]
    simp only [rem_head hw.1 hc, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      sum_const_zero, zero_add]
    refine congrArg (val W (o, b) ^ 2 + ·) (sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_)
    rw [rem_left hw.1 hs ⟨Or.inl rfl, by simp [(mem_erase.mp hi).1]⟩]
  linarith only [he, corner_bound hw hs]

private theorem bp_triangle (hw : IsProductPositive (W + R)) (hr : IsProductPositive R) :
    0 ≤ W.trace.re + 2 * R.trace.re ∧ F2 W ≤ (W.trace.re + 2 * R.trace.re) ^ 2 := by
  have he := bp_trace hw
  have h := (abs_le.mp (inner_le _ _ _ _ he (bp_trace hr) (bp_size hw) (bp_size hr))).1
  have h1 := bp_size hw
  have h2 := bp_size hr
  have ha : W.IsHermitian := by simpa using hw.1.sub hr.1
  rw [← hsq hw.1] at h1
  rw [← hsq hr.1] at h2
  rw [← hsq ha]
  simp only [add_mul, mul_add, trace_add, Complex.add_re, trace_mul_comm R W] at h h1 he
  constructor <;> linarith only [h, he, h1, h2, bp_trace hr]

private theorem rem_core (hw : IsProductPositive W) (hs : Stationary W o b)
    (hc : 0 < val W (o, b)) {r : ℝ} (hr : 0 < r) :
    let Y := restW W o b
    let L := Y.trace.re - flank W o b - flank (rev W) b o +
      2 * (core (Repair.J W o b r) o b).trace.re
    0 ≤ L ∧ F2 (core Y o b) ≤ L ^ 2 := by
  let Y := restW W o b
  let A := Repair.J W o b r
  have h : IsProductPositive (core Y o b + core A o b) := by
    have e : core Y o b + core A o b = core (Y + A) o b := by
      ext p q : 2
      simp only [core, masked, Matrix.add_apply]
      ring
    rw [e]
    exact masked_bp (Repair.corrected hw hr hc) _ _
  have g := bp_triangle h (show IsProductPositive (core A o b) from
    masked_bp (Repair.J_bp hw hr hc) _ _)
  unfold Y at g
  rw [core_trace, rem_head hw.1 hc, Complex.zero_re, sub_zero, rem_flank hw.1 hs,
    ← rest_rev, rem_flank (rev_bp hw).1 hs.rev'] at g
  exact g

/-! ## Section 2: Sharp Quantitative Estimates & Core Control (`PROOF_v158.md §§1–2`) -/

private theorem f2_nn (X : State n m) : 0 ≤ F2 X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private theorem pt_trace_swap (A B : State n m) :
    (partialTranspose A * B).trace = (A * partialTranspose B).trace := by
  rw [← pt_trace_pair A (partialTranspose B)]
  congr 2

private theorem f2_pt (X : State n m) : F2 (partialTranspose X) = F2 X := by
  unfold F2 partialTranspose
  let e : (Slot n m × Slot n m) ≃ (Slot n m × Slot n m) :=
    { toFun := fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2))
      invFun := fun p => ((p.1.1, p.2.2), (p.2.1, p.1.2))
      left_inv := by rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl
      right_inv := by rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl }
  have h := Equiv.sum_comp e (fun p : Slot n m × Slot n m => ‖X p.1 p.2‖ ^ 2)
  conv_lhs at h => rw [Fintype.sum_prod_type]
  conv_rhs at h => rw [Fintype.sum_prod_type]
  exact h

private theorem f2_smul (a : ℝ) (X : State n m) : F2 (a • X) = a ^ 2 * F2 X := by
  simp only [F2, Matrix.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]

private theorem f2_conj_transpose (X : State n m) : F2 Xᴴ = F2 X := by
  unfold F2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [conjTranspose_apply, norm_star]

private theorem f2_mul_unitary_right (A U : State n m) (hU : U ∈ unitaryGroup (Slot n m) ℂ) :
    F2 (A * U) = F2 A := by
  rw [← Blocks.F2_trace, ← Blocks.F2_trace, conjTranspose_mul]
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hU
  have heq : A * U * (Uᴴ * Aᴴ) = A * Aᴴ := by
    calc A * U * (Uᴴ * Aᴴ) = A * (U * Uᴴ) * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = A * Aᴴ := by rw [hUU, Matrix.mul_one]
  rw [heq]

private theorem sqrt_f2_add_le (A B : State n m) :
    Real.sqrt (F2 (A + B)) ≤ Real.sqrt (F2 A) + Real.sqrt (F2 B) := by
  have hA : 0 ≤ Real.sqrt (F2 A) := Real.sqrt_nonneg _
  have hB : 0 ≤ Real.sqrt (F2 B) := Real.sqrt_nonneg _
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg hA hB, ?_⟩
  have hsqA : Real.sqrt (F2 A) ^ 2 = F2 A := Real.sq_sqrt (f2_nn A)
  have hsqB : Real.sqrt (F2 B) ^ 2 = F2 B := Real.sq_sqrt (f2_nn B)
  have hcs : ∑ p : Slot n m, ∑ q : Slot n m, ‖A p q‖ * ‖B p q‖ ≤
      Real.sqrt (F2 A) * Real.sqrt (F2 B) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Slot n m × Slot n m))
      (fun pq => ‖A pq.1 pq.2‖) (fun pq => ‖B pq.1 pq.2‖)
    have h1 : (∑ pq : Slot n m × Slot n m, ‖A pq.1 pq.2‖ * ‖B pq.1 pq.2‖) =
        ∑ p : Slot n m, ∑ q : Slot n m, ‖A p q‖ * ‖B p q‖ := Fintype.sum_prod_type _
    have h2 : (∑ pq : Slot n m × Slot n m, ‖A pq.1 pq.2‖ ^ 2) = F2 A := Fintype.sum_prod_type _
    have h3 : (∑ pq : Slot n m × Slot n m, ‖B pq.1 pq.2‖ ^ 2) = F2 B := Fintype.sum_prod_type _
    rw [h1, h2, h3] at h
    have hrhs : (Real.sqrt (F2 A) * Real.sqrt (F2 B)) ^ 2 = F2 A * F2 B := by
      rw [mul_pow, hsqA, hsqB]
    exact le_of_sq_le_sq (by rw [hrhs]; exact h) (mul_nonneg hA hB)
  have hpt : F2 (A + B) ≤ F2 A + F2 B + 2 * ∑ p, ∑ q, ‖A p q‖ * ‖B p q‖ := by
    unfold F2
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [Matrix.add_apply]
    have ht := norm_add_le (A p q) (B p q)
    have hq := pow_le_pow_left₀ (norm_nonneg _) ht 2
    linarith only [hq]
  have hsq_sum : (Real.sqrt (F2 A) + Real.sqrt (F2 B)) ^ 2 =
      F2 A + F2 B + 2 * (Real.sqrt (F2 A) * Real.sqrt (F2 B)) := by
    nlinarith only [hsqA, hsqB]
  linarith only [hpt, hcs, hsq_sum]

private theorem sqrt_f2_sub_le (A B : State n m) :
    Real.sqrt (F2 (A - B)) ≤ Real.sqrt (F2 A) + Real.sqrt (F2 B) := by
  have hneg : F2 (-B) = F2 B := by
    unfold F2; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp
  rw [sub_eq_add_neg]
  simpa only [hneg] using sqrt_f2_add_le A (-B)

/-- Scalar parameters of `PROOF_v158.md §§1–2` at a maximal product peak `(o, b)`. -/
private theorem estimates_158 (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hw : IsProductPositive W) (ht : W.trace = 1) (hp : Maximal.Peaked W o b)
    (he : 0 < 1 - (W * W).trace.re) (hs : 25 * (n : ℝ) ^ 2 * (1 - (W * W).trace.re) ≤ 1) :
    let c := val W (o, b)
    let l := flank W o b + flank (rev W) b o
    let E := 1 - (W * W).trace.re
    Stationary W o b ∧
    0 < c ∧ c ≤ 1 ∧
    (99 / 100 : ℝ) ≤ (n : ℝ) * c ∧
    9801 * E ≤ 400 * c ^ 2 ∧
    E ≤ (41 / 1000 : ℝ) * c ^ 2 ∧
    E ≤ (1 / 100 : ℝ) ∧
    4 * direct W o b * crossed W o b + c * l ≤ E ∧
    c ^ 2 * G2 W o b ≤ (4 / 3 : ℝ) * E ^ 2 ∧
    l ≤ (21 / 1000 : ℝ) ∧
    l ≤ (109 / 100 : ℝ) * E ∧
    l ≤ (109 / 10000 : ℝ) := by
  intro c l E
  obtain ⟨h0, h1⟩ := Maximal.first_order hw.1 hp
  have hz (i) (hi : i ≠ o) : W (o, b) (i, b) = 0 := by rw [← hw.1.apply, h1 _ hi, star_zero]
  have hy (j) (hj : j ≠ b) : W (o, b) (o, j) = 0 := by rw [← hw.1.apply, h0 _ hj, star_zero]
  have hstat : Stationary W o b := ⟨hz, hy⟩
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hE_100 : E ≤ 1 / 100 := by
    have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hnR]
    nlinarith only [hs, hn2, he]
  have hpeak := Spill158.peak_lower_158 (by omega : 0 < m) hw ht hp
  have hnc : (99 / 100 : ℝ) ≤ (n : ℝ) * c := by
    have : 1 - E ≤ (n : ℝ) * c := by simpa [E, c, val] using hpeak
    linarith only [this, hE_100]
  have hc_pos : 0 < c := by nlinarith only [hnc, hnR]
  have hc_le1 : c ≤ 1 := by
    have hfl1 := Band.flank_nn hw o b
    have hfl2 := Band.flank_nn (rev_bp hw) b o
    have hcore : 0 ≤ (core W o b).trace.re := bp_trace (masked_bp hw _ _)
    rw [core_trace, ht, Complex.one_re] at hcore
    change 0 ≤ 1 - c - flank W o b - flank (rev W) b o at hcore
    linarith only [hcore, hfl1, hfl2]
  have h9801 : 9801 * E ≤ 400 * c ^ 2 := by
    have hsq_nc : (99 / 100 : ℝ) ^ 2 ≤ ((n : ℝ) * c) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hnc 2
    have hmul : 25 * (n : ℝ) ^ 2 * E * (99 / 100 : ℝ) ^ 2 ≤ 1 * ((n : ℝ) * c) ^ 2 :=
      mul_le_mul hs hsq_nc (by positivity) (by norm_num)
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hstep : (n : ℝ) ^ 2 * (9801 * E) ≤ (n : ℝ) ^ 2 * (400 * c ^ 2) := by
      linarith only [hmul]
    exact le_of_mul_le_mul_left hstep hn2_pos
  have he_bound : E ≤ (41 / 1000 : ℝ) * c ^ 2 := by
    linarith only [h9801, sq_nonneg c]
  obtain ⟨p, hp'⟩ : ∃ p : Fin n, o ≠ p := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨p, h⟩ := exists_ne o
    exact ⟨p, h.symm⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin m, b ≠ q := by
    have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
    obtain ⟨q, h⟩ := exists_ne b
    exact ⟨q, h.symm⟩
  have hcoup : 4 * direct W o b * crossed W o b + c * l ≤ E :=
    coupling (by omega) (by omega) hw ht hp' hq hz hy
  have hg : c ^ 2 * G2 W o b ≤ (4 / 3 : ℝ) * E ^ 2 :=
    Spill158.g_bound_158 hn hm hw ht hz hy
  have hl_nn : 0 ≤ l := add_nonneg (Band.flank_nn hw o b) (Band.flank_nn (rev_bp hw) b o)
  have hcl : c * l ≤ E :=
    (le_add_of_nonneg_left (by unfold direct crossed; positivity)).trans hcoup
  have hl_sq : l ^ 2 ≤ (41 / 100000 : ℝ) := by
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
    have h1 : (c * l) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (mul_nonneg hc_pos.le hl_nn) hcl 2
    have h2 : E ^ 2 ≤ (41 / 1000 : ℝ) * c ^ 2 * (1 / 100 : ℝ) := by
      rw [sq]; exact mul_le_mul he_bound hE_100 he.le (by positivity)
    have h3 : c ^ 2 * l ^ 2 ≤ c ^ 2 * (41 / 100000 : ℝ) := by linarith only [h1, h2]
    exact le_of_mul_le_mul_left h3 hc2_pos
  have hl_21 : l ≤ 21 / 1000 := by
    nlinarith only [hl_sq, hl_nn]
  have hwidth : l - l ^ 2 ≤ E + G2 W o b :=
    Spill.width (by omega) (by omega) hw ht hz hy
  have hG2_le : G2 W o b ≤ (41 / 750 : ℝ) * E := by
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
    have h1 : c ^ 2 * G2 W o b ≤ (4 / 3 : ℝ) * ((41 / 1000 : ℝ) * c ^ 2) * E := by
      have hmul := mul_le_mul_of_nonneg_right he_bound he.le
      linarith only [hg, hmul]
    have h2 : c ^ 2 * G2 W o b ≤ c ^ 2 * ((41 / 750 : ℝ) * E) := by linarith only [h1]
    exact le_of_mul_le_mul_left h2 hc2_pos
  have hl_109 : l ≤ (109 / 100 : ℝ) * E := by
    have hl2 : l ^ 2 ≤ (21 / 1000 : ℝ) * l := by
      have := mul_le_mul_of_nonneg_right hl_21 hl_nn
      linarith only [this]
    linarith only [hwidth, hG2_le, hl2, he]
  have hl_10900 : l ≤ 109 / 10000 := by linarith only [hl_109, hE_100]
  exact ⟨hstat, hc_pos, hc_le1, hnc, h9801, he_bound, hE_100, hcoup, hg, hl_21, hl_109, hl_10900⟩

/-- Optimal `σ > 0` minimization of `rem_core`:
`√(F2 (core (restW W o b) o b)) ≤ (1 - c - u²/c) - l + l²/(2c) + 2 l √((1 - c)/c)`. -/
private theorem core_opt_bound (hw : IsProductPositive W) (ht : W.trace = 1)
    (hs : Stationary W o b) (hc : 0 < val W (o, b)) :
    let c := val W (o, b)
    let l := flank W o b + flank (rev W) b o
    let u := direct W o b
    Real.sqrt (F2 (core (restW W o b) o b)) ≤
      (1 - c - u ^ 2 / c) - l + l ^ 2 / (2 * c) + 2 * l * Real.sqrt ((1 - c) / c) := by
  intro c l u
  have hl_nn : 0 ≤ l := add_nonneg (Band.flank_nn hw o b) (Band.flank_nn (rev_bp hw) b o)
  have hcore_nn : 0 ≤ (core W o b).trace.re := bp_trace (masked_bp hw _ _)
  have hcore_tr : (core W o b).trace.re = 1 - c - l := by
    rw [core_trace, ht, Complex.one_re]; dsimp only [c, l, val]; ring
  have hz_l_nn : 0 ≤ 1 - c - l := by linarith only [hcore_nn, hcore_tr]
  have hz_nn : 0 ≤ 1 - c := by linarith only [hz_l_nn, hl_nn]
  have hamgm : flank (rev W) b o * flank W o b ≤ l ^ 2 / 4 := by
    have : 0 ≤ (flank W o b - flank (rev W) b o) ^ 2 := sq_nonneg _
    dsimp only [l]; linarith only [this]
  have hc_ne : c ≠ 0 := hc.ne'
  have hY_tr : (restW W o b).trace.re = 1 - c - u ^ 2 / c := by
    rw [restW, trace_sub, Complex.sub_re, ht, Complex.one_re, model_trace hw.1 hs]
    change 1 - c⁻¹ * (c ^ 2 + u ^ 2) = 1 - c - u ^ 2 / c
    field_simp [hc_ne]; ring
  -- For every `r > 0`, `√(F2 (core (restW W o b) o b)) ≤ (1 - c - u²/c) - l + l²/(2c) + 2 r (1-c-l) + l²/(2 c r)`.
  have hfor_r (r : ℝ) (hr : 0 < r) :
      Real.sqrt (F2 (core (restW W o b) o b)) ≤
        (1 - c - u ^ 2 / c) - l + l ^ 2 / (2 * c) + 2 * r * (1 - c - l) + l ^ 2 / (2 * c * r) := by
    obtain ⟨hL0, hF2⟩ := rem_core hw hs hc hr
    have hsq_le : Real.sqrt (F2 (core (restW W o b) o b)) ≤
        (restW W o b).trace.re - flank W o b - flank (rev W) b o +
          2 * (core (Repair.J W o b r) o b).trace.re :=
      Real.sqrt_le_iff.mpr ⟨hL0, hF2⟩
    have htrJ := Repair.trace_J hw o b r
    have hcoef_nn : 0 ≤ (1 + r⁻¹) / c := by positivity
    have hJ_le : (core (Repair.J W o b r) o b).trace.re ≤
        r * (1 - c - l) + ((1 + r⁻¹) / c) * (l ^ 2 / 4) := by
      rw [htrJ, hcore_tr]
      have hpeak_eq : Repair.peak W o b = c := rfl
      have hrev_eq : Compress.rev W = Blocks.rev W := rfl
      rw [hpeak_eq, hrev_eq, mul_assoc]
      have hmul := mul_le_mul_of_nonneg_left hamgm hcoef_nn
      linarith only [hmul]
    have halg : 2 * (r * (1 - c - l) + ((1 + r⁻¹) / c) * (l ^ 2 / 4)) =
        l ^ 2 / (2 * c) + 2 * r * (1 - c - l) + l ^ 2 / (2 * c * r) := by
      field_simp [hc.ne', hr.ne']; ring
    rw [hY_tr] at hsq_le
    dsimp only [l] at hsq_le hJ_le halg ⊢
    linarith only [hsq_le, hJ_le, halg]
  let S := Real.sqrt (F2 (core (restW W o b) o b))
  let B := (1 - c - u ^ 2 / c) - l + l ^ 2 / (2 * c)
  change S ≤ B + 2 * l * Real.sqrt ((1 - c) / c)
  by_cases hl0 : l = 0
  · rw [hl0, mul_zero, zero_mul, add_zero]
    by_contra! hgt
    by_cases hz0 : 1 - c = 0
    · have h1 := hfor_r 1 (by norm_num)
      change S ≤ B + 2 * 1 * (1 - c - l) + l ^ 2 / (2 * c * 1) at h1
      rw [hl0, hz0] at h1
      simp only [sub_zero, mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] at h1
      linarith only [hgt, h1]
    · have hz_pos : 0 < 1 - c := lt_of_le_of_ne hz_nn (Ne.symm hz0)
      let r := (S - B) / (4 * (1 - c))
      have hr : 0 < r := div_pos (sub_pos.mpr hgt) (by positivity)
      have h1 := hfor_r r hr
      change S ≤ B + 2 * r * (1 - c - l) + l ^ 2 / (2 * c * r) at h1
      rw [hl0] at h1
      have hterm : 2 * r * (1 - c - 0) + 0 ^ 2 / (2 * c * r) = (S - B) / 2 := by
        dsimp only [r]; field_simp [hz_pos.ne']; ring
      rw [add_assoc, hterm] at h1
      linarith only [hgt, h1]
  · have hl_pos : 0 < l := lt_of_le_of_ne hl_nn (Ne.symm hl0)
    by_cases hzl0 : 1 - c - l = 0
    · have hge : 0 ≤ 2 * l * Real.sqrt ((1 - c) / c) := by positivity
      suffices hSB : S ≤ B by linarith only [hSB, hge]
      by_contra! hgt
      let r := l ^ 2 / (c * (S - B))
      have hr : 0 < r := div_pos (sq_pos_of_pos hl_pos) (mul_pos hc (sub_pos.mpr hgt))
      have h1 := hfor_r r hr
      change S ≤ B + 2 * r * (1 - c - l) + l ^ 2 / (2 * c * r) at h1
      rw [hzl0, mul_zero, add_zero] at h1
      have hterm : l ^ 2 / (2 * c * r) = (S - B) / 2 := by
        dsimp only [r]; field_simp [hc_ne, hl_pos.ne', (sub_pos.mpr hgt).ne']
      rw [hterm] at h1
      linarith only [hgt, h1]
    · have hzl_pos : 0 < 1 - c - l := lt_of_le_of_ne hz_l_nn (Ne.symm hzl0)
      let s := Real.sqrt (c * (1 - c - l))
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (mul_pos hc hzl_pos)
      have hs_sq : s ^ 2 = c * (1 - c - l) := Real.sq_sqrt (mul_pos hc hzl_pos).le
      let r := l / (2 * s)
      have hr : 0 < r := div_pos hl_pos (by positivity)
      have h1 := hfor_r r hr
      change S ≤ B + 2 * r * (1 - c - l) + l ^ 2 / (2 * c * r) at h1
      have hopt : 2 * r * (1 - c - l) + l ^ 2 / (2 * c * r) = 2 * l * (s / c) := by
        have ht1 : 2 * r * (1 - c - l) = l * (s / c) := by
          dsimp only [r]
          have ha : 2 * (l / (2 * s)) * (1 - c - l) = l * ((c * (1 - c - l)) / (c * s)) := by
            field_simp [hc_ne, hs_pos.ne']
          rw [ha, ← hs_sq]; field_simp [hc_ne, hs_pos.ne']
        have ht2 : l ^ 2 / (2 * c * r) = l * (s / c) := by
          dsimp only [r]; field_simp [hc_ne, hs_pos.ne', hl_pos.ne']
        linarith only [ht1, ht2]
      rw [add_assoc, hopt] at h1
      have hsqrt_le : s / c ≤ Real.sqrt ((1 - c) / c) := by
        have hle_sq : (s / c) ^ 2 ≤ (1 - c) / c := by
          rw [div_pow, hs_sq]
          have hsimp : c * (1 - c - l) / c ^ 2 = (1 - c - l) / c := by field_simp [hc_ne]
          rw [hsimp]
          exact div_le_div_of_nonneg_right (by linarith only [hl_nn]) hc.le
        exact (Real.le_sqrt (by positivity) (by positivity)).mpr hle_sq
      have hmul := mul_le_mul_of_nonneg_left hsqrt_le (show 0 ≤ 2 * l by positivity)
      linarith only [h1, hmul]

/-- `PROOF_v158.md §2`: `√(F2 (core (restW W o b) o b)) ≤ 1.45 E / c` (and `≤ 1.01 E / c` when `c > 0.7`)
whenever `crossed W o b ≤ direct W o b`. -/
private theorem core_err_bound (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hw : IsProductPositive W) (ht : W.trace = 1) (hs : Stationary W o b)
    (hc_pos : 0 < val W (o, b)) (hc_le1 : val W (o, b) ≤ 1)
    (hE_pos : 0 < 1 - (W * W).trace.re)
    (hcoup : 4 * direct W o b * crossed W o b + val W (o, b) * (flank W o b + flank (rev W) b o) ≤
      1 - (W * W).trace.re)
    (hl_21 : flank W o b + flank (rev W) b o ≤ 21 / 1000)
    (hl_109 : flank W o b + flank (rev W) b o ≤ (109 / 100 : ℝ) * (1 - (W * W).trace.re))
    (hdom : crossed W o b ≤ direct W o b) :
    let c := val W (o, b)
    let E := 1 - (W * W).trace.re
    (Real.sqrt (F2 (core (restW W o b) o b)) ≤ (145 / 100 : ℝ) * (E / c)) ∧
    ((7 / 10 : ℝ) < c → Real.sqrt (F2 (core (restW W o b) o b)) ≤ (101 / 100 : ℝ) * (E / c)) := by
  intro c E
  let l := flank W o b + flank (rev W) b o
  let u := direct W o b
  let v := crossed W o b
  have hl_nn : 0 ≤ l := add_nonneg (Band.flank_nn hw o b) (Band.flank_nn (rev_bp hw) b o)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hv_nn : 0 ≤ v := Real.sqrt_nonneg _
  have hres := residual_bound (by omega : 0 < n) (by omega : 0 < m) hw hs
  rw [← hsq hw.1, ht, Complex.one_re] at hres
  have huv : 4 * u * v ≤ E := by
    have : 0 ≤ c * l := mul_nonneg hc_pos.le hl_nn
    linarith only [hcoup, this]
  have hv2 : v ^ 2 ≤ E / 4 := by
    have : v ^ 2 ≤ u * v := by nlinarith only [hdom, hv_nn]
    linarith only [this, huv]
  have hcu : c * (1 - c) - u ^ 2 ≤ (3 / 4 : ℝ) * E := by
    have hww : (W * W).trace.re = 1 - E := by dsimp only [E]; ring
    rw [hww] at hres
    linarith only [hres, hv2]
  have hopt := core_opt_bound hw ht hs hc_pos
  change Real.sqrt (F2 (core (restW W o b) o b)) ≤
    (1 - c - u ^ 2 / c) - l + l ^ 2 / (2 * c) + 2 * l * Real.sqrt ((1 - c) / c) at hopt
  -- Multiply by `c > 0`:
  have hmul_c : c * Real.sqrt (F2 (core (restW W o b) o b)) ≤
      (c * (1 - c) - u ^ 2) + l * (2 * Real.sqrt (c * (1 - c)) - c) + l ^ 2 / 2 := by
    have hsqrt_c : c * Real.sqrt ((1 - c) / c) = Real.sqrt (c * (1 - c)) := by
      have h1 : 0 ≤ c * (1 - c) := mul_nonneg hc_pos.le (sub_nonneg.mpr hc_le1)
      apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [mul_pow, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hc_le1) hc_pos.le), Real.sq_sqrt h1]
      field_simp [hc_pos.ne']; ring
    have hrhs : c * ((1 - c - u ^ 2 / c) - l + l ^ 2 / (2 * c) + 2 * l * Real.sqrt ((1 - c) / c)) =
        (c * (1 - c) - u ^ 2) + l * (2 * Real.sqrt (c * (1 - c)) - c) + l ^ 2 / 2 := by
      have hc_ne : c ≠ 0 := hc_pos.ne'
      have hsub : c * (1 - c - u ^ 2 / c) = c * (1 - c) - u ^ 2 := by
        rw [mul_sub, mul_div_cancel₀ _ hc_ne]
      have hhalf : c * (l ^ 2 / (2 * c)) = l ^ 2 / 2 := by
        calc c * (l ^ 2 / (2 * c)) = (l ^ 2 / 2) * (c / c) := by ring
          _ = l ^ 2 / 2 := by rw [div_self hc_ne, mul_one]
      calc _ = c * (1 - c - u ^ 2 / c) - c * l + c * (l ^ 2 / (2 * c)) +
                2 * l * (c * Real.sqrt ((1 - c) / c)) := by ring
        _ = (c * (1 - c) - u ^ 2) - c * l + l ^ 2 / 2 + 2 * l * Real.sqrt (c * (1 - c)) := by
              rw [hsub, hhalf, hsqrt_c]
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left hopt hc_pos.le
    rw [hrhs] at this
    exact this
  have hl2_le : l ^ 2 / 2 ≤ (12 / 1000 : ℝ) * E := by
    have h1 : l ^ 2 ≤ (21 / 1000 : ℝ) * ((109 / 100 : ℝ) * E) := by
      rw [sq]; exact mul_le_mul hl_21 hl_109 hl_nn (by norm_num)
    linarith only [h1, hE_pos]
  constructor
  · have h62 : 2 * Real.sqrt (c * (1 - c)) - c ≤ 62 / 100 := by
      have hsq_le : 4 * (c * (1 - c)) ≤ (c + 62 / 100) ^ 2 := by
        nlinarith only [sq_nonneg (c - 69 / 250)]
      have hrt : Real.sqrt (4 * (c * (1 - c))) ≤ c + 62 / 100 :=
        Real.sqrt_le_iff.mpr ⟨by linarith only [hc_pos], hsq_le⟩
      have h2eq : Real.sqrt (4 * (c * (1 - c))) = 2 * Real.sqrt (c * (1 - c)) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      linarith only [hrt, h2eq]
    have hstep : c * Real.sqrt (F2 (core (restW W o b) o b)) ≤ (145 / 100 : ℝ) * E := by
      have hprod : l * (2 * Real.sqrt (c * (1 - c)) - c) ≤ (62 / 100 : ℝ) * ((109 / 100 : ℝ) * E) := by
        have h1 := mul_le_mul_of_nonneg_left h62 hl_nn
        have h2 := mul_le_mul_of_nonneg_left hl_109 (by norm_num : (0 : ℝ) ≤ 62 / 100)
        linarith only [h1, h2]
      linarith only [hmul_c, hcu, hprod, hl2_le, hE_pos]
    rw [mul_div_assoc']
    exact (le_div_iff₀ hc_pos).mpr (by linarith only [hstep])
  · intro hc7
    have h22 : 2 * Real.sqrt (c * (1 - c)) - c ≤ 22 / 100 := by
      have hsq_le : 4 * (c * (1 - c)) ≤ (c + 22 / 100) ^ 2 := by
        have hd : 0 < c - 7 / 10 := by linarith only [hc7]
        nlinarith only [hd, sq_nonneg (c - 7 / 10)]
      have hrt : Real.sqrt (4 * (c * (1 - c))) ≤ c + 22 / 100 :=
        Real.sqrt_le_iff.mpr ⟨by linarith only [hc_pos], hsq_le⟩
      have h2eq : Real.sqrt (4 * (c * (1 - c))) = 2 * Real.sqrt (c * (1 - c)) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      linarith only [hrt, h2eq]
    have hstep : c * Real.sqrt (F2 (core (restW W o b) o b)) ≤ (101 / 100 : ℝ) * E := by
      have hprod : l * (2 * Real.sqrt (c * (1 - c)) - c) ≤ (22 / 100 : ℝ) * ((109 / 100 : ℝ) * E) := by
        have h1 := mul_le_mul_of_nonneg_left h22 hl_nn
        have h2 := mul_le_mul_of_nonneg_left hl_109 (by norm_num : (0 : ℝ) ≤ 22 / 100)
        linarith only [h1, h2]
      linarith only [hmul_c, hcu, hprod, hl2_le, hE_pos]
    rw [mul_div_assoc']
    exact (le_div_iff₀ hc_pos).mpr (by linarith only [hstep])

/-- Elementary 3-line bound for `c > 0.7`: `direct W o b / c ≤ 66 / 100` (from `rem_core` at `r = 1/125`). -/
private theorem direct_ratio_le_66 (hw : IsProductPositive W) (ht : W.trace = 1)
    (hs : Stationary W o b) (hc7 : (7 / 10 : ℝ) < val W (o, b))
    (hl_10900 : flank W o b + flank (rev W) b o ≤ 109 / 10000) :
    direct W o b ≤ (66 / 100 : ℝ) * val W (o, b) := by
  let c := val W (o, b)
  let l := flank W o b + flank (rev W) b o
  let u := direct W o b
  have hc_pos : 0 < c := by linarith only [hc7]
  have hl_nn : 0 ≤ l := add_nonneg (Band.flank_nn hw o b) (Band.flank_nn (rev_bp hw) b o)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  obtain ⟨hL0, _⟩ := rem_core hw hs hc_pos (show (0 : ℝ) < 1 / 125 by norm_num)
  have hY_tr : (restW W o b).trace.re = 1 - c - u ^ 2 / c := by
    rw [restW, trace_sub, Complex.sub_re, ht, Complex.one_re, model_trace hw.1 hs]
    change 1 - c⁻¹ * (c ^ 2 + u ^ 2) = 1 - c - u ^ 2 / c
    field_simp [hc_pos.ne']; ring
  have hcore_tr : (core W o b).trace.re = 1 - c - l := by
    rw [core_trace, ht, Complex.one_re]; dsimp only [c, l, val]; ring
  have hamgm : flank (rev W) b o * flank W o b ≤ l ^ 2 / 4 := by
    have : 0 ≤ (flank W o b - flank (rev W) b o) ^ 2 := sq_nonneg _
    dsimp only [l]; linarith only [this]
  have htrJ := Repair.trace_J hw o b (1 / 125)
  have hpeak_eq : Repair.peak W o b = c := rfl
  have hrev_eq : Compress.rev W = Blocks.rev W := rfl
  rw [hY_tr, htrJ, hcore_tr, hpeak_eq, hrev_eq, mul_assoc] at hL0
  have hJ_le : ((1 + (1 / 125 : ℝ)⁻¹) / c) * (flank (rev W) b o * flank W o b) ≤
      ((1 + (1 / 125 : ℝ)⁻¹) / c) * (l ^ 2 / 4) :=
    mul_le_mul_of_nonneg_left hamgm (by positivity)
  have h0 : 0 ≤ (127 / 125 : ℝ) * (1 - c) - u ^ 2 / c - (127 / 125 : ℝ) * l +
      (63 / c) * l ^ 2 := by
    have hcoeff : 2 * ((1 + (1 / 125 : ℝ)⁻¹) / c * (l ^ 2 / 4)) = (63 / c) * l ^ 2 := by
      field_simp [hc_pos.ne']; ring
    dsimp only [l] at hL0 hJ_le hcoeff ⊢
    linarith only [hL0, hJ_le, hcoeff]
  have hl_cancel : (63 / c) * l ^ 2 ≤ (127 / 125 : ℝ) * l := by
    have h1 : 63 * l ≤ (127 / 125 : ℝ) * c := by nlinarith only [hl_10900, hc7]
    have h2 : (63 / c) * l ≤ 127 / 125 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos]; exact h1
    have h3 := mul_le_mul_of_nonneg_right h2 hl_nn
    linarith only [h3]
  have hu2_div : u ^ 2 / c ≤ (127 / 125 : ℝ) * (1 - c) := by linarith only [h0, hl_cancel]
  have hu2 : u ^ 2 ≤ (127 / 125 : ℝ) * c * (1 - c) := by
    have h := (div_le_iff₀ hc_pos).mp hu2_div
    linarith only [h]
  have hcmp : (127 / 125 : ℝ) * c * (1 - c) ≤ ((66 / 100 : ℝ) * c) ^ 2 := by
    nlinarith only [hc7, hc_pos]
  nlinarith only [hu2, hcmp, hu_nn, hc_pos]

/-! ## Section 3: Explicit Witness Construction `T` (`PROOF_v158.md §3`) -/

/-- Case 1 (`c ≤ 0.7`, `crossed W o b ≤ direct W o b`): `T = model W o b` satisfies `F2 (W - T) ≤ 6 (E / c)²`. -/
private theorem case1_dom (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hw : IsProductPositive W) (ht : W.trace = 1) (hs : Stationary W o b)
    (hc_pos : 0 < val W (o, b)) (hc_le7 : val W (o, b) ≤ 7 / 10)
    (hE_pos : 0 < 1 - (W * W).trace.re)
    (he_bound : 1 - (W * W).trace.re ≤ (41 / 1000 : ℝ) * val W (o, b) ^ 2)
    (hcoup : 4 * direct W o b * crossed W o b + val W (o, b) * (flank W o b + flank (rev W) b o) ≤
      1 - (W * W).trace.re)
    (hg : val W (o, b) ^ 2 * G2 W o b ≤ (4 / 3 : ℝ) * (1 - (W * W).trace.re) ^ 2)
    (hl_21 : flank W o b + flank (rev W) b o ≤ 21 / 1000)
    (hl_109 : flank W o b + flank (rev W) b o ≤ (109 / 100 : ℝ) * (1 - (W * W).trace.re))
    (hdom : crossed W o b ≤ direct W o b) :
    F2 (restW W o b) ≤ 6 * ((1 - (W * W).trace.re) / val W (o, b)) ^ 2 := by
  let c := val W (o, b)
  let l := flank W o b + flank (rev W) b o
  let u := direct W o b
  let v := crossed W o b
  let E := 1 - (W * W).trace.re
  let Y := restW W o b
  have hc_le1 : c ≤ 1 := by linarith only [hc_le7]
  have hl_nn : 0 ≤ l := add_nonneg (Band.flank_nn hw o b) (Band.flank_nn (rev_bp hw) b o)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hv_nn : 0 ≤ v := Real.sqrt_nonneg _
  have hY_herm : Y.IsHermitian := hw.1.sub (model_pos hc_pos).isHermitian
  have hY_stat : Stationary Y o b := rem_stationary hw.1 hc_pos
  have hY_cost := cost_all hY_herm hY_stat
  have hY_val : val Y (o, b) = 0 := by
    dsimp only [Y]; unfold val; rw [rem_head hw.1 hc_pos, Complex.zero_re]
  have hY_dir : direct Y o b = 0 := rem_direct hw.1 hc_pos
  have hY_cross : crossed Y o b = v := rem_cross hw.1 hs
  have hY_G2 : G2 Y o b = G2 W o b := by
    unfold G2
    rw [show Compress.rev Y = Blocks.rev Y from rfl, show Compress.rev W = Blocks.rev W from rfl]
    dsimp only [Y]
    rw [rem_spill hw.1 hs, ← rest_rev, rem_spill (rev_bp hw).1 hs.rev']
  have hY_p1 : F2 (piece Y o o) ≤ flank W o b ^ 2 := rem_diag hw hs hc_pos
  have hY_p2 : F2 (piece (rev Y) b b) ≤ flank (rev W) b o ^ 2 := by
    dsimp only [Y]
    rw [← rest_rev]
    exact rem_diag (rev_bp hw) hs.rev' hc_pos
  have hfl_sq : flank W o b ^ 2 + flank (rev W) b o ^ 2 ≤ l ^ 2 := by
    have := mul_nonneg (Band.flank_nn hw o b) (Band.flank_nn (rev_bp hw) b o)
    dsimp only [l]; linarith only [this]
  have hl2_ec : l ^ 2 ≤ (763 / 1000 : ℝ) ^ 2 * (E / c) ^ 2 := by
    have h1 : l ≤ (763 / 1000 : ℝ) * (E / c) := by
      rw [mul_div_assoc', le_div_iff₀ hc_pos]
      have hmul : l * c ≤ ((109 / 100 : ℝ) * E) * (7 / 10 : ℝ) :=
        mul_le_mul hl_109 hc_le7 hc_pos.le (by positivity)
      linarith only [hmul]
    have hsq1 := pow_le_pow_left₀ hl_nn h1 2
    rw [mul_pow] at hsq1
    exact hsq1
  have hG2_ec : G2 W o b ≤ (4 / 3 : ℝ) * (E / c) ^ 2 := by
    rw [div_pow, mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hc_pos)]
    linarith only [hg]
  have hcore_rt := (core_err_bound hn hm hw ht hs hc_pos hc_le1 hE_pos hcoup hl_21 hl_109 hdom).1
  have hcore_sq : F2 (core Y o b) ≤ (145 / 100 : ℝ) ^ 2 * (E / c) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcore_rt 2
    rw [Real.sq_sqrt (f2_nn _), mul_pow] at h1
    exact h1
  -- Lower bound `u² ≥ (39/100) c²` to get `2 v² ≤ (25/78) (E / c)²`.
  have hres := residual_bound (by omega : 0 < n) (by omega : 0 < m) hw hs
  rw [← hsq hw.1, ht, Complex.one_re] at hres
  have huv : 4 * u * v ≤ E := by
    have : 0 ≤ c * l := mul_nonneg hc_pos.le hl_nn
    linarith only [hcoup, this]
  have hv2_le : v ^ 2 ≤ E / 4 := by
    have : v ^ 2 ≤ u * v := by nlinarith only [hdom, hv_nn]
    linarith only [this, huv]
  have hcu : c * (1 - c) - u ^ 2 ≤ (3 / 4 : ℝ) * E := by
    have hww : (W * W).trace.re = 1 - E := by dsimp only [E]; ring
    rw [hww] at hres
    linarith only [hres, hv2_le]
  have hu2_lb : (39 / 100 : ℝ) * c ^ 2 ≤ u ^ 2 := by
    have hc1c : (3 / 7 : ℝ) * c ^ 2 ≤ c * (1 - c) := by nlinarith only [hc_pos, hc_le7]
    have he_c2 : E ≤ (41 / 1000 : ℝ) * c ^ 2 := he_bound
    linarith only [hc1c, hcu, he_c2, sq_nonneg c]
  have h2v2 : 2 * v ^ 2 ≤ (25 / 78 : ℝ) * (E / c) ^ 2 := by
    have hprod : 2 * v ^ 2 * ((39 / 100 : ℝ) * c ^ 2) ≤ 2 * (u * v) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hu2_lb (show 0 ≤ 2 * v ^ 2 by positivity)
      linarith only [h1]
    have huv2 : (u * v) ^ 2 ≤ (E / 4) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hu_nn hv_nn) (by linarith only [huv]) 2
    have hstep : c ^ 2 * (2 * v ^ 2) ≤ c ^ 2 * ((25 / 78 : ℝ) * (E / c) ^ 2) := by
      have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc_pos.ne'
      have hc2_eq : c ^ 2 * (E / c) ^ 2 = E ^ 2 := by rw [div_pow, mul_div_cancel₀ _ hc2_ne]
      rw [mul_left_comm (c ^ 2) (25 / 78 : ℝ), hc2_eq]
      linarith only [hprod, huv2]
    exact le_of_mul_le_mul_left hstep (sq_pos_of_pos hc_pos)
  rw [hY_val, hY_dir, hY_cross, hY_G2] at hY_cost
  linarith only [hY_cost, hY_p1, hY_p2, hfl_sq, hl2_ec, hG2_ec, hcore_sq, h2v2,
    sq_nonneg (E / c)]

/-- Algebraic 2D real rotation in `span {axis (o, b), u⁻¹ • ff W o b}` (`PROOF_v158.md §3`, `c > 0.7`). -/
private theorem case2_witness (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hw : IsProductPositive W) (ht : W.trace = 1) (hs : Stationary W o b)
    (hc7 : (7 / 10 : ℝ) < val W (o, b)) (hc_le1 : val W (o, b) ≤ 1)
    (hE_pos : 0 < 1 - (W * W).trace.re)
    (he_bound : 1 - (W * W).trace.re ≤ (41 / 1000 : ℝ) * val W (o, b) ^ 2)
    (hcoup : 4 * direct W o b * crossed W o b + val W (o, b) * (flank W o b + flank (rev W) b o) ≤
      1 - (W * W).trace.re)
    (hg : val W (o, b) ^ 2 * G2 W o b ≤ (4 / 3 : ℝ) * (1 - (W * W).trace.re) ^ 2)
    (hl_21 : flank W o b + flank (rev W) b o ≤ 21 / 1000)
    (hl_109 : flank W o b + flank (rev W) b o ≤ (109 / 100 : ℝ) * (1 - (W * W).trace.re))
    (hl_10900 : flank W o b + flank (rev W) b o ≤ 109 / 10000)
    (ha : IsAbsolutelyPPT R) :
    ∃ T : State n m, T.IsHermitian ∧ (T * T).trace.re = T.trace.re ^ 2 ∧
      0 ≤ (T * R).trace.re ∧
      F2 (W - T) ≤ 6 * ((1 - (W * W).trace.re) / val W (o, b)) ^ 2 := by
  let c := val W (o, b)
  let l := flank W o b + flank (rev W) b o
  let u := direct W o b
  let v := crossed W o b
  let eps := 1 - (W * W).trace.re
  have hc_pos : 0 < c := by linarith only [hc7]
  have hl_nn : 0 ≤ l := add_nonneg (Band.flank_nn hw o b) (Band.flank_nn (rev_bp hw) b o)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hv_nn : 0 ≤ v := Real.sqrt_nonneg _
  let X : Vec n m := ff W o b
  let Z : Vec n m := ff (partialTranspose W) o b
  have hvnX : vn X = u := ff_sz hw.1 o b
  have hvnZ : vn Z = v := ff_sz (Maximal.pt_hermitian hw.1) o b
  let c' : ℝ := c + u ^ 2 / c
  have hc'_ge : c ≤ c' := le_add_of_nonneg_right (by positivity)
  have hc'_pos : 0 < c' := lt_of_lt_of_le hc_pos hc'_ge
  let e0 : Vec n m := axis (o, b)
  let wL : Vec n m := ((Real.sqrt c' : ℝ) : ℂ) • e0 + (((Real.sqrt c')⁻¹ : ℝ) : ℂ) • Z
  let S : State n m := partialTranspose (vecMulVec wL (star wL))
  let PL : State n m := partialTranspose (vecMulVec Z (star Z))
  let PX : State n m := vecMulVec X (star X)
  have hPL_herm : PL.IsHermitian :=
    Maximal.pt_hermitian (posSemidef_vecMulVec_self_star Z).isHermitian
  have hPL_f2 : F2 PL = v ^ 4 := by
    rw [show F2 PL = F2 (vecMulVec Z (star Z)) from f2_pt _, dy_norm, hvnZ]; ring
  have hPX_f2 : F2 PX = u ^ 4 := by
    rw [dy_norm, hvnX]; ring
  -- Helper support facts for `X`, `Z`, `PL`.
  have hX_supp (p : Slot n m) (hp : p.1 = o ∨ p.2 = b) : X p = 0 := by
    rcases hp with h | h <;> simp [X, ff, h]
  have hZ_supp (p : Slot n m) (hp : p.1 = o ∨ p.2 = b) : Z p = 0 := by
    rcases hp with h | h <;> simp [Z, ff, h]
  have hPL_supp (p q : Slot n m) (h : p.1 = o ∨ p.2 = b ∨ q.1 = o ∨ q.2 = b) : PL p q = 0 := by
    change Z (p.1, q.2) * star (Z (q.1, p.2)) = 0
    rcases h with h1 | h2 | h3 | h4
    · rw [hZ_supp (p.1, q.2) (Or.inl h1), zero_mul]
    · rw [hZ_supp (q.1, p.2) (Or.inr h2), star_zero, mul_zero]
    · rw [hZ_supp (q.1, p.2) (Or.inl h3), star_zero, mul_zero]
    · rw [hZ_supp (p.1, q.2) (Or.inr h4), zero_mul]
  -- Exact 3-term decomposition of `S`.
  let M_UV : State n m := partialTranspose (strip (partialTranspose W) o b)
  have hS_decomp : S = c' • E (o, b) + M_UV + c'⁻¹ • PL := by
    ext ⟨i, j⟩ ⟨k, l'⟩
    have hsc : ((Real.sqrt c' : ℝ) : ℂ) * ((Real.sqrt c' : ℝ) : ℂ) = (c' : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc'_pos.le]
    have hsc1 : ((Real.sqrt c' : ℝ) : ℂ) * (((Real.sqrt c')⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hc'_pos), Complex.ofReal_one]
    have hsc2 : (((Real.sqrt c')⁻¹ : ℝ) : ℂ) * (((Real.sqrt c')⁻¹ : ℝ) : ℂ) = ((c'⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hc'_pos.le]
    have hE_entry : E (o, b) (i, j) (k, l') = e0 (i, l') * star (e0 (k, j)) := by
      by_cases hi : i = o <;> by_cases hj : j = b <;> by_cases hk : k = o <;> by_cases hl : l' = b <;>
        simp [E, e0, axis, vecMulVec_apply, hi, hj, hk, hl]
    have hst (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    simp only [S, M_UV, PL, strip, partialTranspose, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul, vecMulVec_apply, Pi.star_apply, wL, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, star_add, star_mul, hst, hE_entry]
    linear_combination (e0 (i, l') * star (e0 (k, j))) * hsc +
      (e0 (i, l') * star (Z (k, j)) + Z (i, l') * star (e0 (k, j))) * hsc1 +
      (Z (i, l') * star (Z (k, j))) * hsc2
  -- Construct the algebraic 2D real rotation `O` in `span {e0, u⁻¹ • X}`.
  have hO_ex : ∃ O : State n m,
      O ∈ unitaryGroup (Slot n m) ℂ ∧
      O * (c' • E (o, b)) * star O = model W o b ∧
      O * M_UV * star O = M_UV ∧
      (∀ p q : Slot n m, ((p.1 = o ∨ p.2 = b) ∧ p ≠ (o, b)) ∨
        ((q.1 = o ∨ q.2 = b) ∧ q ≠ (o, b)) → (O * PL * star O) p q = 0) ∧
      F2 ((O - 1) * PL) ≤ (u / c) ^ 2 * F2 PL := by
    by_cases hu0 : u = 0
    · refine ⟨1, Submonoid.one_mem _, ?_, by simp, ?_, ?_⟩
      · have hX0 : X = 0 := by
          funext p
          have hsum : ∑ q : Slot n m, ‖X q‖ ^ 2 = 0 := by
            rw [← vn_sum, hvnX, hu0]; norm_num
          have hq := Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg ‖X q‖) |>.mp hsum p (mem_univ p)
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hq)
        have hcol : Repair.col W o b = (c : ℂ) • e0 := by
          funext ⟨i, j⟩
          by_cases hi : i = o <;> by_cases hj : j = b
          · rw [hi, hj, Repair.col_apply, Pi.smul_apply, smul_eq_mul]
            have he1 : e0 (o, b) = 1 := by simp [e0, axis]
            rw [he1, mul_one]; exact diag_real hw.1 (o, b)
          · rw [hi, Repair.col_apply, ← hw.1.apply, hs.2 j hj, star_zero]; simp [e0, axis, hj]
          · rw [hj, Repair.col_apply, ← hw.1.apply, hs.1 i hi, star_zero]; simp [e0, axis, hi]
          · have hXp := congrFun hX0 (i, j)
            simp only [X, ff, hi, hj, ↓reduceIte, Pi.zero_apply] at hXp
            simp [Repair.col_apply, hXp, e0, axis, hi, hj]
        ext p q
        have hc'eq : c' = c := by dsimp only [c']; rw [hu0]; norm_num
        simp only [Matrix.one_mul, star_one, Matrix.mul_one, hc'eq, model, Repair.rank, hcol,
          Matrix.smul_apply, Complex.real_smul, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
          E, e0, axis]
        by_cases hp : p = (o, b) <;> by_cases hq : q = (o, b)
        · rw [hp, hq]
          have hst (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
          simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
            star_one, mul_one, hst]
          dsimp only [c]
          have hcC : ((val W (o, b) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
          rw [Complex.ofReal_inv]
          field_simp [hcC]
        · simp [hp, hq]
        · simp [hp, hq]
        · simp [hp, hq]
      · intro p q hpq
        simp only [Matrix.one_mul, star_one, Matrix.mul_one]
        rcases hpq with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact hPL_supp p q (by tauto)
        · exact hPL_supp p q (by tauto)
      · simp only [sub_self, Matrix.zero_mul, F2, Matrix.zero_apply, norm_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0), sum_const_zero]
        positivity
    · have hu_pos : 0 < u := lt_of_le_of_ne hu_nn (Ne.symm hu0)
      let Xh : Vec n m := ((u⁻¹ : ℝ) : ℂ) • X
      have hXh_supp (p : Slot n m) (hp : p.1 = o ∨ p.2 = b) : Xh p = 0 := by
        simp [Xh, hX_supp p hp]
      have he0_dot : star e0 ⬝ᵥ e0 = 1 := by
        change ip (axis (o, b)) (axis (o, b)) = 1
        rw [axis_ip]; simp [axis]
      have hXh_dot : star Xh ⬝ᵥ Xh = 1 := by
        simp only [Xh, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
        have hself : star X ⬝ᵥ X = ((u ^ 2 : ℝ) : ℂ) := by
          change ip X X = _; rw [self_ip, hvnX]
        rw [hself, ← Complex.ofReal_mul]
        have : u⁻¹ * u⁻¹ * u ^ 2 = 1 := by field_simp [hu_pos.ne']
        rw [this, Complex.ofReal_one]
      have he0_Xh : star e0 ⬝ᵥ Xh = 0 := by
        change ip (axis (o, b)) Xh = 0
        rw [axis_ip]; exact hXh_supp (o, b) (Or.inl rfl)
      have hXh_e0 : star Xh ⬝ᵥ e0 = 0 := by
        change ip Xh (axis (o, b)) = 0
        rw [flip_ip, axis_ip, hXh_supp (o, b) (Or.inl rfl), star_zero]
      let α : ℝ := Real.sqrt (c / c')
      let β : ℝ := u / Real.sqrt (c * c')
      have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hc_pos hc'_pos)
      have hα_sq : α ^ 2 = c / c' := Real.sq_sqrt (div_pos hc_pos hc'_pos).le
      have hβ_sq : β ^ 2 = u ^ 2 / (c * c') := by
        dsimp only [β]; rw [div_pow, Real.sq_sqrt (mul_pos hc_pos hc'_pos).le]
      have hαβ : α ^ 2 + β ^ 2 = 1 := by
        rw [hα_sq, hβ_sq]; dsimp only [c']; field_simp [hc_pos.ne', hc'_pos.ne']
      let Q : State n m := vecMulVec e0 (star e0) + vecMulVec Xh (star Xh)
      let Jr : State n m := vecMulVec Xh (star e0) - vecMulVec e0 (star Xh)
      let O : State n m := 1 + ((α - 1 : ℝ) : ℂ) • Q + (β : ℂ) • Jr
      have hvv (x y z w : Vec n m) :
          vecMulVec x (star y) * vecMulVec z (star w) = (star y ⬝ᵥ z) • vecMulVec x (star w) := by
        ext p q
        simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
          smul_eq_mul, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      have hQQ : Q * Q = Q := by
        dsimp only [Q]
        rw [add_mul, mul_add, mul_add, hvv, hvv, hvv, hvv, he0_dot, hXh_dot, he0_Xh, hXh_e0]
        simp
      have hQJ : Q * Jr = Jr := by
        dsimp only [Q, Jr]
        rw [add_mul, mul_sub, mul_sub, hvv, hvv, hvv, hvv, he0_dot, hXh_dot, he0_Xh, hXh_e0]
        simp [sub_eq_add_neg, add_comm]
      have hJQ : Jr * Q = Jr := by
        dsimp only [Q, Jr]
        rw [sub_mul, mul_add, mul_add, hvv, hvv, hvv, hvv, he0_dot, hXh_dot, he0_Xh, hXh_e0]
        simp
      have hJJ : Jr * Jr = -Q := by
        dsimp only [Q, Jr]
        rw [sub_mul, mul_sub, mul_sub, hvv, hvv, hvv, hvv, he0_dot, hXh_dot, he0_Xh, hXh_e0]
        simp [sub_eq_add_neg, add_comm]
      have hQh : Qᴴ = Q := ((posSemidef_vecMulVec_self_star e0).isHermitian.add
        (posSemidef_vecMulVec_self_star Xh).isHermitian).eq
      have hJh : Jrᴴ = -Jr := by
        ext p q
        simp only [conjTranspose_apply, Matrix.neg_apply, Jr, Matrix.sub_apply, vecMulVec_apply,
          Pi.star_apply, star_sub, star_mul, star_star]
        ring
      have hOh : star O = 1 + ((α - 1 : ℝ) : ℂ) • Q - (β : ℂ) • Jr := by
        change Oᴴ = _
        simp only [O, conjTranspose_add, conjTranspose_one, conjTranspose_smul, hQh, hJh,
          Complex.star_def, Complex.conj_ofReal, smul_neg, sub_eq_add_neg]
      have hO_unit : O ∈ unitaryGroup (Slot n m) ℂ := by
        rw [mem_unitaryGroup_iff']
        change star O * O = 1
        rw [hOh]
        simp only [O, sub_mul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, hQQ, hQJ, hJQ, hJJ, smul_neg, smul_smul]
        have hαβC : (α : ℂ) ^ 2 + (β : ℂ) ^ 2 = 1 := by exact_mod_cast hαβ
        ext p q
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
          smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
        linear_combination (Q p q) * hαβC
      have hO_UV (p q : Slot n m) (hp : (p.1 = o ∨ p.2 = b) ∧ p ≠ (o, b)) :
          O p q = if p = q then 1 else 0 := by
        have he0p : e0 p = 0 := by simp [e0, axis, hp.2]
        have hXhp : Xh p = 0 := hXh_supp p hp.1
        simp [O, Q, Jr, vecMulVec_apply, he0p, hXhp, Matrix.one_apply]
      have hO_UV' (p q : Slot n m) (hq : (q.1 = o ∨ q.2 = b) ∧ q ≠ (o, b)) :
          O p q = if p = q then 1 else 0 := by
        have he0q : e0 q = 0 := by simp [e0, axis, hq.2]
        have hXhq : Xh q = 0 := hXh_supp q hq.1
        simp [O, Q, Jr, vecMulVec_apply, he0q, hXhq, Matrix.one_apply]
      refine ⟨O, hO_unit, ?_, ?_, ?_, ?_⟩
      · -- `O * (c' • E (o, b)) * star O = model W o b`
        have hOe0 : O *ᵥ e0 = (α : ℂ) • e0 + (β : ℂ) • Xh := by
          have hvmv (x y : Vec n m) : vecMulVec x (star y) *ᵥ e0 = (star y ⬝ᵥ e0) • x := by
            funext p
            simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
          simp only [O, Q, Jr, add_mulVec, sub_mulVec, one_mulVec, smul_mulVec, hvmv,
            he0_dot, hXh_e0, one_smul, zero_smul, add_zero, sub_zero]
          funext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
        have hcol : Repair.col W o b = (c : ℂ) • e0 + X := by
          funext ⟨i, j⟩
          by_cases hi : i = o <;> by_cases hj : j = b
          · rw [hi, hj, Repair.col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              hX_supp (o, b) (Or.inl rfl), add_zero]
            have he1 : e0 (o, b) = 1 := by simp [e0, axis]
            rw [he1, mul_one]; exact diag_real hw.1 (o, b)
          · rw [hi, Repair.col_apply, ← hw.1.apply, hs.2 j hj, star_zero]; simp [e0, axis, X, ff, hj]
          · rw [hj, Repair.col_apply, ← hw.1.apply, hs.1 i hi, star_zero]; simp [e0, axis, X, ff, hi]
          · simp [Repair.col_apply, e0, axis, X, ff, hi, hj]
        have hsc_e0 : ((Real.sqrt c' : ℝ) : ℂ) • (O *ᵥ e0) =
            (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • Repair.col W o b := by
          rw [hOe0, hcol]
          have h1 : Real.sqrt c' * α = (Real.sqrt c)⁻¹ * c := by
            dsimp only [α]
            rw [← Real.sqrt_mul hc'_pos.le, mul_div_cancel₀ _ hc'_pos.ne']
            field_simp [Real.sqrt_ne_zero'.mpr hc_pos]
            rw [Real.sq_sqrt hc_pos.le]
          have h2 : Real.sqrt c' * β * u⁻¹ = (Real.sqrt c)⁻¹ := by
            dsimp only [β]
            rw [Real.sqrt_mul hc_pos.le]
            field_simp [Real.sqrt_ne_zero'.mpr hc_pos, Real.sqrt_ne_zero'.mpr hc'_pos, hu_pos.ne']
          funext p
          simp only [Xh, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          calc ((Real.sqrt c' : ℝ) : ℂ) * ((α : ℂ) * e0 p + (β : ℂ) * (((u⁻¹ : ℝ) : ℂ) * X p))
              = (((Real.sqrt c' * α : ℝ) : ℂ)) * e0 p +
                (((Real.sqrt c' * β * u⁻¹ : ℝ) : ℂ)) * X p := by push_cast; ring
            _ = ((((Real.sqrt c)⁻¹ * c : ℝ) : ℂ)) * e0 p +
                (((Real.sqrt c)⁻¹ : ℝ) : ℂ) * X p := by rw [h1, h2]
            _ = (((Real.sqrt c)⁻¹ : ℝ) : ℂ) * ((c : ℂ) * e0 p + X p) := by push_cast; ring
        have hE_proj : c' • E (o, b) =
            vecMulVec (((Real.sqrt c' : ℝ) : ℂ) • e0) (star (((Real.sqrt c' : ℝ) : ℂ) • e0)) := by
          ext p q
          have hsc : ((Real.sqrt c' : ℝ) : ℂ) * ((Real.sqrt c' : ℝ) : ℂ) = (c' : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc'_pos.le]
          simp only [Matrix.smul_apply, Complex.real_smul, vecMulVec_apply, Pi.star_apply,
            Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal, E, e0, axis]
          by_cases hp : p = (o, b) <;> by_cases hq : q = (o, b)
          · subst hp; subst hq; simp [hsc]
          · simp [hp, hq]
          · simp [hp, hq]
          · simp [hp, hq]
        rw [hE_proj]
        change O * Maximal.proj (((Real.sqrt c' : ℝ) : ℂ) • e0) * star O = model W o b
        rw [Maximal.proj_conj, mulVec_smul, hsc_e0]
        ext p q
        have hsc_inv : (((Real.sqrt c)⁻¹ : ℝ) : ℂ) * (((Real.sqrt c)⁻¹ : ℝ) : ℂ) = ((c⁻¹ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hc_pos.le]
        have hst (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
        simp only [Maximal.proj, model, Repair.rank, Matrix.smul_apply, Complex.real_smul,
          vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, hst]
        linear_combination (Repair.col W o b p * star (Repair.col W o b q)) * hsc_inv
      · -- `O * M_UV * star O = M_UV`
        have hM_supp (p q : Slot n m)
            (h : ¬(((p.1 = o ∨ p.2 = b) ∧ p ≠ (o, b)) ∧ ((q.1 = o ∨ q.2 = b) ∧ q ≠ (o, b)))) :
            M_UV p q = 0 := by
          change Z (p.1, q.2) * star (e0 (q.1, p.2)) + e0 (p.1, q.2) * star (Z (q.1, p.2)) = 0
          have ht1 : Z (p.1, q.2) * star (e0 (q.1, p.2)) = 0 := by
            by_cases h1 : q.1 = o ∧ p.2 = b
            · by_cases h2 : p.1 = o ∨ q.2 = b
              · rw [hZ_supp (p.1, q.2) h2, zero_mul]
              · push Not at h2
                exfalso; apply h
                exact ⟨⟨Or.inr h1.2, by intro he; exact h2.1 (congrArg Prod.fst he)⟩,
                  ⟨Or.inl h1.1, by intro he; exact h2.2 (congrArg Prod.snd he)⟩⟩
            · have : (q.1, p.2) ≠ (o, b) := fun he => h1 ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
              simp [e0, axis, this]
          have ht2 : e0 (p.1, q.2) * star (Z (q.1, p.2)) = 0 := by
            by_cases h1 : p.1 = o ∧ q.2 = b
            · by_cases h2 : q.1 = o ∨ p.2 = b
              · rw [hZ_supp (q.1, p.2) h2, star_zero, mul_zero]
              · push Not at h2
                exfalso; apply h
                exact ⟨⟨Or.inl h1.1, by intro he; exact h2.2 (congrArg Prod.snd he)⟩,
                  ⟨Or.inr h1.2, by intro he; exact h2.1 (congrArg Prod.fst he)⟩⟩
            · have : (p.1, q.2) ≠ (o, b) := fun he => h1 ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
              simp [e0, axis, this]
          rw [ht1, ht2, add_zero]
        have hOM' : O * M_UV = M_UV := by
          ext p q
          by_cases hp : (p.1 = o ∨ p.2 = b) ∧ p ≠ (o, b)
          · rw [Matrix.mul_apply]; simp_rw [hO_UV p _ hp]; simp
          · rw [hM_supp p q (fun hc => hp hc.1), Matrix.mul_apply]
            refine Finset.sum_eq_zero fun r _ => ?_
            by_cases hr : (r.1 = o ∨ r.2 = b) ∧ r ≠ (o, b)
            · rw [hO_UV' p r hr]
              have hne : p ≠ r := fun he => hp (he ▸ hr)
              simp [hne]
            · rw [hM_supp r q (fun hc => hr hc.1), mul_zero]
        have hMO' : M_UV * star O = M_UV := by
          ext p q
          by_cases hq : (q.1 = o ∨ q.2 = b) ∧ q ≠ (o, b)
          · rw [Matrix.mul_apply]
            have hstar (r : Slot n m) : (star O) r q = if r = q then 1 else 0 := by
              change star (O q r) = _
              rw [hO_UV q r hq]
              by_cases he : r = q
              · subst he; simp
              · simp [he, Ne.symm he]
            simp_rw [hstar]; simp
          · rw [hM_supp p q (fun hc => hq hc.2), Matrix.mul_apply]
            refine Finset.sum_eq_zero fun r _ => ?_
            by_cases hr : (r.1 = o ∨ r.2 = b) ∧ r ≠ (o, b)
            · have hstar : (star O) r q = 0 := by
                change star (O q r) = 0
                rw [hO_UV' q r hr]
                have hne : q ≠ r := fun he => hq (he ▸ hr)
                simp [hne]
              rw [hstar, mul_zero]
            · rw [hM_supp p r (fun hc => hr hc.2), zero_mul]
        rw [hOM', hMO']
      · -- `(O * PL * star O) p q = 0` whenever `p ∈ U ∪ V` or `q ∈ U ∪ V`.
        intro p q hpq
        rcases hpq with hp | hq
        · rw [Matrix.mul_assoc, Matrix.mul_apply]
          simp only [hO_UV p _ hp, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun r _ => by rw [hPL_supp p r (by tauto), zero_mul]
        · rw [Matrix.mul_apply]
          have hstar (r : Slot n m) : (star O) r q = if r = q then 1 else 0 := by
            change star (O q r) = _
            rw [hO_UV q r hq]
            by_cases he : r = q
            · subst he; simp
            · simp [he, Ne.symm he]
          simp only [hstar, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun r _ => by rw [hPL_supp r q (by tauto), mul_zero]
      · -- `F2 ((O - 1) * PL) ≤ (u / c)² * F2 PL` via `(O - 1)ᴴ * (O - 1) = (2 - 2 α) • Q`.
        have hOm1 : (O - 1)ᴴ * (O - 1) = ((2 - 2 * α : ℝ) : ℂ) • Q := by
          have h1 : (O - 1)ᴴ * (O - 1) = Oᴴ * O - Oᴴ - O + 1 := by
            rw [conjTranspose_sub, conjTranspose_one]
            simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
            abel
          rw [h1, show Oᴴ * O = 1 from mem_unitaryGroup_iff'.mp hO_unit]
          change (1 : State n m) - star O - O + 1 = _
          rw [hOh]
          ext p q
          simp only [O, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          push_cast; ring
        have hF2_eq : F2 ((O - 1) * PL) = (2 - 2 * α) * F2 (Q * PL) := by
          have hf2_ah (M : State n m) : F2 M = (Mᴴ * M).trace.re := by
            rw [← Blocks.F2_adj M, ← Blocks.F2_trace Mᴴ, conjTranspose_conjTranspose]
          rw [hf2_ah, hf2_ah, conjTranspose_mul, conjTranspose_mul, hQh]
          have h1 : (PLᴴ * (O - 1)ᴴ * ((O - 1) * PL)).trace =
              (((2 - 2 * α : ℝ) : ℂ) • (PLᴴ * Q * PL)).trace := by
            calc (PLᴴ * (O - 1)ᴴ * ((O - 1) * PL)).trace
                = (PLᴴ * ((O - 1)ᴴ * (O - 1)) * PL).trace := by simp only [Matrix.mul_assoc]
              _ = (PLᴴ * (((2 - 2 * α : ℝ) : ℂ) • Q) * PL).trace := by rw [hOm1]
              _ = _ := by simp only [Matrix.mul_smul, Matrix.smul_mul]
          have h2 : (PLᴴ * Q * (Q * PL)).trace = (PLᴴ * Q * PL).trace := by
            calc (PLᴴ * Q * (Q * PL)).trace
                = (PLᴴ * (Q * Q) * PL).trace := by simp only [Matrix.mul_assoc]
              _ = _ := by rw [hQQ]
          rw [h1, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, h2]
        have hQ_PL_le : F2 (Q * PL) ≤ F2 PL := by
          have he0_PL : vecMulVec e0 (star e0) * PL = 0 := by
            ext p q
            rw [Matrix.mul_apply]
            refine Finset.sum_eq_zero fun r _ => ?_
            by_cases hr : r = (o, b)
            · subst hr; rw [hPL_supp (o, b) q (Or.inl rfl), mul_zero]
            · simp [vecMulVec_apply, e0, axis, hr]
          have hQPL : Q * PL = vecMulVec Xh (star Xh) * PL := by
            dsimp only [Q]; rw [add_mul, he0_PL, zero_add]
          rw [hQPL]
          have hentry (p q : Slot n m) :
              (vecMulVec Xh (star Xh) * PL) p q = Xh p * ∑ r, star (Xh r) * PL r q := by
            rw [Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by simp [vecMulVec_apply, mul_assoc]
          have hnorm_Xh : ∑ p : Slot n m, ‖Xh p‖ ^ 2 = 1 := by
            have hre := congrArg Complex.re hXh_dot
            simpa only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
              ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.one_re] using hre
          unfold F2
          simp_rw [hentry, norm_mul, mul_pow, ← Finset.mul_sum]
          rw [← Finset.sum_mul, hnorm_Xh, one_mul]
          have hcol (q : Slot n m) : ‖∑ r : Slot n m, star (Xh r) * PL r q‖ ^ 2 ≤
              ∑ r : Slot n m, ‖PL r q‖ ^ 2 := by
            have htri := norm_sum_le univ (fun r : Slot n m => star (Xh r) * PL r q)
            simp only [norm_mul, norm_star] at htri
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun r : Slot n m => ‖Xh r‖)
              (fun r : Slot n m => ‖PL r q‖)
            rw [hnorm_Xh, one_mul] at hcs
            exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
          calc ∑ q : Slot n m, ‖∑ r : Slot n m, star (Xh r) * PL r q‖ ^ 2
              ≤ ∑ q : Slot n m, ∑ r : Slot n m, ‖PL r q‖ ^ 2 := Finset.sum_le_sum fun q _ => hcol q
            _ = ∑ r : Slot n m, ∑ q : Slot n m, ‖PL r q‖ ^ 2 := Finset.sum_comm
        have h2m2a : 2 - 2 * α ≤ (u / c) ^ 2 := by
          have h1a : 2 - 2 * α = 2 * (1 - α ^ 2) / (1 + α) := by
            field_simp [(show (0 : ℝ) < 1 + α by linarith only [hα_pos]).ne']; ring
          have h1ma2 : 1 - α ^ 2 = u ^ 2 / (c * c') := by
            rw [hα_sq]; dsimp only [c']; field_simp [hc_pos.ne', hc'_pos.ne']; ring
          have hden : 2 * c ≤ c' * (1 + α) := by
            have hc_le_sc : c ≤ c' * α := by
              have hsq1 : c ^ 2 ≤ (c' * α) ^ 2 := by
                rw [mul_pow, hα_sq, sq c', mul_assoc, mul_div_cancel₀ _ hc'_pos.ne']
                nlinarith only [hc_pos, hc'_ge]
              have hca_pos : 0 < c' * α := mul_pos hc'_pos hα_pos
              nlinarith only [hsq1, hc_pos, hca_pos]
            linarith only [hc'_ge, hc_le_sc]
          rw [h1a, h1ma2, div_pow]
          rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hc_pos)]
          have hstep : 2 * (u ^ 2 / (c * c')) * c ^ 2 = (2 * c) * (u ^ 2 / c') := by
            field_simp [hc_pos.ne', hc'_pos.ne']
          rw [hstep]
          have hstep2 : u ^ 2 * (1 + α) = (c' * (1 + α)) * (u ^ 2 / c') := by
            field_simp [hc'_pos.ne']
          rw [hstep2]
          exact mul_le_mul_of_nonneg_right hden (by positivity)
        rw [hF2_eq]
        have h2m2a_nn : 0 ≤ 2 - 2 * α := by
          have hα1 : α ≤ 1 := by
            have : α ^ 2 ≤ 1 := by rw [hα_sq]; exact (div_le_one hc'_pos).mpr hc'_ge
            nlinarith only [this, hα_pos]
          linarith only [hα1]
        exact (mul_le_mul_of_nonneg_left hQ_PL_le h2m2a_nn).trans
          (mul_le_mul_of_nonneg_right h2m2a (f2_nn PL))
  obtain ⟨O, hO_unit, hO_E, hO_UV, hO_PL_supp, hO_PL_err⟩ := hO_ex
  let T : State n m := O * S * star O
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · -- `T.IsHermitian`
    have hSh : S.IsHermitian :=
      Maximal.pt_hermitian (posSemidef_vecMulVec_self_star wL).isHermitian
    rw [IsHermitian]
    change (O * S * Oᴴ)ᴴ = O * S * Oᴴ
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul, hSh.eq, Matrix.mul_assoc]
  · -- `(T * T).trace.re = T.trace.re ^ 2`
    have htrT : T.trace = (vecMulVec wL (star wL)).trace := by
      dsimp only [T]
      rw [Matrix.trace_mul_cycle, mem_unitaryGroup_iff'.mp hO_unit, one_mul, pt_tr]
    have hT2 : (T * T).trace = (vecMulVec wL (star wL) * vecMulVec wL (star wL)).trace := by
      dsimp only [T]
      rw [Bridge.trace_conj_mul_conj hO_unit, pt_trace_pair]
    have hre_sq : (vecMulVec wL (star wL) * vecMulVec wL (star wL)).trace.re =
        (vecMulVec wL (star wL)).trace.re ^ 2 := by
      rw [hsq (posSemidef_vecMulVec_self_star wL).isHermitian, dy_norm, trace_vecMulVec,
        dotProduct_comm, vn_sq]
    rw [htrT, hT2, hre_sq]
  · -- `0 ≤ (T * R).trace.re` via `IsAbsolutelyPPT R` at `star O`.
    have hOs_unit : star O ∈ unitaryGroup (Slot n m) ℂ := by
      rw [mem_unitaryGroup_iff]
      change star O * star (star O) = 1
      rw [star_star]
      exact mem_unitaryGroup_iff'.mp hO_unit
    have hR_ppt : IsPPT (star O * R * O) := by
      simpa only [star_star] using ha (star O) hOs_unit
    have htr_eq : (T * R).trace =
        (vecMulVec wL (star wL) * partialTranspose (star O * R * O)).trace := by
      calc (O * S * star O * R).trace
          = (O * (S * star O * R)).trace := by simp only [Matrix.mul_assoc]
        _ = (S * star O * R * O).trace := Matrix.trace_mul_comm O _
        _ = (S * (star O * R * O)).trace := by simp only [Matrix.mul_assoc]
        _ = (vecMulVec wL (star wL) * partialTranspose (star O * R * O)).trace := by
            dsimp only [S]; exact pt_trace_swap (vecMulVec wL (star wL)) (star O * R * O)
    rw [htr_eq, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    exact (Complex.nonneg_iff.mp (hR_ppt.dotProduct_mulVec_nonneg wL)).1
  · -- `F2 (W - T) ≤ 6 * (eps / c)²`
    have hT_decomp : T = model W o b + M_UV + c'⁻¹ • (O * PL * star O) := by
      dsimp only [T]
      rw [hS_decomp, mul_add, mul_add, add_mul, add_mul, hO_E, hO_UV, Matrix.mul_smul, Matrix.smul_mul]
    let Zblk : State n m := core (restW W o b) o b - c'⁻¹ • (O * PL * star O)
    -- Step A: Disjoint block decomposition of `F2 (W - T)`.
    have hF2_split : F2 (W - T) = F2 Zblk +
        (F2 (restW W o b) - F2 (core (restW W o b) o b) - 2 * v ^ 2) := by
      have hWT : W - T = restW W o b - M_UV - c'⁻¹ • (O * PL * star O) := by
        rw [hT_decomp, restW]; abel
      have h2v2 : 2 * v ^ 2 = ∑ p : Slot n m, ∑ q : Slot n m, ‖M_UV p q‖ ^ 2 := by
        have hM_f2 : F2 M_UV = F2 (strip (partialTranspose W) o b) := f2_pt _
        have hstrip_f2 : F2 (strip (partialTranspose W) o b) = 2 * v ^ 2 := by
          change ∑ p : Slot n m, ∑ q : Slot n m,
            ‖(vecMulVec Z (star e0) + vecMulVec e0 (star Z)) p q‖ ^ 2 = 2 * v ^ 2
          have hentry (p q : Slot n m) :
              ‖(vecMulVec Z (star e0) + vecMulVec e0 (star Z)) p q‖ ^ 2 =
                ‖Z p * star (e0 q)‖ ^ 2 + ‖e0 p * star (Z q)‖ ^ 2 := by
            change ‖Z p * star (e0 q) + e0 p * star (Z q)‖ ^ 2 = _
            by_cases hp : p = (o, b)
            · rw [hp, hZ_supp (o, b) (Or.inl rfl)]; simp
            · have he0p : e0 p = 0 := by simp [e0, axis, hp]
              rw [he0p]; simp
          simp_rw [hentry, Finset.sum_add_distrib]
          have h1 : ∑ p : Slot n m, ∑ q : Slot n m, ‖Z p * star (e0 q)‖ ^ 2 = v ^ 2 := by
            have : ∀ p q, ‖Z p * star (e0 q)‖ ^ 2 = if q = (o, b) then ‖Z p‖ ^ 2 else 0 := by
              intro p q; by_cases hq : q = (o, b) <;> simp [e0, axis, hq]
            simp only [this, Finset.sum_ite_eq', mem_univ, ↓reduceIte, ← vn_sum, hvnZ]
          have h2 : ∑ p : Slot n m, ∑ q : Slot n m, ‖e0 p * star (Z q)‖ ^ 2 = v ^ 2 := by
            have : ∀ p q, ‖e0 p * star (Z q)‖ ^ 2 = if p = (o, b) then ‖Z q‖ ^ 2 else 0 := by
              intro p q; by_cases hp : p = (o, b) <;> simp [e0, axis, hp]
            simp_rw [this]
            rw [Finset.sum_comm]
            simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte, ← vn_sum, hvnZ]
          rw [h1, h2]; ring
        exact hstrip_f2.symm.trans hM_f2.symm
      rw [h2v2]
      have hterm (p q : Slot n m) :
          ‖(W - T) p q‖ ^ 2 + ‖core (restW W o b) o b p q‖ ^ 2 + ‖M_UV p q‖ ^ 2 =
            ‖Zblk p q‖ ^ 2 + ‖restW W o b p q‖ ^ 2 := by
        rw [hWT]
        by_cases hp_uv : (p.1 = o ∨ p.2 = b) ∧ p ≠ (o, b)
        · have hcf : (O * PL * star O) p q = 0 := hO_PL_supp p q (Or.inl hp_uv)
          have hcore0 : core (restW W o b) o b p q = 0 := by
            rcases hp_uv.1 with h | h <;> simp [core, masked, veil, GurvitsBarnum.kroneckerVec, h]
          have hZ0 : Zblk p q = 0 := by simp [Zblk, hcore0, hcf]
          have hrem : restW W o b p q = W p q := rem_left hw.1 hs hp_uv q
          by_cases hq_uv : (q.1 = o ∨ q.2 = b) ∧ q ≠ (o, b)
          · by_cases hcross : (p.1 = o ∧ q.2 = b) ∨ (q.1 = o ∧ p.2 = b)
            · have hM_eq : M_UV p q = W p q := by
                rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have hp2 : p.2 ≠ b := fun he => hp_uv.2 (Prod.ext h1 he)
                  have hq1 : q.1 ≠ o := fun he => hq_uv.2 (Prod.ext he h2)
                  change Z (p.1, q.2) * star (e0 (q.1, p.2)) + e0 (p.1, q.2) * star (Z (q.1, p.2)) = _
                  rw [hZ_supp (p.1, q.2) (Or.inl h1), zero_mul, zero_add]
                  have he1 : e0 (p.1, q.2) = 1 := by simp [e0, axis, h1, h2]
                  rw [he1, one_mul]
                  simp only [Z, ff, hq1, hp2, ↓reduceIte]
                  change star (W (q.1, b) (o, p.2)) = W p q
                  rw [hw.1.apply, ← h1, ← h2]
                · have hq2 : q.2 ≠ b := fun he => hq_uv.2 (Prod.ext h1 he)
                  have hp1 : p.1 ≠ o := fun he => hp_uv.2 (Prod.ext he h2)
                  change Z (p.1, q.2) * star (e0 (q.1, p.2)) + e0 (p.1, q.2) * star (Z (q.1, p.2)) = _
                  rw [hZ_supp (q.1, p.2) (Or.inl h1), star_zero, mul_zero, add_zero]
                  have he1 : e0 (q.1, p.2) = 1 := by simp [e0, axis, h1, h2]
                  rw [he1, star_one, mul_one]
                  simp only [Z, ff, hp1, hq2, ↓reduceIte]
                  change W (p.1, b) (o, q.2) = W p q
                  rw [← h1, ← h2]
              simp [hcf, hcore0, hZ0, hrem, hM_eq]
            · have hM0 : M_UV p q = 0 := by
                change Z (p.1, q.2) * star (e0 (q.1, p.2)) + e0 (p.1, q.2) * star (Z (q.1, p.2)) = 0
                have h1 : e0 (q.1, p.2) = 0 := by
                  simp [e0, axis]; intro hq1 hp2; exact hcross (Or.inr ⟨hq1, hp2⟩)
                have h2 : e0 (p.1, q.2) = 0 := by
                  simp [e0, axis]; intro hp1 hq2; exact hcross (Or.inl ⟨hp1, hq2⟩)
                simp [h1, h2]
              simp [hcf, hcore0, hZ0, hM0]
          · have hM0 : M_UV p q = 0 := by
              change Z (p.1, q.2) * star (e0 (q.1, p.2)) + e0 (p.1, q.2) * star (Z (q.1, p.2)) = 0
              have ht1 : Z (p.1, q.2) * star (e0 (q.1, p.2)) = 0 := by
                by_cases h1 : q.1 = o ∧ p.2 = b
                · by_cases h2 : q.2 = b
                  · rw [hZ_supp (p.1, q.2) (Or.inr h2), zero_mul]
                  · exfalso; exact hq_uv ⟨Or.inl h1.1, fun he => h2 (congrArg Prod.snd he)⟩
                · have : (q.1, p.2) ≠ (o, b) := fun he => h1 ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
                  simp [e0, axis, this]
              have ht2 : e0 (p.1, q.2) * star (Z (q.1, p.2)) = 0 := by
                by_cases h1 : p.1 = o ∧ q.2 = b
                · by_cases h2 : q.1 = o
                  · rw [hZ_supp (q.1, p.2) (Or.inl h2), star_zero, mul_zero]
                  · exfalso; exact hq_uv ⟨Or.inr h1.2, fun he => h2 (congrArg Prod.fst he)⟩
                · have : (p.1, q.2) ≠ (o, b) := fun he => h1 ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
                  simp [e0, axis, this]
              rw [ht1, ht2, add_zero]
            simp [hcf, hcore0, hZ0, hM0]
        · by_cases hq_uv : (q.1 = o ∨ q.2 = b) ∧ q ≠ (o, b)
          · have hcf : (O * PL * star O) p q = 0 := hO_PL_supp p q (Or.inr hq_uv)
            have hcore0 : core (restW W o b) o b p q = 0 := by
              rcases hq_uv.1 with h | h <;> simp [core, masked, veil, GurvitsBarnum.kroneckerVec, h]
            have hZ0 : Zblk p q = 0 := by simp [Zblk, hcore0, hcf]
            have hM0 : M_UV p q = 0 := by
              change Z (p.1, q.2) * star (e0 (q.1, p.2)) + e0 (p.1, q.2) * star (Z (q.1, p.2)) = 0
              have ht1 : Z (p.1, q.2) * star (e0 (q.1, p.2)) = 0 := by
                by_cases h1 : q.1 = o ∧ p.2 = b
                · by_cases h2 : p.1 = o
                  · rw [hZ_supp (p.1, q.2) (Or.inl h2), zero_mul]
                  · exfalso; exact hp_uv ⟨Or.inr h1.2, fun he => h2 (congrArg Prod.fst he)⟩
                · have : (q.1, p.2) ≠ (o, b) := fun he => h1 ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
                  simp [e0, axis, this]
              have ht2 : e0 (p.1, q.2) * star (Z (q.1, p.2)) = 0 := by
                by_cases h1 : p.1 = o ∧ q.2 = b
                · by_cases h2 : p.2 = b
                  · rw [hZ_supp (q.1, p.2) (Or.inr h2), star_zero, mul_zero]
                  · exfalso; exact hp_uv ⟨Or.inl h1.1, fun he => h2 (congrArg Prod.snd he)⟩
                · have : (p.1, q.2) ≠ (o, b) := fun he => h1 ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
                  simp [e0, axis, this]
              rw [ht1, ht2, add_zero]
            simp [hcf, hcore0, hZ0, hM0]
          · -- Both `p, q ∈ {00} ∪ F`!
            have hM0 : M_UV p q = 0 := by
              change Z (p.1, q.2) * star (e0 (q.1, p.2)) + e0 (p.1, q.2) * star (Z (q.1, p.2)) = 0
              have ht1 : Z (p.1, q.2) * star (e0 (q.1, p.2)) = 0 := by
                by_cases h1 : q.1 = o ∧ p.2 = b
                · by_cases h2 : p.1 = o
                  · rw [hZ_supp (p.1, q.2) (Or.inl h2), zero_mul]
                  · exfalso; exact hp_uv ⟨Or.inr h1.2, fun he => h2 (congrArg Prod.fst he)⟩
                · have : (q.1, p.2) ≠ (o, b) := fun he => h1 ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
                  simp [e0, axis, this]
              have ht2 : e0 (p.1, q.2) * star (Z (q.1, p.2)) = 0 := by
                by_cases h1 : p.1 = o ∧ q.2 = b
                · by_cases h2 : p.2 = b
                  · rw [hZ_supp (q.1, p.2) (Or.inr h2), star_zero, mul_zero]
                  · exfalso; exact hp_uv ⟨Or.inl h1.1, fun he => h2 (congrArg Prod.snd he)⟩
                · have : (p.1, q.2) ≠ (o, b) := fun he => h1 ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
                  simp [e0, axis, this]
              rw [ht1, ht2, add_zero]
            have hcore_eq : restW W o b p q = core (restW W o b) o b p q := by
              by_cases hp0 : p = (o, b)
              · subst hp0
                rw [rem_head hw.1 hc_pos q]
                simp [core, masked, veil, GurvitsBarnum.kroneckerVec]
              · by_cases hq0 : q = (o, b)
                · subst hq0
                  have hYh : (restW W o b).IsHermitian := hw.1.sub (model_pos hc_pos).isHermitian
                  rw [← hYh.apply, rem_head hw.1 hc_pos p, star_zero]
                  simp [core, masked, veil, GurvitsBarnum.kroneckerVec]
                · have hp1 : p.1 ≠ o := fun h => hp_uv ⟨Or.inl h, hp0⟩
                  have hp2 : p.2 ≠ b := fun h => hp_uv ⟨Or.inr h, hp0⟩
                  have hq1 : q.1 ≠ o := fun h => hq_uv ⟨Or.inl h, hq0⟩
                  have hq2 : q.2 ≠ b := fun h => hq_uv ⟨Or.inr h, hq0⟩
                  simp [core, masked, veil, GurvitsBarnum.kroneckerVec, hp1, hp2, hq1, hq2]
            simp [Zblk, hM0, hcore_eq]
      have hsum := Finset.sum_congr rfl fun p (_ : p ∈ univ) =>
        Finset.sum_congr rfl fun q (_ : q ∈ univ) => hterm p q
      simp only [Finset.sum_add_distrib] at hsum
      change F2 (W - T) + F2 (core (restW W o b) o b) +
          ∑ p, ∑ q, ‖M_UV p q‖ ^ 2 = F2 Zblk + F2 (restW W o b) at hsum
      linarith only [hsum]
    -- Step B: Bound the complement blocks using `cost_all (restW W o b)`.
    have hY_herm : (restW W o b).IsHermitian := hw.1.sub (model_pos hc_pos).isHermitian
    have hY_cost := cost_all hY_herm (rem_stationary hw.1 hc_pos)
    have hY_val : val (restW W o b) (o, b) = 0 := by
      unfold val; rw [rem_head hw.1 hc_pos, Complex.zero_re]
    have hY_dir : direct (restW W o b) o b = 0 := rem_direct hw.1 hc_pos
    have hY_cross : crossed (restW W o b) o b = v := rem_cross hw.1 hs
    have hY_G2 : G2 (restW W o b) o b = G2 W o b := by
      unfold G2
      rw [show Compress.rev (restW W o b) = Blocks.rev (restW W o b) from rfl,
        show Compress.rev W = Blocks.rev W from rfl]
      rw [rem_spill hw.1 hs, ← rest_rev, rem_spill (rev_bp hw).1 hs.rev']
    have hcomp_le : F2 (restW W o b) - F2 (core (restW W o b) o b) - 2 * v ^ 2 ≤
        l ^ 2 + 2 * G2 W o b := by
      have hp1 := rem_diag hw hs hc_pos
      have hp2 : F2 (piece (rev (restW W o b)) b b) ≤ flank (rev W) b o ^ 2 := by
        rw [← rest_rev]; exact rem_diag (rev_bp hw) hs.rev' hc_pos
      have hfl_sq : flank W o b ^ 2 + flank (rev W) b o ^ 2 ≤ l ^ 2 := by
        have := mul_nonneg (Band.flank_nn hw o b) (Band.flank_nn (rev_bp hw) b o)
        dsimp only [l]; linarith only [this]
      rw [hY_val, hY_dir, hY_cross, hY_G2] at hY_cost
      linarith only [hY_cost, hp1, hp2, hfl_sq]
    -- Step C: Bound `√(F2 Zblk) ≤ 1.01 (eps / c) + 0.59 ((eps - c l) / c)`.
    have hZblk_rt : Real.sqrt (F2 Zblk) ≤
        (101 / 100 : ℝ) * (eps / c) + (59 / 100 : ℝ) * ((eps - c * l) / c) := by
      have hZ_split : Zblk =
          (core (restW W o b) o b - c⁻¹ • PL) +
          (c⁻¹ - c'⁻¹) • PL -
          c'⁻¹ • (O * PL * star O - PL) := by
        dsimp only [Zblk]
        ext p q
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul]
        push_cast; ring
      -- Sub-bound 1: `√(F2 (core (restW W o b) o b - c⁻¹ • PL)) ≤ 1.01 (eps/c) + (1/4) ((eps - c l)/c)`
      have hT1 : Real.sqrt (F2 (core (restW W o b) o b - c⁻¹ • PL)) ≤
          (101 / 100 : ℝ) * (eps / c) + (1 / 4 : ℝ) * ((eps - c * l) / c) := by
        rcases le_total v u with hvu | huv_le
        · have h1 := sqrt_f2_sub_le (core (restW W o b) o b) (c⁻¹ • PL)
          have h2 := (core_err_bound hn hm hw ht hs hc_pos hc_le1 hE_pos hcoup hl_21 hl_109 hvu).2 hc7
          have h3 : Real.sqrt (F2 (c⁻¹ • PL)) = v ^ 2 / c := by
            rw [f2_smul, hPL_f2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hc_pos.le),
              show v ^ 4 = (v ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _), inv_mul_eq_div]
          have hv2 : v ^ 2 ≤ (eps - c * l) / 4 := by
            have : v ^ 2 ≤ u * v := by nlinarith only [hvu, hv_nn]
            linarith only [this, hcoup]
          have h4 : v ^ 2 / c ≤ (1 / 4 : ℝ) * ((eps - c * l) / c) := by
            rw [show (1 / 4 : ℝ) * ((eps - c * l) / c) = ((eps - c * l) / 4) / c by ring]
            exact div_le_div_of_nonneg_right hv2 hc_pos.le
          linarith only [h1, h2, h3, h4]
        · -- `u ≤ v`: rewrite using `partialTranspose W`!
          have hWpt_bp : IsProductPositive (partialTranspose W) := by
            refine ⟨Maximal.pt_hermitian hw.1, fun x y => ?_⟩
            change 0 ≤ (star (Pair.prod x y) ⬝ᵥ (partialTranspose W *ᵥ Pair.prod x y)).re
            rw [pt_product]; exact hw.2 _ _
          have hWpt_tr : (partialTranspose W).trace = 1 := by rw [pt_tr, ht]
          have hWpt_sq : (partialTranspose W * partialTranspose W).trace.re = (W * W).trace.re :=
            congrArg Complex.re (pt_trace_pair W W)
          have hWpt_fl1 : flank (partialTranspose W) o b = flank W o b := by
            rw [Repair.flank_eq, Repair.flank_eq]; rfl
          have hWpt_fl2 : flank (rev (partialTranspose W)) b o = flank (rev W) b o := by
            rw [Repair.flank_eq, Repair.flank_eq]; rfl
          have hWpt_dir : direct (partialTranspose W) o b = v := rfl
          have hWpt_cross : crossed (partialTranspose W) o b = u := rfl
          have heq_pt : core (restW W o b) o b - c⁻¹ • PL =
              partialTranspose (core (restW (partialTranspose W) o b) o b) - c⁻¹ • PX := by
            ext ⟨i, j⟩ ⟨k, l'⟩
            by_cases h1 : i = o ∨ j = b ∨ k = o ∨ l' = b
            · have hL0 : core (restW W o b) o b (i, j) (k, l') = 0 := by
                rcases h1 with rfl | rfl | rfl | rfl <;>
                  simp [core, masked, veil, GurvitsBarnum.kroneckerVec]
              have hR0 : partialTranspose (core (restW (partialTranspose W) o b) o b) (i, j) (k, l') = 0 := by
                change core (restW (partialTranspose W) o b) o b (i, l') (k, j) = 0
                rcases h1 with rfl | rfl | rfl | rfl <;>
                  simp [core, masked, veil, GurvitsBarnum.kroneckerVec]
              have hPX0 : PX (i, j) (k, l') = 0 := by
                change X (i, j) * star (X (k, l')) = 0
                rcases h1 with hi | hj | hk | hl'
                · rw [hX_supp (i, j) (Or.inl hi), zero_mul]
                · rw [hX_supp (i, j) (Or.inr hj), zero_mul]
                · rw [hX_supp (k, l') (Or.inl hk), star_zero, mul_zero]
                · rw [hX_supp (k, l') (Or.inr hl'), star_zero, mul_zero]
              simp [hL0, hR0, hPL_supp (i, j) (k, l') h1, hPX0]
            · push Not at h1
              obtain ⟨hi, hj, hk, hl'⟩ := h1
              simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
                core, masked, veil, GurvitsBarnum.kroneckerVec, hi, hj, hk, hl', ↓reduceIte,
                star_one, one_mul, mul_one, restW, mod_apply, partialTranspose, PL, PX,
                vecMulVec_apply, Pi.star_apply, X, Z, ff, pt_diag, Complex.ofReal_inv]
              dsimp only [c]
              ring
          rw [heq_pt]
          have h1 := sqrt_f2_sub_le (partialTranspose (core (restW (partialTranspose W) o b) o b)) (c⁻¹ • PX)
          rw [f2_pt] at h1
          have h2 := (core_err_bound hn hm hWpt_bp hWpt_tr (hs.pt hw.1) hc_pos hc_le1
            (by rw [hWpt_sq]; exact hE_pos)
            (by rw [hWpt_dir, hWpt_cross, hWpt_fl1, hWpt_fl2, hWpt_sq, pt_diag]; linarith only [hcoup])
            (by rw [hWpt_fl1, hWpt_fl2]; exact hl_21)
            (by rw [hWpt_fl1, hWpt_fl2, hWpt_sq]; exact hl_109)
            (by rw [hWpt_dir, hWpt_cross]; exact huv_le)).2 hc7
          rw [hWpt_sq, pt_diag] at h2
          have h3 : Real.sqrt (F2 (c⁻¹ • PX)) = u ^ 2 / c := by
            rw [f2_smul, hPX_f2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hc_pos.le),
              show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _), inv_mul_eq_div]
          have hu2 : u ^ 2 ≤ (eps - c * l) / 4 := by
            have : u ^ 2 ≤ u * v := by nlinarith only [huv_le, hu_nn]
            linarith only [this, hcoup]
          have h4 : u ^ 2 / c ≤ (1 / 4 : ℝ) * ((eps - c * l) / c) := by
            rw [show (1 / 4 : ℝ) * ((eps - c * l) / c) = ((eps - c * l) / 4) / c by ring]
            exact div_le_div_of_nonneg_right hu2 hc_pos.le
          linarith only [h1, h2, h3, h4]
      -- Sub-bound 2: `√(F2 ((c⁻¹ - c'⁻¹) • PL)) ≤ (41 / 16000) * ((eps - c l) / c)`
      have hT2 : Real.sqrt (F2 ((c⁻¹ - c'⁻¹) • PL)) ≤
          (41 / 16000 : ℝ) * ((eps - c * l) / c) := by
        have hdiff_nn : 0 ≤ c⁻¹ - c'⁻¹ := sub_nonneg.mpr (inv_anti₀ hc_pos hc'_ge)
        rw [f2_smul, hPL_f2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hdiff_nn,
          show v ^ 4 = (v ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
        have hdiff_eq : (c⁻¹ - c'⁻¹) * v ^ 2 = (u * v) ^ 2 / (c ^ 2 * c') := by
          dsimp only [c']; field_simp [hc_pos.ne', hc'_pos.ne']; ring
        rw [hdiff_eq]
        have hle_c3 : (u * v) ^ 2 / (c ^ 2 * c') ≤ (u * v) ^ 2 / c ^ 3 := by
          rw [show c ^ 3 = c ^ 2 * c by ring]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left hc'_ge (sq_nonneg c))
        have huv_cl : u * v ≤ (eps - c * l) / 4 := by linarith only [hcoup]
        have huv_c2 : u * v ≤ (41 / 4000 : ℝ) * c ^ 2 := by
          have : 0 ≤ c * l := mul_nonneg hc_pos.le hl_nn
          linarith only [hcoup, this, he_bound]
        have hprod : (u * v) ^ 2 ≤ ((41 / 4000 : ℝ) * c ^ 2) * ((eps - c * l) / 4) := by
          rw [sq]; exact mul_le_mul huv_c2 huv_cl (mul_nonneg hu_nn hv_nn) (by positivity)
        have hstep : (u * v) ^ 2 / c ^ 3 ≤ (41 / 16000 : ℝ) * ((eps - c * l) / c) := by
          rw [div_le_iff₀ (pow_pos hc_pos 3)]
          have hrhs : (41 / 16000 : ℝ) * ((eps - c * l) / c) * c ^ 3 =
              ((41 / 4000 : ℝ) * c ^ 2) * ((eps - c * l) / 4) := by field_simp [hc_pos.ne']; ring
          rw [hrhs]; exact hprod
        exact hle_c3.trans hstep
      -- Sub-bound 3: `√(F2 (c'⁻¹ • (O * PL * star O - PL))) ≤ (33 / 100) * ((eps - c l) / c)`
      have hT3 : Real.sqrt (F2 (c'⁻¹ • (O * PL * star O - PL))) ≤
          (33 / 100 : ℝ) * ((eps - c * l) / c) := by
        rw [f2_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hc'_pos.le)]
        have hdecomp : O * PL * star O - PL = (O - 1) * PL * star O + PL * (star O - 1) := by
          calc O * PL * star O - PL
              = O * PL * star O - PL * star O + PL * star O - PL := by abel
            _ = (O - 1) * PL * star O + PL * (star O - 1) := by
                  simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
        have hOs_unit : star O ∈ unitaryGroup (Slot n m) ℂ := by
          rw [mem_unitaryGroup_iff]
          change star O * star (star O) = 1
          rw [star_star]; exact mem_unitaryGroup_iff'.mp hO_unit
        have h1 : F2 ((O - 1) * PL * star O) = F2 ((O - 1) * PL) :=
          f2_mul_unitary_right ((O - 1) * PL) (star O) hOs_unit
        have h2 : F2 (PL * (star O - 1)) = F2 ((O - 1) * PL) := by
          have hconj : ((O - 1) * PL)ᴴ = PL * (star O - 1) := by
            rw [conjTranspose_mul, hPL_herm.eq, conjTranspose_sub, conjTranspose_one]; rfl
          rw [← hconj, f2_conj_transpose]
        have htri := sqrt_f2_add_le ((O - 1) * PL * star O) (PL * (star O - 1))
        rw [← hdecomp, h1, h2] at htri
        have hrt_err : Real.sqrt (F2 ((O - 1) * PL)) ≤ u * v ^ 2 / c := by
          apply Real.sqrt_le_iff.mpr
          refine ⟨by positivity, ?_⟩
          calc F2 ((O - 1) * PL) ≤ (u / c) ^ 2 * F2 PL := hO_PL_err
            _ = (u / c) ^ 2 * v ^ 4 := by rw [hPL_f2]
            _ = (u * v ^ 2 / c) ^ 2 := by ring
        have hWpt_bp : IsProductPositive (partialTranspose W) := by
          refine ⟨Maximal.pt_hermitian hw.1, fun x y => ?_⟩
          change 0 ≤ (star (Pair.prod x y) ⬝ᵥ (partialTranspose W *ᵥ Pair.prod x y)).re
          rw [pt_product]; exact hw.2 _ _
        have hv_66 : v ≤ (66 / 100 : ℝ) * c := by
          have hWpt_fl1 : flank (partialTranspose W) o b = flank W o b := by
            rw [Repair.flank_eq, Repair.flank_eq]; rfl
          have hWpt_fl2 : flank (rev (partialTranspose W)) b o = flank (rev W) b o := by
            rw [Repair.flank_eq, Repair.flank_eq]; rfl
          have h := direct_ratio_le_66 hWpt_bp (by rw [pt_tr, ht]) (hs.pt hw.1) hc7
            (by rw [hWpt_fl1, hWpt_fl2]; exact hl_10900)
          exact h
        have hstep1 : c'⁻¹ * Real.sqrt (F2 (O * PL * star O - PL)) ≤ 2 * u * v ^ 2 / c ^ 2 := by
          have hle1 : Real.sqrt (F2 (O * PL * star O - PL)) ≤ 2 * (u * v ^ 2 / c) := by
            linarith only [htri, hrt_err]
          have hle2 : c'⁻¹ * Real.sqrt (F2 (O * PL * star O - PL)) ≤ c⁻¹ * (2 * (u * v ^ 2 / c)) :=
            mul_le_mul (inv_anti₀ hc_pos hc'_ge) hle1 (Real.sqrt_nonneg _) (inv_nonneg.mpr hc_pos.le)
          have heq : c⁻¹ * (2 * (u * v ^ 2 / c)) = 2 * u * v ^ 2 / c ^ 2 := by
            field_simp [hc_pos.ne']
          linarith only [hle2, heq]
        have huv_cl : u * v ≤ (eps - c * l) / 4 := by linarith only [hcoup]
        have hstep2 : 2 * u * v ^ 2 / c ^ 2 ≤ (33 / 100 : ℝ) * ((eps - c * l) / c) := by
          rw [div_le_iff₀ (sq_pos_of_pos hc_pos)]
          have hrhs : (33 / 100 : ℝ) * ((eps - c * l) / c) * c ^ 2 =
              2 * ((66 / 100 : ℝ) * c) * ((eps - c * l) / 4) := by field_simp [hc_pos.ne']; ring
          rw [hrhs]
          have hmul := mul_le_mul hv_66 huv_cl (mul_nonneg hu_nn hv_nn) (by positivity)
          linarith only [hmul]
        exact hstep1.trans hstep2
      have htri1 := sqrt_f2_sub_le ((core (restW W o b) o b - c⁻¹ • PL) + (c⁻¹ - c'⁻¹) • PL)
        (c'⁻¹ • (O * PL * star O - PL))
      have htri2 := sqrt_f2_add_le (core (restW W o b) o b - c⁻¹ • PL) ((c⁻¹ - c'⁻¹) • PL)
      rw [hZ_split]
      have hcl_nn : 0 ≤ (eps - c * l) / c := by
        have : 0 ≤ 4 * u * v := by positivity
        exact div_nonneg (by linarith only [hcoup, this]) hc_pos.le
      linarith only [htri1, htri2, hT1, hT2, hT3, hcl_nn]
    -- Step D: Convex quadratic in `j = c * l / eps ∈ [0, 1]` yields `F2 (W - T) ≤ 6 * (eps / c)²`.
    let j : ℝ := c * l / eps
    have hj0 : 0 ≤ j := div_nonneg (mul_nonneg hc_pos.le hl_nn) hE_pos.le
    have hj1 : j ≤ 1 := by
      have : 0 ≤ 4 * u * v := by positivity
      exact (div_le_one hE_pos).mpr (by linarith only [hcoup, this])
    have hl_j : l = j * (eps / c) := by
      have heps_ne : eps ≠ 0 := hE_pos.ne'
      dsimp only [j]
      calc l = (c * l * eps) / (eps * c) := by
            rw [mul_comm eps c, mul_div_mul_right _ _ heps_ne, mul_div_cancel_left₀ _ hc_pos.ne']
        _ = (c * l / eps) * (eps / c) := (div_mul_div_comm (c * l) eps eps c).symm
    have hEcl_j : (eps - c * l) / c = (1 - j) * (eps / c) := by
      rw [sub_mul, one_mul, ← hl_j, sub_div, mul_div_cancel_left₀ l hc_pos.ne']
    have hZblk_sq : F2 Zblk ≤ (101 / 100 + (59 / 100 : ℝ) * (1 - j)) ^ 2 * (eps / c) ^ 2 := by
      rw [hEcl_j] at hZblk_rt
      have hfac : (101 / 100 : ℝ) * (eps / c) + (59 / 100 : ℝ) * ((1 - j) * (eps / c)) =
          (101 / 100 + (59 / 100 : ℝ) * (1 - j)) * (eps / c) := by ring
      rw [hfac] at hZblk_rt
      have hsq1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hZblk_rt 2
      rw [Real.sq_sqrt (f2_nn _), mul_pow] at hsq1
      exact hsq1
    have hG2_ec : G2 W o b ≤ (4 / 3 : ℝ) * (eps / c) ^ 2 := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hc_pos)]
      linarith only [hg]
    have hquad : j ^ 2 + 8 / 3 + (101 / 100 + (59 / 100 : ℝ) * (1 - j)) ^ 2 ≤ 6 := by
      nlinarith only [hj0, hj1]
    have hl_sq : l ^ 2 = j ^ 2 * (eps / c) ^ 2 := by rw [hl_j, mul_pow]
    have hfinal : F2 Zblk + l ^ 2 + 2 * G2 W o b ≤ 6 * (eps / c) ^ 2 := by
      have hq := mul_le_mul_of_nonneg_right hquad (sq_nonneg (eps / c))
      linarith only [hZblk_sq, hl_sq, hG2_ec, hq]
    linarith only [hF2_split, hcomp_le, hfinal]

/-! ## Section 4: Transfer to Absolute Separability (`PROOF_v158.md §4`) -/

private theorem peaked_158 (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hw : IsProductPositive W) (ht : W.trace = 1) (hp : Maximal.Peaked W o b)
    (hr : R.PosSemidef) (ha : IsAbsolutelyPPT R) {t D : ℝ}
    (hd : (Fintype.card (Slot n m) : ℝ) = t + 1) (hrt : R.trace.re = t) (hq : (R * R).trace.re = D + t)
    (he : 0 < 1 - (W * W).trace.re) (hu : 1 - (W * W).trace.re ≤ D)
    (hs : 25 * (n : ℝ) ^ 2 * D ≤ 1) :
    0 ≤ (W * R).trace.re := by
  let c := val W (o, b)
  let E := 1 - (W * W).trace.re
  have hsE : 25 * (n : ℝ) ^ 2 * E ≤ 1 := by
    have : 25 * (n : ℝ) ^ 2 * E ≤ 25 * (n : ℝ) ^ 2 * D :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    linarith only [this, hs]
  obtain ⟨hstat, hc_pos, hc_le1, hnc, h9801, he_bound, _, hcoup, hg, hl_21, hl_109, hl_10900⟩ :=
    estimates_158 hn hm hw ht hp he hsE
  -- Obtain witness `T` with `F2 (W - T) ≤ 6 * (E / c)²` and `0 ≤ (T * R).trace.re`.
  have hT_ex : ∃ T : State n m, T.IsHermitian ∧ (T * T).trace.re = T.trace.re ^ 2 ∧
      0 ≤ (T * R).trace.re ∧ F2 (W - T) ≤ 6 * (E / c) ^ 2 := by
    by_cases hc7 : c ≤ 7 / 10
    · rcases le_total (crossed W o b) (direct W o b) with hdom | hdom
      · refine ⟨model W o b, (model_pos hc_pos).isHermitian, ?_, ?_, ?_⟩
        · rw [hsq (model_pos hc_pos).isHermitian, model_sq]
        · rw [model, Repair.rank, Matrix.smul_mul, trace_smul, Complex.real_smul,
            Complex.re_ofReal_mul, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
          exact mul_nonneg (inv_nonneg.mpr hc_pos.le)
            (Complex.nonneg_iff.mp (hr.dotProduct_mulVec_nonneg _)).1
        · exact case1_dom hn hm hw ht hstat hc_pos hc7 he he_bound hcoup hg hl_21 hl_109 hdom
      · -- `direct W o b ≤ crossed W o b`: take `T = partialTranspose (model (partialTranspose W) o b)`.
        let W' := partialTranspose W
        have hW'_bp : IsProductPositive W' := by
          refine ⟨Maximal.pt_hermitian hw.1, fun x y => ?_⟩
          change 0 ≤ (star (Pair.prod x y) ⬝ᵥ (W' *ᵥ Pair.prod x y)).re
          rw [pt_product]; exact hw.2 _ _
        have hW'_tr : W'.trace = 1 := by rw [pt_tr, ht]
        have hW'_sq : (W' * W').trace.re = (W * W).trace.re := congrArg Complex.re (pt_trace_pair W W)
        have hW'_fl1 : flank W' o b = flank W o b := by rw [Repair.flank_eq, Repair.flank_eq]; rfl
        have hW'_fl2 : flank (rev W') b o = flank (rev W) b o := by
          rw [Repair.flank_eq, Repair.flank_eq]; rfl
        have hW'_dir : direct W' o b = crossed W o b := rfl
        have hW'_cross : crossed W' o b = direct W o b := rfl
        let T := partialTranspose (model W' o b)
        have hT_herm : T.IsHermitian := Maximal.pt_hermitian (model_pos (W := W') hc_pos).isHermitian
        refine ⟨T, hT_herm, ?_, ?_, ?_⟩
        · rw [hsq hT_herm, f2_pt, model_sq, pt_tr]
        · have hR_ppt : IsPPT R := by simpa using ha 1 (Submonoid.one_mem _)
          rw [show (T * R).trace.re = (model W' o b * partialTranspose R).trace.re from
            congrArg Complex.re (pt_trace_swap (model W' o b) R)]
          rw [model, Repair.rank, Matrix.smul_mul, trace_smul, Complex.real_smul,
            Complex.re_ofReal_mul, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
          exact mul_nonneg (inv_nonneg.mpr hc_pos.le)
            (Complex.nonneg_iff.mp (hR_ppt.dotProduct_mulVec_nonneg _)).1
        · have hF2_eq : F2 (W - T) = F2 (restW W' o b) := by
            rw [← f2_pt (W - T)]
            have : partialTranspose (W - T) = restW W' o b := by
              ext p q; simp [T, W', restW, partialTranspose]
            rw [this]
          rw [hF2_eq]
          have hstat' := hstat.pt hw.1
          have hg' : val W' (o, b) ^ 2 * G2 W' o b ≤ (4 / 3 : ℝ) * (1 - (W' * W').trace.re) ^ 2 :=
            Spill158.g_bound_158 hn hm hW'_bp hW'_tr hstat'.1 hstat'.2
          have hres1 := case1_dom hn hm hW'_bp hW'_tr hstat' hc_pos hc7
            (by rw [hW'_sq]; exact he)
            (by rw [hW'_sq, pt_diag]; exact he_bound)
            (by rw [hW'_dir, hW'_cross, hW'_fl1, hW'_fl2, hW'_sq, pt_diag]; linarith only [hcoup])
            hg'
            (by rw [hW'_fl1, hW'_fl2]; exact hl_21)
            (by rw [hW'_fl1, hW'_fl2, hW'_sq]; exact hl_109)
            (by rw [hW'_dir, hW'_cross]; exact hdom)
          have hW'_val : val W' (o, b) = val W (o, b) := pt_diag W (o, b)
          simpa only [E, c, hW'_sq, hW'_val] using hres1
    · exact case2_witness hn hm hw ht hstat (lt_of_not_ge hc7) hc_le1 he he_bound hcoup hg
        hl_21 hl_109 hl_10900 ha
  obtain ⟨T, hT_herm, hT_sq, hTR, hWT_f2⟩ := hT_ex
  -- `4 * D * F2 (W - T) ≤ E²` because `D ≤ (400 / 9801) * c²` and `24 * 400 = 9600 ≤ 9801`!
  have hD_c2 : 9801 * D ≤ 400 * c ^ 2 := by
    have hsq_nc : (99 / 100 : ℝ) ^ 2 ≤ ((n : ℝ) * c) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hnc 2
    have hmul : 25 * (n : ℝ) ^ 2 * D * (99 / 100 : ℝ) ^ 2 ≤ 1 * ((n : ℝ) * c) ^ 2 :=
      mul_le_mul hs hsq_nc (by positivity) (by norm_num)
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    exact le_of_mul_le_mul_left (by linarith only [hmul]) hn2_pos
  have h4D : 4 * D * ((W - T) * (W - T)).trace.re ≤ E ^ 2 := by
    rw [hsq (hw.1.sub hT_herm)]
    have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
    have hD_nn : 0 ≤ D := le_trans he.le hu
    have h1 : 4 * D * F2 (W - T) ≤ 4 * D * (6 * (E / c) ^ 2) :=
      mul_le_mul_of_nonneg_left hWT_f2 (by positivity)
    have h2 : c ^ 2 * (4 * D * (6 * (E / c) ^ 2)) ≤ c ^ 2 * E ^ 2 := by
      have heq : c ^ 2 * (4 * D * (6 * (E / c) ^ 2)) = (24 * D) * E ^ 2 := by
        calc c ^ 2 * (4 * D * (6 * (E / c) ^ 2))
            = (24 * D * E ^ 2) * (c ^ 2 / c ^ 2) := by rw [div_pow]; ring
          _ = (24 * D) * E ^ 2 := by rw [div_self hc2_pos.ne', mul_one]
      rw [heq]
      have h24D : 24 * D ≤ c ^ 2 := by linarith only [hD_c2, sq_nonneg c]
      exact mul_le_mul_of_nonneg_right h24D (sq_nonneg E)
    have h3 : 4 * D * (6 * (E / c) ^ 2) ≤ E ^ 2 := le_of_mul_le_mul_left h2 hc2_pos
    exact h1.trans h3
  have hwt_re : W.trace.re = 1 := by rw [ht, Complex.one_re]
  exact UniformBand.transport W T R D E (1 - T.trace.re) t hd hr.isHermitian hrt hw.1 hT_herm
    hwt_re (by ring) (by dsimp only [E]; ring) (by rw [hT_sq]; ring) hq he.le h4D hTR

private theorem rotated_appt {U : State n m} (hu : U ∈ unitaryGroup _ ℂ) (ha : IsAbsolutelyPPT R) :
    IsAbsolutelyPPT (U * R * star U) := by
  intro T ht
  simpa only [star_mul, Matrix.mul_assoc] using ha (T * U) (Submonoid.mul_mem _ ht hu)

private theorem ordered_158 (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hw : IsProductPositive W) (ht : W.trace = 1)
    (hr : R.PosSemidef) (ha : IsAbsolutelyPPT R) {t D : ℝ}
    (hd : (Fintype.card (Slot n m) : ℝ) = t + 1) (hrt : R.trace.re = t) (hq : (R * R).trace.re = D + t)
    (he : 0 < 1 - (W * W).trace.re) (hu : 1 - (W * W).trace.re ≤ D)
    (hs : 25 * (n : ℝ) ^ 2 * D ≤ 1) :
    0 ≤ (W * R).trace.re := by
  obtain ⟨T, hT, hw', hp⟩ := Maximal.pick hw ⟨0, by omega⟩ ⟨0, by omega⟩
  have htr (X : State n m) : (T * X * star T).trace = X.trace := by
    rw [trace_mul_cycle, mem_unitaryGroup_iff'.mp hT, one_mul]
  have hr' : (T * R * star T).PosSemidef := hr.mul_mul_conjTranspose_same T
  have hwr : (T * W * star T * (T * R * star T)).trace = (W * R).trace := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star T) T, mem_unitaryGroup_iff'.mp hT, one_mul]
    simpa only [Matrix.mul_assoc] using htr (W * R)
  rw [← hwr]
  refine peaked_158 hn hm hw' (by rw [htr, ht]) hp hr' (rotated_appt hT ha) hd
    (by rw [htr, hrt]) ?_ ?_ ?_ hs
  · rw [Bridge.trace_conj_mul_conj hT, hq]
  · rw [Bridge.trace_conj_mul_conj hT]; exact he
  · rw [Bridge.trace_conj_mul_conj hT]; exact hu

private theorem all_orders_158 (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hw : IsProductPositive W) (ht : W.trace.re = 1)
    (hr : R.PosSemidef) (ha : IsAbsolutelyPPT R) {t D : ℝ}
    (hd : (Fintype.card (Slot n m) : ℝ) = t + 1) (hrt : R.trace.re = t) (hq : (R * R).trace.re = D + t)
    (he : 0 < 1 - (W * W).trace.re) (hu : 1 - (W * W).trace.re ≤ D)
    (hs : 25 * ((min n m : ℕ) : ℝ) ^ 2 * D ≤ 1) :
    0 ≤ (W * R).trace.re := by
  have ht' : W.trace = 1 := by
    have H : star W.trace = W.trace := by rw [← trace_conjTranspose, hw.1.eq]
    have hi := congrArg Complex.im H
    simp only [Complex.star_def, Complex.conj_im] at hi
    exact Complex.ext ht (by rw [Complex.one_im]; linarith)
  rcases le_total n m with h | h
  · rw [min_eq_left h] at hs
    exact ordered_158 hn hm hw ht' hr ha hd hrt hq he hu hs
  · rw [min_eq_right h] at hs
    have hd' : (Fintype.card (Slot m n) : ℝ) = t + 1 := by
      rw [← hd, Fintype.card_congr (Equiv.prodComm (Fin m) (Fin n))]
    have hr' : (rev R).PosSemidef := hr.submatrix Prod.swap
    rw [← swap_tr, swap_mul]
    refine ordered_158 hm hn (rev_bp hw) (by rw [swap_tr, ht']) hr' (swap_appt ha) hd'
      (by rw [swap_tr, hrt]) ?_ ?_ ?_ hs
    · rw [← swap_mul, swap_tr, hq]
    · rw [← swap_mul, swap_tr]; exact he
    · rw [← swap_mul, swap_tr]; exact hu

private theorem band_sep_158 (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hr : IsDensityMatrix R) (ha : IsAbsolutelyPPT R)
    (hb : (R * R).trace.re ≤ 1 / ((n : ℝ) * m - 1) +
      1 / (25 * ((min n m : ℕ) : ℝ) ^ 2 * ((n : ℝ) * m - 1) ^ 2)) :
    IsSeparable R := by
  by_contra hns
  let t := (n : ℝ) * m - 1
  let X := t • R
  let Δ := (X * X).trace.re - t
  have ht : 0 < t := by
    have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
    dsimp only [t]; nlinarith
  obtain ⟨W, hw, htw, hg⟩ := separate (by omega : 0 < n) (by omega : 0 < m) hr hns
  have hdef := Band.strict_defect hw htw hr ha hg
  have hx : X.PosSemidef := hr.1.smul ht.le
  have hx' : X.trace.re = t := by
    dsimp only [X]
    rw [trace_smul, hr.2, Complex.real_smul, Complex.re_ofReal_mul, Complex.one_re, mul_one]
  have hc : (Fintype.card (Slot n m) : ℝ) = t + 1 := by simp [Slot, t, Fintype.card_prod]
  have hneg : (W * X).trace.re < 0 := by
    dsimp only [X]
    rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg ht hg
  have hu : 1 - (W * W).trace.re < Δ := by
    have hs := ConditionalCone.square_nonneg _ ((hw.1.add hx.isHermitian).sub Matrix.isHermitian_one)
    rw [UniformBand.distance W X t hc hx'] at hs
    dsimp only [Δ]; linarith only [hs, hneg, htw]
  have hΔ : 25 * ((min n m : ℕ) : ℝ) ^ 2 * Δ ≤ 1 := by
    have hb' : (R * R).trace.re ≤ 1 / t + 1 / (25 * ((min n m : ℕ) : ℝ) ^ 2 * t ^ 2) := hb
    have hne : 0 < ((min n m : ℕ) : ℝ) := by exact_mod_cast (show 0 < min n m by omega)
    dsimp only [Δ, X]
    rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, Complex.real_smul,
      Complex.real_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    field_simp at hb'
    linarith only [hb']
  have ha' : IsAbsolutelyPPT X := by
    intro U hU
    have h : (partialTranspose (U * R * star U)).PosSemidef := ha U hU
    dsimp only [X]
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact h.smul ht.le
  exact hneg.not_ge (all_orders_158 hn hm hw htw hx ha' hc hx'
    (show (X * X).trace.re = Δ + t by dsimp only [Δ]; ring) hdef hu.le hΔ)

end OpenQuantumProblem15.PurityBand158

namespace OpenQuantumProblem15

/-- Theorem 1 (`Challenge.lean`): Universal 1,600x Wider Purity Collar Beyond Gurvits–Barnum (`PROOF_v158`). -/
theorem purity_beyond_gurvits_barnum_1600x_proof
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hρ : IsDensityMatrix ρ) (hAPPT : IsAbsolutelyPPT ρ)
    (hpur : (ρ * ρ).trace.re ≤
      1 / ((N : ℝ) * M - 1) +
      1 / (25 * (((min N M : ℕ) : ℝ) ^ 2) * ((N : ℝ) * M - 1) ^ 2)) :
    IsAbsolutelySeparable ρ := by
  intro U hu
  exact PurityBand158.band_sep_158 hN hM
    (Bridge.isDensityMatrix_conj hρ hu)
    (PurityBand158.rotated_appt hu hAPPT)
    (by rw [Bridge.trace_conj_mul_conj hu]; exact hpur)

end OpenQuantumProblem15
end
