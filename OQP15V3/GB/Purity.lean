module
/- Adapted for OQP15, Lean 4.36. Import paths and documentation updated. -/
/-
Copyright 2026 The Formal Conjectures Authors.
Copyright 2026 Wentao Li.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

public import Mathlib
public import OQP15V3.VerbatimDefs
public import OQP15V3.GB.Ball

/-!
# Open Quantum Problem 15: the Gurvits–Barnum purity criterion

This file proves `OpenQuantumProblem15.separability_from_spectrum.variants.purity`: a state $\rho$
on $\mathbb{C}^N \otimes \mathbb{C}^M$ with $\operatorname{tr} \rho^2 \le 1/(NM - 1)$ is absolutely
separable.

The theorem is due to L. Gurvits and H. Barnum (*Largest separable balls around the maximally
mixed bipartite quantum state*, Phys. Rev. A 66, 062311 (2002), Corollary 3). The Lean proof of
their separable ball is Antony Lewis's formalization in `cmbant/ppt-gme-three-qubit`, vendored
under `FCPalomar/OQP15GurvitsBarnum/GurvitsBarnum/` with its import closure. That library proves
`GurvitsBarnum.gurvits_barnum`: if $\Delta$ is Hermitian with $\|\Delta\|_2 \le 1$, then
$1 + \Delta$ is a finite sum of product rank-one projectors.

This file adds two steps.

* `Bridge.isSeparable_one_add_of_trace_eq_zero`: the ball is larger on traceless matrices. If
  $\Delta$ is Hermitian, $\operatorname{tr} \Delta = 0$ and $\|\Delta\|_2^2 \le d/(d - 1)$ with
  $d = NM \ge 2$, then $1 + \Delta$ is separable. For a block-positive Hermitian witness $W$ with
  $t = \operatorname{tr} W$, the vendored inequality $\|W\|_2 \le t$ gives
  $\|W - (t/d) 1\|_2^2 = \|W\|_2^2 - t^2/d \le t^2 (d - 1)/d$, and since
  $\operatorname{tr} \Delta = 0$, Cauchy–Schwarz gives
  $\operatorname{tr}(W (1 + \Delta)) \ge t - \|W - (t/d) 1\|_2 \|\Delta\|_2 \ge 0$.
* The bridge to the Formal Conjectures definitions. Purity is unitarily invariant. For a state
  $\sigma$, the matrix $\Delta = d \sigma - 1$ is traceless with
  $\|\Delta\|_2^2 = d^2 \operatorname{tr} \sigma^2 - d \le d/(d - 1)$. A sum of product rank-one
  projectors with trace $1$ is a convex combination of products of density matrices
  (`Bridge.isSeparable_of_gurvitsBarnum`). For $NM \le 1$ the hypothesis cannot hold, since
  $\operatorname{tr} \sigma^2 \ge 1/d$ (`Bridge.one_le_card_mul_purity`).
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem15

namespace Bridge

open Matrix

section Frobenius

variable {ι : Type*} [Fintype ι]

/-- $\|X - c 1\|_2^2 = \|X\|_2^2 - 2 c \operatorname{Re} \operatorname{tr} X + c^2 d$. -/
lemma sum_norm_sq_sub_smul_one [DecidableEq ι] (X : Matrix ι ι ℂ) (c : ℝ) :
    ∑ i, ∑ j, ‖(X - c • (1 : Matrix ι ι ℂ)) i j‖ ^ 2 =
      ∑ i, ∑ j, ‖X i j‖ ^ 2 - 2 * c * X.trace.re + c ^ 2 * Fintype.card ι := by
  have h : ∀ i j, ‖(X - c • (1 : Matrix ι ι ℂ)) i j‖ ^ 2 =
      ‖X i j‖ ^ 2 - (if i = j then 2 * c * (X i j).re - c ^ 2 else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, Complex.real_smul, mul_one,
        Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    · simp [hij]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, trace, diag, Complex.re_sum,
    ← Finset.mul_sum]
  ring

/-- Cauchy–Schwarz for the Hilbert–Schmidt pairing:
$|\operatorname{tr}(V D)|^2 \le \|V\|_2^2 \|D\|_2^2$. -/
lemma norm_trace_mul_sq_le (V D : Matrix ι ι ℂ) :
    ‖(V * D).trace‖ ^ 2 ≤ (∑ i, ∑ j, ‖V i j‖ ^ 2) * ∑ i, ∑ j, ‖D i j‖ ^ 2 := by
  have h1 : ‖(V * D).trace‖ ≤ ∑ i, ∑ j, ‖V i j‖ * ‖D j i‖ := by
    simp only [trace, diag, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
  have h2 : (∑ i, ∑ j, ‖V i j‖ * ‖D j i‖) ^ 2 ≤
      (∑ i, ∑ j, ‖V i j‖ ^ 2) * ∑ i, ∑ j, ‖D j i‖ ^ 2 := by
    simp only [← Fintype.sum_prod_type']
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ i, ∑ j, ‖D j i‖ ^ 2 = ∑ i, ∑ j, ‖D i j‖ ^ 2 := Finset.sum_comm
  calc ‖(V * D).trace‖ ^ 2 ≤ (∑ i, ∑ j, ‖V i j‖ * ‖D j i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2.trans_eq (by rw [h3])

/-- For Hermitian $\sigma$, $\operatorname{Re} \operatorname{tr} \sigma^2 = \|\sigma\|_2^2$. -/
lemma re_trace_mul_self {σ : Matrix ι ι ℂ} (hσ : σ.IsHermitian) :
    (σ * σ).trace.re = ∑ i, ∑ j, ‖σ i j‖ ^ 2 := by
  have : (σ * σ).trace = ((∑ i, ∑ j, ‖σ i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [trace, diag, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hσ.apply j i, ← Complex.mul_conj', Complex.star_def]
  rw [this, Complex.ofReal_re]

end Frobenius

section Ball

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Traceless Gurvits–Barnum ball** (Gurvits–Barnum, PRA 66, 062311 (2002), proof of
Corollary 3). If $\Delta$ is Hermitian and traceless with $\|\Delta\|_2^2 \le d/(d - 1)$, where
$d \ge 2$ is the dimension, then $1 + \Delta$ is separable. -/
theorem isSeparable_one_add_of_trace_eq_zero (hd : 1 < Fintype.card (ι × κ))
    {Δ : Matrix (ι × κ) (ι × κ) ℂ} (hΔh : Δ.IsHermitian) (hΔ0 : Δ.trace = 0)
    (hΔ : ∑ p, ∑ q, ‖Δ p q‖ ^ 2 ≤
      (Fintype.card (ι × κ) : ℝ) / ((Fintype.card (ι × κ) : ℝ) - 1)) :
    GurvitsBarnum.IsSeparable (1 + Δ) := by
  set d : ℝ := (Fintype.card (ι × κ) : ℝ) with hd_def
  have hd1 : 1 < d := by rw [hd_def]; exact_mod_cast hd
  have hd0 : 0 < d := by linarith
  by_contra hns
  obtain ⟨W, hWh, hW, hlt⟩ :=
    GurvitsBarnum.exists_blockPositive_separating (isHermitian_one.add hΔh) hns
  set t : ℝ := W.trace.re with ht_def
  have hK : ∑ p, ∑ q, ‖W p q‖ ^ 2 ≤ t ^ 2 :=
    GurvitsBarnum.sum_norm_sq_le_trace_sq_of_blockPositive hWh hW
  have ht : 0 ≤ t := GurvitsBarnum.Witness.trace_re_nonneg_of_blockPositive
    (fun _ hφ h1 => GurvitsBarnum.contractionBound_of_isPositiveMap hφ h1) hWh hW
  set V : Matrix (ι × κ) (ι × κ) ℂ := W - (t / d) • (1 : Matrix (ι × κ) (ι × κ) ℂ) with hV
  set SV : ℝ := ∑ p, ∑ q, ‖V p q‖ ^ 2 with hSV
  set SD : ℝ := ∑ p, ∑ q, ‖Δ p q‖ ^ 2 with hSD
  have hSV0 : 0 ≤ SV := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSD0 : 0 ≤ SD := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- `‖W - (t/d) 1‖₂² = ‖W‖₂² - t²/d ≤ t² (d - 1)/d`
  have hSVeq : SV = ∑ p, ∑ q, ‖W p q‖ ^ 2 - 2 * (t / d) * t + (t / d) ^ 2 * d := by
    rw [hSV, hV, sum_norm_sq_sub_smul_one]
  have hSVle : d * SV ≤ (d - 1) * t ^ 2 := by
    rw [hSVeq]
    have : d * (∑ p, ∑ q, ‖W p q‖ ^ 2 - 2 * (t / d) * t + (t / d) ^ 2 * d) =
        d * ∑ p, ∑ q, ‖W p q‖ ^ 2 - t ^ 2 := by
      field_simp
      ring
    rw [this]
    nlinarith
  have hSDle : (d - 1) * SD ≤ d := by
    rw [hSD]
    rwa [le_div_iff₀ (by linarith), mul_comm] at hΔ
  have hprod : SV * SD ≤ t ^ 2 := by
    have h := mul_le_mul hSVle hSDle (by nlinarith) (by nlinarith)
    have hpos : 0 < d * (d - 1) := by nlinarith
    nlinarith
  -- `tr (W Δ) = tr ((W - (t/d) 1) Δ)` since `tr Δ = 0`
  have hWD : (W * Δ).trace = (V * Δ).trace := by
    rw [hV, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, hΔ0,
      smul_zero, sub_zero]
  have hnorm : ‖(W * Δ).trace‖ ≤ t := by
    rw [hWD]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) ht two_ne_zero).1
      ((norm_trace_mul_sq_le V Δ).trans hprod)
  have hre : -t ≤ (W * Δ).trace.re :=
    neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hnorm)
  rw [Matrix.mul_add, Matrix.mul_one, trace_add, Complex.add_re] at hlt
  linarith

end Ball

section Separable

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
lemma trace_vecMulVec_self_star (a : ι → ℂ) :
    (vecMulVec a (star a)).trace = ((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_vecMulVec]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj',
    Complex.ofReal_sum, Complex.ofReal_pow]

omit [DecidableEq ι] in
lemma sum_norm_sq_pos {a : ι → ℂ} (ha : a ≠ 0) : 0 < ∑ i, ‖a i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

omit [DecidableEq ι] in
/-- A nonzero vector $a$ gives the density matrix $|a⟩⟨a| / \|a\|^2$. -/
lemma isDensityMatrix_normalize {a : ι → ℂ} (ha : a ≠ 0) :
    IsDensityMatrix ((∑ i, ‖a i‖ ^ 2)⁻¹ • vecMulVec a (star a)) := by
  have hs := sum_norm_sq_pos ha
  refine ⟨(posSemidef_vecMulVec_self_star a).smul (inv_nonneg.2 hs.le), ?_⟩
  rw [trace_smul, trace_vecMulVec_self_star, Complex.real_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hs.ne', Complex.ofReal_one]

lemma exists_isDensityMatrix [Nonempty ι] : ∃ α : Matrix ι ι ℂ, IsDensityMatrix α := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨_, isDensityMatrix_normalize (a := Pi.single i 1)
    (Function.ne_iff.2 ⟨i, by simp⟩)⟩

/-- A product rank-one projector is a nonnegative multiple of a product of density matrices. -/
lemma prodRankOne_eq_smul_kronecker [Nonempty ι] [Nonempty κ] (a : ι → ℂ) (b : κ → ℂ) :
    ∃ (p : ℝ) (α : Matrix ι ι ℂ) (β : Matrix κ κ ℂ), 0 ≤ p ∧ IsDensityMatrix α ∧
      IsDensityMatrix β ∧ GurvitsBarnum.prodRankOne a b = p • (α ⊗ₖ β) := by
  obtain ⟨α₀, hα₀⟩ := exists_isDensityMatrix (ι := ι)
  obtain ⟨β₀, hβ₀⟩ := exists_isDensityMatrix (ι := κ)
  by_cases ha : a = 0
  · exact ⟨0, α₀, β₀, le_rfl, hα₀, hβ₀, by simp [GurvitsBarnum.prodRankOne, ha]⟩
  by_cases hb : b = 0
  · exact ⟨0, α₀, β₀, le_rfl, hα₀, hβ₀, by simp [GurvitsBarnum.prodRankOne, hb]⟩
  have hsa := sum_norm_sq_pos ha
  have hsb := sum_norm_sq_pos hb
  refine ⟨(∑ i, ‖a i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2, _, _, by positivity,
    isDensityMatrix_normalize ha, isDensityMatrix_normalize hb, ?_⟩
  have h1 : ((∑ i, ‖a i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2) * (∑ i, ‖a i‖ ^ 2)⁻¹ * (∑ i, ‖b i‖ ^ 2)⁻¹ =
      1 := by
    field_simp
  rw [GurvitsBarnum.prodRankOne, smul_kronecker, kronecker_smul, smul_smul, smul_smul, h1,
    one_smul]

/-- A sum of product rank-one projectors with trace `1` is separable in the sense of
`IsSeparable`. -/
lemma isSeparable_of_gurvitsBarnum [Nonempty ι] [Nonempty κ] {X : Matrix (ι × κ) (ι × κ) ℂ}
    (hX : GurvitsBarnum.IsSeparable X) (htr : X.trace = 1) : IsSeparable X := by
  obtain ⟨r, a, b, rfl⟩ := hX
  choose p α β hp hα hβ hab using fun i => prodRankOne_eq_smul_kronecker (a i) (b i)
  have htr' : ∀ i, (p i • (α i ⊗ₖ β i)).trace = (p i : ℂ) := by
    intro i
    rw [trace_smul, trace_kronecker, (hα i).2, (hβ i).2, mul_one, Complex.real_smul, mul_one]
  simp only [hab, trace_sum, htr'] at htr
  exact ⟨r, p, α, β, hp, by exact_mod_cast htr, hα, hβ, by simp only [hab]⟩

end Separable

section State

variable {ι : Type*} [Fintype ι]

lemma isDensityMatrix_conj [DecidableEq ι] {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) : IsDensityMatrix (U * ρ * star U) := by
  refine ⟨hρ.1.mul_mul_conjTranspose_same U, ?_⟩
  rw [trace_mul_cycle, (mem_unitaryGroup_iff').1 hU, Matrix.one_mul, hρ.2]

lemma trace_conj_mul_conj [DecidableEq ι] {ρ : Matrix ι ι ℂ} {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    (U * ρ * star U * (U * ρ * star U)).trace = (ρ * ρ).trace := by
  have hUU : star U * U = 1 := (mem_unitaryGroup_iff').1 hU
  have : U * ρ * star U * (U * ρ * star U) = U * (ρ * ρ) * star U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
  rw [this, trace_mul_cycle, hUU, Matrix.one_mul]

/-- A state has purity at least $1/d$: $1 \le d \|\sigma\|_2^2$. -/
lemma one_le_card_mul_purity {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    1 ≤ (Fintype.card ι : ℝ) * ∑ i, ∑ j, ‖σ i j‖ ^ 2 := by
  have h1 : ∑ i, (σ i i).re = 1 := by
    have := congrArg Complex.re hσ.2
    simpa [trace, diag, Complex.re_sum] using this
  have h2 : (∑ i, (σ i i).re) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (σ i i).re ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (σ i i).re)
  have h3 : ∀ i, (σ i i).re ^ 2 ≤ ∑ j, ‖σ i j‖ ^ 2 := fun i =>
    (sq_le_sq' (by linarith [neg_abs_le (σ i i).re, Complex.abs_re_le_norm (σ i i)])
      ((le_abs_self _).trans (Complex.abs_re_le_norm _))).trans
      (Finset.single_le_sum (f := fun j => ‖σ i j‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i))
  rw [h1, one_pow] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h3 i) (by positivity))

end State

end Bridge

/--
Gurvits and Barnum [GB02, Corollary 3]: a state on $\mathbb{C}^N \otimes \mathbb{C}^M$ with purity
$\operatorname{tr} \rho^2 \le 1/(NM - 1)$ is separable. The purity is unitarily invariant, so such a
state is absolutely separable.
-/
theorem separability_from_spectrum.variants.purity (N M : ℕ)
    (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) (hρ : IsDensityMatrix ρ)
    (h : (ρ * ρ).trace.re ≤ 1 / ((N : ℝ) * M - 1)) : IsAbsolutelySeparable ρ := by
  intro U hU
  set σ := U * ρ * star U with hσ_def
  have hσ : IsDensityMatrix σ := Bridge.isDensityMatrix_conj hρ hU
  have hσH : σ.IsHermitian := hσ.1.isHermitian
  set P : ℝ := ∑ i, ∑ j, ‖σ i j‖ ^ 2 with hP_def
  have hP : P ≤ 1 / ((N : ℝ) * M - 1) := by
    rw [hP_def, ← Bridge.re_trace_mul_self hσH, hσ_def, Bridge.trace_conj_mul_conj hU]
    exact h
  have hcardN : Fintype.card (Fin N × Fin M) = N * M := by simp
  set d : ℝ := (N : ℝ) * M with hd_def
  have hcard : (Fintype.card (Fin N × Fin M) : ℝ) = d := by rw [hcardN]; push_cast; rfl
  have h1 : 1 ≤ d * P := by rw [← hcard]; exact Bridge.one_le_card_mul_purity hσ
  have hNM : 1 < N * M := by
    by_contra hlt
    have hle : N * M ≤ 1 := not_lt.1 hlt
    interval_cases hk : N * M
    · have : d = 0 := by rw [hd_def]; exact_mod_cast hk
      rw [this, zero_mul] at h1
      linarith
    · have : d = 1 := by rw [hd_def]; exact_mod_cast hk
      rw [this, sub_self, div_zero] at hP
      rw [this, one_mul] at h1
      linarith
  have hd1 : 1 < d := by rw [hd_def]; exact_mod_cast hNM
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero fun h0 => by simp [h0] at hNM⟩⟩
  have : Nonempty (Fin M) := ⟨⟨0, Nat.pos_of_ne_zero fun h0 => by simp [h0] at hNM⟩⟩
  set Δ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ := d • σ - 1 with hΔ_def
  have hΔh : Δ.IsHermitian := by
    refine Matrix.IsHermitian.sub ?_ Matrix.isHermitian_one
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hσH.eq, star_trivial]
  have hΔ0 : Δ.trace = 0 := by
    rw [hΔ_def, Matrix.trace_sub, Matrix.trace_smul, hσ.2, Matrix.trace_one, hcardN]
    simp [hd_def]
  have hΔn : ∑ p, ∑ q, ‖Δ p q‖ ^ 2 = d ^ 2 * P - d := by
    have h1' : Δ = d • σ - (1 : ℝ) • (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) := by
      rw [hΔ_def, one_smul]
    have hs : ∑ p, ∑ q, ‖(d • σ) p q‖ ^ 2 = d ^ 2 * P := by
      simp only [Matrix.smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hP_def,
        Finset.mul_sum]
    have ht : (d • σ).trace.re = d := by
      rw [Matrix.trace_smul, hσ.2, Complex.real_smul, mul_one, Complex.ofReal_re]
    rw [h1', Bridge.sum_norm_sq_sub_smul_one, hs, ht, hcard]
    ring
  have hΔle : ∑ p, ∑ q, ‖Δ p q‖ ^ 2 ≤
      (Fintype.card (Fin N × Fin M) : ℝ) / ((Fintype.card (Fin N × Fin M) : ℝ) - 1) := by
    rw [hΔn, hcard, le_div_iff₀ (by linarith)]
    have hP' : P * (d - 1) ≤ 1 := by
      rwa [le_div_iff₀ (by linarith)] at hP
    nlinarith
  have hsep := Bridge.isSeparable_one_add_of_trace_eq_zero (by rw [hcardN]; exact hNM) hΔh hΔ0
    hΔle
  have hσeq : σ = d⁻¹ • (1 + Δ) := by
    rw [hΔ_def, add_sub_cancel, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
  have hsep' : GurvitsBarnum.IsSeparable σ := by
    rw [hσeq]
    exact hsep.smul_nonneg (inv_nonneg.2 (by linarith))
  exact Bridge.isSeparable_of_gurvitsBarnum hsep' hσ.2

end OpenQuantumProblem15

end
