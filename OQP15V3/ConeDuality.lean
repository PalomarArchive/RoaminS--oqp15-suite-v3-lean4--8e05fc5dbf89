module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.BPDuality
public import OQP15V3.Compactness

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix

namespace OpenQuantumProblem15

namespace ConeDuality

variable {n m : ℕ}

/-- Every matrix in the Gurvits–Barnum unnormalized separable cone belongs to `IsSeparableCone`. -/
theorem isSeparableCone_of_gurvitsBarnum [NeZero n] [NeZero m]
    {X : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ}
    (hX : GurvitsBarnum.IsSeparable X) : IsSeparableCone X := by
  obtain ⟨r, a, b, rfl⟩ := hX
  choose p α β hp hα hβ hab using fun i => Bridge.prodRankOne_eq_smul_kronecker (a i) (b i)
  exact ⟨r, p, α, β, hp, hα, hβ, by simp only [hab]⟩

/-- Unnormalized conic duality: a Hermitian matrix `R` with nonnegative real trace against every
block-positive operator belongs to `IsSeparableCone`. -/
theorem dual_cone [NeZero n] [NeZero m]
    {R : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ}
    (hh : R.IsHermitian)
    (h : ∀ W : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ,
      IsProductPositive W → 0 ≤ (W * R).trace.re) :
    IsSeparableCone R := by
  refine isSeparableCone_of_gurvitsBarnum ?_
  by_contra hn
  obtain ⟨W, hw, hb, hd⟩ := GurvitsBarnum.exists_blockPositive_separating hh hn
  exact hd.not_ge (h W ⟨hw, hb⟩)

/-- Every matrix in `IsSeparableCone` has nonnegative real trace against any block-positive `W`. -/
theorem trace_nonneg_of_isSeparableCone
    {W R : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ}
    (hW : IsProductPositive W) (hR : IsSeparableCone R) :
    0 ≤ (W * R).trace.re := by
  obtain ⟨r, p, α, β, hp, hα, hβ, rfl⟩ := hR
  rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.mul_smul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  refine mul_nonneg (hp i) ?_
  obtain ⟨r1, v1, hv1⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (hα i).1
  obtain ⟨r2, v2, hv2⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (hβ i).1
  have hk : α i ⊗ₖ β i =
      ∑ j1, ∑ j2, GurvitsBarnum.prodRankOne (v1 j1) (v2 j2) := by
    rw [hv1, hv2]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    simp only [kronecker_apply, Matrix.sum_apply, GurvitsBarnum.prodRankOne,
      vecMulVec_apply, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hk, Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun j1 _ => ?_
  rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun j2 _ => ?_
  rw [GurvitsBarnum.trace_mul_prodRankOne]
  exact hW.2 (v1 j1) (v2 j2)

/-- Every `IsSeparable` state lies in `IsSeparableCone`. -/
theorem isSeparableCone_of_isSeparable
    {R : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ} (hR : IsSeparable R) :
    IsSeparableCone R := by
  obtain ⟨r, p, α, β, hp, _, hα, hβ, h⟩ := hR
  exact ⟨r, p, α, β, hp, hα, hβ, h⟩

/-- Any block-positive `W` with strictly negative pairing certifies `¬ IsSeparableCone R`. -/
theorem not_isSeparableCone_of_witness
    {W R : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ}
    (hW : IsProductPositive W) (hneg : (W * R).trace.re < 0) :
    ¬ IsSeparableCone R :=
  fun h => hneg.not_ge (trace_nonneg_of_isSeparableCone hW h)

/-- Any block-positive `W` with strictly negative pairing certifies `¬ IsSeparable R`. -/
theorem not_isSeparable_of_witness
    {W R : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ}
    (hW : IsProductPositive W) (hneg : (W * R).trace.re < 0) :
    ¬ IsSeparable R :=
  fun h => not_isSeparableCone_of_witness hW hneg (isSeparableCone_of_isSeparable h)

/-- `partialTranspose` preserves Hermiticity. -/
theorem partialTranspose_isHermitian
    {A : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ} (hA : A.IsHermitian) :
    (partialTranspose A).IsHermitian := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [conjTranspose_apply, partialTranspose]
  exact hA.apply (i, l) (k, j)

/-- `partialTranspose` preserves block-positivity. -/
theorem partialTranspose_bp
    {W : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ} (hW : IsProductPositive W) :
    IsProductPositive (partialTranspose W) := by
  refine ⟨partialTranspose_isHermitian hW.1, fun a b => ?_⟩
  have heq : (star (fun p : Fin n × Fin m => a p.1 * b p.2) ⬝ᵥ
      (partialTranspose W).mulVec (fun p => a p.1 * b p.2)) =
      (star (fun p : Fin n × Fin m => a p.1 * star (b p.2)) ⬝ᵥ
      W.mulVec (fun p => a p.1 * star (b p.2))) := by
    simp only [dotProduct, mulVec, Pi.star_apply, partialTranspose, star_mul, star_star,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs =>
      arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  rw [heq]
  exact hW.2 a (star b)

/-- `partialTranspose` of a rank-1 pure projector `|ψ⟩⟨ψ|` is always product-positive. -/
theorem partialTranspose_rankOne_bp (ψ : Fin n × Fin m → ℂ) :
    IsProductPositive (partialTranspose (vecMulVec ψ (star ψ))) :=
  partialTranspose_bp ⟨(posSemidef_vecMulVec_self_star ψ).isHermitian,
    GurvitsBarnum.IsBlockPositive.of_posSemidef (posSemidef_vecMulVec_self_star ψ)⟩

/-- Bessel's inequality for orthogonal columns of a complex matrix `C`. -/
private theorem bessel_orthogonal_cols {C : Matrix (Fin n) (Fin m) ℂ} {d : Fin m → ℝ}
    (horth : ∀ j l, (Cᴴ * C) j l = if j = l then (d j : ℂ) else 0)
    (b : Fin n → ℂ) :
    ∑ l : Fin m, (if d l = 0 then (0 : ℝ) else ‖star b ⬝ᵥ (fun i => C i l)‖ ^ 2 / d l) ≤
      ∑ i : Fin n, ‖b i‖ ^ 2 := by
  let coeff (l : Fin m) : ℂ :=
    if d l = 0 then 0 else (star (fun i => C i l) ⬝ᵥ b) / (d l : ℂ)
  let r : Fin n → ℂ := fun i => b i - ∑ l : Fin m, coeff l * C i l
  have hr_nonneg : 0 ≤ (star r ⬝ᵥ r).re := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcol_dot (j l : Fin m) :
      star (fun i => C i j) ⬝ᵥ (fun i => C i l) = if j = l then (d j : ℂ) else 0 := by
    have h := horth j l
    simpa [Matrix.mul_apply, conjTranspose_apply, dotProduct, Pi.star_apply] using h
  have hcb_star (l : Fin m) :
      star (star (fun i => C i l) ⬝ᵥ b) = star b ⬝ᵥ (fun i => C i l) := by
    simp only [dotProduct, star_sum, star_mul, star_star, Pi.star_apply, mul_comm]
  have hnorm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hnorm_eq (l : Fin m) :
      ‖star (fun i => C i l) ⬝ᵥ b‖ = ‖star b ⬝ᵥ (fun i => C i l)‖ := by
    rw [← hcb_star l, norm_star]
  have hterm (l : Fin m) :
      star (coeff l) * (star (fun i => C i l) ⬝ᵥ b) =
        ((if d l = 0 then (0 : ℝ) else ‖star b ⬝ᵥ (fun i => C i l)‖ ^ 2 / d l : ℝ) : ℂ) := by
    by_cases h0 : d l = 0
    · simp [coeff, h0]
    · simp only [coeff, h0, ↓reduceIte, star_div₀]
      have hconj_d : star (d l : ℂ) = (d l : ℂ) := by simp
      rw [hconj_d, div_mul_eq_mul_div, hnorm_sq, hnorm_eq, Complex.ofReal_div]
  have hcross1 :
      ∑ i, star (b i) * (∑ l, coeff l * C i l) =
        ∑ l, ((if d l = 0 then (0 : ℝ) else ‖star b ⬝ᵥ (fun i => C i l)‖ ^ 2 / d l : ℝ) : ℂ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : ∑ i, star (b i) * (coeff l * C i l) = coeff l * (star b ⬝ᵥ (fun i => C i l)) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    by_cases h0 : d l = 0
    · simp [coeff, h0]
    · simp only [coeff, h0, ↓reduceIte]
      rw [div_mul_eq_mul_div, ← hcb_star l, mul_comm, hnorm_sq, hnorm_eq, Complex.ofReal_div,
        hcb_star l]
  have hcross2 :
      ∑ i, star (∑ l, coeff l * C i l) * b i =
        ∑ l, ((if d l = 0 then (0 : ℝ) else ‖star b ⬝ᵥ (fun i => C i l)‖ ^ 2 / d l : ℝ) : ℂ) := by
    simp_rw [star_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : ∑ i, star (coeff l * C i l) * b i =
        star (coeff l) * (star (fun i => C i l) ⬝ᵥ b) := by
      simp only [dotProduct, Pi.star_apply, star_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, hterm]
  have hdiag :
      ∑ i, star (∑ j, coeff j * C i j) * (∑ l, coeff l * C i l) =
        ∑ l, ((if d l = 0 then (0 : ℝ) else ‖star b ⬝ᵥ (fun i => C i l)‖ ^ 2 / d l : ℝ) : ℂ) := by
    have hstep :
        ∑ i, star (∑ j, coeff j * C i j) * (∑ l, coeff l * C i l) =
          ∑ j, ∑ l, star (coeff j) * coeff l * (star (fun i => C i j) ⬝ᵥ (fun i => C i l)) := by
      simp_rw [star_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [dotProduct, Pi.star_apply, star_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hstep]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hcol_dot, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases h0 : d j = 0
    · simp [coeff, h0]
    · simp only [coeff, h0, ↓reduceIte, star_div₀]
      have hconj_d : star (d j : ℂ) = (d j : ℂ) := by simp
      have hdne : (d j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      rw [hconj_d]
      calc (star (star (fun i => C i j) ⬝ᵥ b) / (d j : ℂ)) *
              ((star (fun i => C i j) ⬝ᵥ b) / (d j : ℂ)) * (d j : ℂ)
          = (star (star (fun i => C i j) ⬝ᵥ b) * (star (fun i => C i j) ⬝ᵥ b)) / (d j : ℂ) := by
            field_simp [hdne]
        _ = ((‖star b ⬝ᵥ (fun i => C i j)‖ ^ 2 / d j : ℝ) : ℂ) := by
            rw [hnorm_sq, hnorm_eq, Complex.ofReal_div]
  have hexpand : star r ⬝ᵥ r =
      (∑ i, ((‖b i‖ ^ 2 : ℝ) : ℂ)) -
        ∑ l, ((if d l = 0 then (0 : ℝ) else ‖star b ⬝ᵥ (fun i => C i l)‖ ^ 2 / d l : ℝ) : ℂ) := by
    have h1 : star r ⬝ᵥ r =
        (∑ i, star (b i) * b i) -
        (∑ i, star (b i) * (∑ l, coeff l * C i l)) -
        (∑ i, star (∑ l, coeff l * C i l) * b i) +
        (∑ i, star (∑ j, coeff j * C i j) * (∑ l, coeff l * C i l)) := by
      simp only [dotProduct, r, Pi.star_apply, star_sub, sub_mul, mul_sub,
        Finset.sum_sub_distrib]
      ring
    rw [h1, hcross1, hcross2, hdiag]
    have hbb : ∑ i, star (b i) * b i = ∑ i, ((‖b i‖ ^ 2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun i _ => hnorm_sq (b i)
    rw [hbb]
    ring
  rw [hexpand, Complex.sub_re, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    Complex.ofReal_re, Complex.ofReal_re] at hr_nonneg
  linarith

/-- For any unit vector `ψ` in `ℂ^n ⊗ ℂ^m`, `(|ψ⟩⟨ψ|)^Γ` has minimum eigenvalue at least `-1/2`,
i.e., `1 + 2 • (|ψ⟩⟨ψ|)^Γ ⪰ 0`. -/
theorem posSemidef_one_add_two_pt_rankOne
    (ψ : Fin n × Fin m → ℂ) (hψ : (star ψ ⬝ᵥ ψ).re = 1) :
    (1 + (2 : ℂ) • partialTranspose (vecMulVec ψ (star ψ))).PosSemidef := by
  have hH : (1 + (2 : ℂ) • partialTranspose (vecMulVec ψ (star ψ))).IsHermitian := by
    refine Matrix.isHermitian_one.add ?_
    rw [IsHermitian, conjTranspose_smul,
      (partialTranspose_isHermitian (posSemidef_vecMulVec_self_star ψ).isHermitian).eq]
    simp
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hH, fun v => ?_⟩
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · -- Real part ≥ 0 via diagonalization of Ψᴴ Ψ and Bessel's inequality
    let Ψ : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun i j => ψ (i, j)
    let V : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun i j => v (i, j)
    have hΨ_psd : (Ψᴴ * Ψ).PosSemidef := posSemidef_conjTranspose_mul_self Ψ
    obtain ⟨U, d, hU, hdiag⟩ := GurvitsBarnum.Contr.exists_cdiag_of_isHermitian hΨ_psd.isHermitian
    have hUmem : U ∈ unitaryGroup (Fin m) ℂ := mem_unitaryGroup_iff'.mpr hU
    have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hUmem
    let C : Matrix (Fin n) (Fin m) ℂ := Ψ * U
    let B : Matrix (Fin n) (Fin m) ℂ := V * U.map (starRingEnd ℂ)
    have hCC : Cᴴ * C = diagonal (fun j => (d j : ℂ)) := by
      have h1 : Ψᴴ * Ψ = U * diagonal (fun j => (d j : ℂ)) * Uᴴ := hdiag
      calc Cᴴ * C = Uᴴ * (Ψᴴ * Ψ) * U := by
            simp only [C, conjTranspose_mul, Matrix.mul_assoc]
        _ = Uᴴ * (U * diagonal (fun j => (d j : ℂ)) * Uᴴ) * U := by rw [h1]
        _ = (Uᴴ * U) * diagonal (fun j => (d j : ℂ)) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = diagonal (fun j => (d j : ℂ)) := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    have hd_nn : ∀ j, 0 ≤ d j := fun j => by
      have hpos := (hΨ_psd.conjTranspose_mul_mul_same U).diag_nonneg (i := j)
      have hEq : Uᴴ * (Ψᴴ * Ψ) * U = diagonal (fun k => (d k : ℂ)) := by
        simpa only [C, conjTranspose_mul, Matrix.mul_assoc] using hCC
      rw [hEq, diagonal_apply_eq] at hpos
      exact (Complex.nonneg_iff.mp hpos).1
    have hd_sum : ∑ j : Fin m, d j = 1 := by
      have htr : (Cᴴ * C).trace = (Ψᴴ * Ψ).trace := by
        calc (Cᴴ * C).trace = (Uᴴ * (Ψᴴ * Ψ) * U).trace := by
              simp only [C, conjTranspose_mul, Matrix.mul_assoc]
          _ = (U * Uᴴ * (Ψᴴ * Ψ)).trace := by
              rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
          _ = (Ψᴴ * Ψ).trace := by rw [hUU, Matrix.one_mul]
      have htr1 : (Cᴴ * C).trace = ((∑ j, d j : ℝ) : ℂ) := by
        rw [hCC, trace_diagonal, Complex.ofReal_sum]
      have htr2 : (Ψᴴ * Ψ).trace.re = 1 := by
        have h : (Ψᴴ * Ψ).trace = star ψ ⬝ᵥ ψ := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
            Ψ, Matrix.of_apply, dotProduct, Pi.star_apply, Fintype.sum_prod_type]
          rw [Finset.sum_comm]
        rw [h, hψ]
      have hre := congrArg Complex.re (htr1.symm.trans htr)
      rw [Complex.ofReal_re, htr2] at hre
      exact hre
    have hB_norm : ∑ j : Fin m, ∑ i : Fin n, ‖B i j‖ ^ 2 = (star v ⬝ᵥ v).re := by
      have hUbar : (U.map (starRingEnd ℂ)) * (U.map (starRingEnd ℂ))ᴴ = 1 := by
        ext j l
        have h := congrFun (congrFun hUU j) l
        have hc := congrArg (starRingEnd ℂ) h
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply, Matrix.one_apply,
          map_sum, map_mul, Complex.star_def, starRingEnd_self_apply] at hc ⊢
        convert hc using 1
        split_ifs <;> simp
      have htr : (B * Bᴴ).trace = (V * Vᴴ).trace := by
        calc (B * Bᴴ).trace
            = (V * ((U.map (starRingEnd ℂ)) * (U.map (starRingEnd ℂ))ᴴ) * Vᴴ).trace := by
              simp only [B, conjTranspose_mul, Matrix.mul_assoc]
          _ = (V * Vᴴ).trace := by rw [hUbar, Matrix.mul_one]
      have h1 : (B * Bᴴ).trace.re = ∑ j : Fin m, ∑ i : Fin n, ‖B i j‖ ^ 2 := by
        rw [Finset.sum_comm]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
          Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_sum,
          Complex.ofReal_re]
      have h2 : (V * Vᴴ).trace.re = (star v ⬝ᵥ v).re := by
        have hv_tr : (V * Vᴴ).trace = star v ⬝ᵥ v := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, V,
            Matrix.of_apply, dotProduct, Pi.star_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [hv_tr]
      rw [← h1, htr, h2]
    let M : Matrix (Fin m) (Fin m) ℂ := Bᴴ * C
    have hM_trace :
        star v ⬝ᵥ (partialTranspose (vecMulVec ψ (star ψ))).mulVec v =
          ∑ j : Fin m, ∑ l : Fin m, M j l * star (M l j) := by
      let A : Matrix (Fin m) (Fin m) ℂ := Vᴴ * Ψ
      have hA_eq :
          star v ⬝ᵥ (partialTranspose (vecMulVec ψ (star ψ))).mulVec v =
            ∑ j : Fin m, ∑ l : Fin m, A j l * star (A l j) := by
        have hstep :
            ∑ j : Fin m, ∑ l : Fin m, A j l * star (A l j) =
              ∑ j : Fin m, ∑ l : Fin m, ∑ i : Fin n, ∑ k : Fin n,
                star (V i j) * Ψ i l * (star (Ψ k j) * V k l) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
          simp only [A, Matrix.mul_apply, conjTranspose_apply, star_sum, star_mul, star_star,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [hstep]
        simp only [dotProduct, mulVec, Pi.star_apply, partialTranspose, vecMulVec_apply,
          Fintype.sum_prod_type, Finset.mul_sum, Ψ, V, Matrix.of_apply]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_lhs =>
          arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun k _ => by ring
      have hMA : M = Uᵀ * A * U := by
        have hB' : Bᴴ = Uᵀ * Vᴴ := by
          simp only [B, conjTranspose_mul]
          congr 1
          ext j l
          simp [conjTranspose_apply, transpose_apply, Matrix.map_apply]
        simp only [M, hB', C, A, Matrix.mul_assoc]
      have hM_inv :
          ∑ j : Fin m, ∑ l : Fin m, M j l * star (M l j) =
            ∑ j : Fin m, ∑ l : Fin m, A j l * star (A l j) := by
        have hM_tr (X : Matrix (Fin m) (Fin m) ℂ) :
            ∑ j : Fin m, ∑ l : Fin m, X j l * star (X l j) =
              (X * X.map (starRingEnd ℂ)).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply,
            Complex.star_def]
        rw [hM_tr, hM_tr, hMA]
        have hconjM : (Uᵀ * A * U).map (starRingEnd ℂ) =
            Uᴴ * A.map (starRingEnd ℂ) * U.map (starRingEnd ℂ) := by
          ext j l
          simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul,
            conjTranspose_apply, transpose_apply, Complex.star_def]
        rw [hconjM]
        have h1 : (Uᵀ * A * U) * (Uᴴ * A.map (starRingEnd ℂ) * U.map (starRingEnd ℂ)) =
            Uᵀ * (A * A.map (starRingEnd ℂ)) * U.map (starRingEnd ℂ) := by
          calc (Uᵀ * A * U) * (Uᴴ * A.map (starRingEnd ℂ) * U.map (starRingEnd ℂ))
              = Uᵀ * A * (U * Uᴴ) * A.map (starRingEnd ℂ) * U.map (starRingEnd ℂ) := by
                simp only [Matrix.mul_assoc]
            _ = Uᵀ * (A * A.map (starRingEnd ℂ)) * U.map (starRingEnd ℂ) := by
                rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        have h2 : U.map (starRingEnd ℂ) * Uᵀ = 1 := by
          ext j l
          have h := congrFun (congrFun hUU j) l
          have hc := congrArg (starRingEnd ℂ) h
          simp only [Matrix.mul_apply, conjTranspose_apply, transpose_apply, Matrix.map_apply,
            Matrix.one_apply, map_sum, map_mul, Complex.star_def, starRingEnd_self_apply] at hc ⊢
          convert hc using 1
          split_ifs <;> simp
        rw [h1, Matrix.trace_mul_cycle, h2, Matrix.one_mul]
      rw [hA_eq, hM_inv]
    have hM_zero_of_d0 (j l : Fin m) (hl : d l = 0) : M j l = 0 := by
      have hcol (i : Fin n) : C i l = 0 := by
        have hnorm : ∑ k : Fin n, ‖C k l‖ ^ 2 = 0 := by
          have h := congrFun (congrFun hCC l) l
          simp only [Matrix.mul_apply, conjTranspose_apply, diagonal_apply_eq, hl,
            Complex.ofReal_zero] at h
          have hre := congrArg Complex.re h
          simpa only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
            Complex.re_sum, Complex.ofReal_re, Complex.zero_re] using hre
        have hi := Finset.single_le_sum (s := Finset.univ) (f := fun k => ‖C k l‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        exact norm_eq_zero.mp (by nlinarith)
      change (Bᴴ * C) j l = 0
      simp only [Matrix.mul_apply, conjTranspose_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [hcol i, mul_zero]
    have hpair (j l : Fin m) :
        -(if d l = 0 then (0 : ℝ) else ‖M j l‖ ^ 2 / d l) / 2 -
        (if d j = 0 then (0 : ℝ) else ‖M l j‖ ^ 2 / d j) / 2 ≤
          2 * (M j l * star (M l j)).re := by
      by_cases hjl : j = l
      · subst hjl
        have h1 : (M j j * star (M j j)).re = ‖M j j‖ ^ 2 := by
          rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [h1]
        have h2 : 0 ≤ if d j = 0 then (0 : ℝ) else ‖M j j‖ ^ 2 / d j := by
          split_ifs
          · exact le_rfl
          · exact div_nonneg (sq_nonneg _) (hd_nn j)
        linarith [sq_nonneg ‖M j j‖]
      · by_cases hdj : d j = 0
        · rw [hM_zero_of_d0 l j hdj, star_zero, mul_zero, Complex.zero_re, mul_zero]
          have h2 : 0 ≤ if d l = 0 then (0 : ℝ) else ‖M j l‖ ^ 2 / d l := by
            split_ifs
            · exact le_rfl
            · exact div_nonneg (sq_nonneg _) (hd_nn l)
          simp only [hdj, ↓reduceIte]
          linarith
        · by_cases hdl : d l = 0
          · rw [hM_zero_of_d0 j l hdl, zero_mul, Complex.zero_re, mul_zero]
            have h2 : 0 ≤ if d j = 0 then (0 : ℝ) else ‖M l j‖ ^ 2 / d j := by
              simp only [hdj, ↓reduceIte]
              exact div_nonneg (sq_nonneg _) (hd_nn j)
            simp only [hdl, ↓reduceIte]
            linarith
          · simp only [hdj, hdl, ↓reduceIte]
            have hdj_pos : 0 < d j := (hd_nn j).lt_of_ne' hdj
            have hdl_pos : 0 < d l := (hd_nn l).lt_of_ne' hdl
            have hsum_le : d j + d l ≤ 1 := by
              have hsub : ({j, l} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
              have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hd_nn k
              rw [Finset.sum_pair hjl, hd_sum] at hs
              exact hs
            have hre_ge : -(‖M j l‖ * ‖M l j‖) ≤ (M j l * star (M l j)).re := by
              have h1 := neg_abs_le (M j l * star (M l j)).re
              have h2 := Complex.abs_re_le_norm (M j l * star (M l j))
              rw [norm_mul, norm_star] at h2
              linarith
            have hrt1 : 2 * Real.sqrt (d j) * Real.sqrt (d l) ≤ 1 := by
              have hrt : 2 * (Real.sqrt (d j) * Real.sqrt (d l)) ≤ d j + d l := by
                nlinarith [sq_nonneg (Real.sqrt (d j) - Real.sqrt (d l)),
                  Real.sq_sqrt (hd_nn j), Real.sq_sqrt (hd_nn l)]
              linarith
            have h3 : 4 * d j * d l ≤ 2 * Real.sqrt (d j) * Real.sqrt (d l) := by
              have hx0 : 0 ≤ 2 * Real.sqrt (d j) * Real.sqrt (d l) := by positivity
              have hsq2 : (2 * Real.sqrt (d j) * Real.sqrt (d l)) ^ 2 = 4 * d j * d l := by
                calc (2 * Real.sqrt (d j) * Real.sqrt (d l)) ^ 2
                    = 4 * Real.sqrt (d j) ^ 2 * Real.sqrt (d l) ^ 2 := by ring
                  _ = 4 * d j * d l := by rw [Real.sq_sqrt (hd_nn j), Real.sq_sqrt (hd_nn l)]
              nlinarith [mul_le_mul_of_nonneg_left hrt1 hx0]
            have h2 : 2 * Real.sqrt (d j) * Real.sqrt (d l) * (‖M j l‖ * ‖M l j‖) ≤
                d j * ‖M j l‖ ^ 2 + d l * ‖M l j‖ ^ 2 := by
              nlinarith [sq_nonneg (Real.sqrt (d j) * ‖M j l‖ - Real.sqrt (d l) * ‖M l j‖),
                Real.sq_sqrt (hd_nn j), Real.sq_sqrt (hd_nn l)]
            have halg : 4 * d j * d l * (‖M j l‖ * ‖M l j‖) ≤
                d j * ‖M j l‖ ^ 2 + d l * ‖M l j‖ ^ 2 :=
              le_trans (mul_le_mul_of_nonneg_right h3
                (mul_nonneg (norm_nonneg (M j l)) (norm_nonneg (M l j)))) h2
            have hdiv : 2 * (‖M j l‖ * ‖M l j‖) ≤
                (‖M j l‖ ^ 2 / d l) / 2 + (‖M l j‖ ^ 2 / d j) / 2 := by
              have hmul := div_le_div_of_nonneg_right halg (show 0 ≤ 2 * d j * d l by positivity)
              have hL : 4 * d j * d l * (‖M j l‖ * ‖M l j‖) / (2 * d j * d l) =
                  2 * (‖M j l‖ * ‖M l j‖) := by field_simp [hdj, hdl]; ring
              have hR : (d j * ‖M j l‖ ^ 2 + d l * ‖M l j‖ ^ 2) / (2 * d j * d l) =
                  (‖M j l‖ ^ 2 / d l) / 2 + (‖M l j‖ ^ 2 / d j) / 2 := by
                field_simp [hdj, hdl]
              linarith
            linarith
    have hsum_pair :=
      Finset.sum_le_sum (s := Finset.univ) fun j _ =>
        Finset.sum_le_sum (s := Finset.univ) fun l _ => hpair j l
    have hRHS :
        ∑ j : Fin m, ∑ l : Fin m, 2 * (M j l * star (M l j)).re =
          2 * (star v ⬝ᵥ (partialTranspose (vecMulVec ψ (star ψ))).mulVec v).re := by
      rw [hM_trace, Complex.re_sum]
      simp_rw [Complex.re_sum, ← Finset.mul_sum]
    have hLHS :
        ∑ j : Fin m, ∑ l : Fin m,
          (-(if d l = 0 then (0 : ℝ) else ‖M j l‖ ^ 2 / d l) / 2 -
            (if d j = 0 then (0 : ℝ) else ‖M l j‖ ^ 2 / d j) / 2) =
          -(∑ j : Fin m, ∑ l : Fin m,
            if d l = 0 then (0 : ℝ) else ‖M j l‖ ^ 2 / d l) := by
      let S : ℝ := ∑ j : Fin m, ∑ l : Fin m,
        if d l = 0 then (0 : ℝ) else ‖M j l‖ ^ 2 / d l
      have hcomm :
          ∑ j : Fin m, ∑ l : Fin m,
            (if d j = 0 then (0 : ℝ) else ‖M l j‖ ^ 2 / d j) = S := Finset.sum_comm
      have hsplit :
          ∑ j : Fin m, ∑ l : Fin m,
            (-(if d l = 0 then (0 : ℝ) else ‖M j l‖ ^ 2 / d l) / 2 -
              (if d j = 0 then (0 : ℝ) else ‖M l j‖ ^ 2 / d j) / 2) =
            -(S / 2) - (∑ j : Fin m, ∑ l : Fin m,
              if d j = 0 then (0 : ℝ) else ‖M l j‖ ^ 2 / d j) / 2 := by
        simp only [Finset.sum_sub_distrib, neg_div, Finset.sum_neg_distrib, ← Finset.sum_div, S]
      rw [hsplit, hcomm]
      ring
    have hbessel_sum :
        ∑ j : Fin m, ∑ l : Fin m,
          (if d l = 0 then (0 : ℝ) else ‖M j l‖ ^ 2 / d l) ≤ (star v ⬝ᵥ v).re := by
      rw [← hB_norm]
      refine Finset.sum_le_sum fun j _ => ?_
      have horth : ∀ a b, (Cᴴ * C) a b = if a = b then (d a : ℂ) else 0 := fun a b => by
        rw [hCC, diagonal_apply]
      have hb := bessel_orthogonal_cols horth (fun i => B i j)
      refine le_trans (le_of_eq ?_) hb
      refine Finset.sum_congr rfl fun l _ => ?_
      have heq : M j l = star (fun i => B i j) ⬝ᵥ (fun i => C i l) := by
        simp only [M, Matrix.mul_apply, conjTranspose_apply, dotProduct, Pi.star_apply]
      rw [heq]
    have hgoal :
        (star v ⬝ᵥ (1 + (2 : ℂ) • partialTranspose (vecMulVec ψ (star ψ))).mulVec v).re =
          (star v ⬝ᵥ v).re +
            2 * (star v ⬝ᵥ (partialTranspose (vecMulVec ψ (star ψ))).mulVec v).re := by
      rw [add_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, Complex.add_re]
      simp [Complex.mul_re]
    rw [hgoal]
    linarith [hLHS, hRHS, hsum_pair, hbessel_sum]
  · -- Imaginary part = 0 by Hermiticity
    have hconj := congrArg Complex.im (by
      calc star (star v ⬝ᵥ (1 + (2 : ℂ) • partialTranspose (vecMulVec ψ (star ψ))).mulVec v)
          = star ((1 + (2 : ℂ) • partialTranspose (vecMulVec ψ (star ψ))).mulVec v) ⬝ᵥ v := by
            simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star, mul_comm]
        _ = star v ⬝ᵥ (1 + (2 : ℂ) • partialTranspose (vecMulVec ψ (star ψ)))ᴴ.mulVec v := by
            rw [star_mulVec, dotProduct_mulVec]
        _ = star v ⬝ᵥ (1 + (2 : ℂ) • partialTranspose (vecMulVec ψ (star ψ))).mulVec v := by
            rw [hH.eq] :
      star (star v ⬝ᵥ (1 + (2 : ℂ) • partialTranspose (vecMulVec ψ (star ψ))).mulVec v) =
        star v ⬝ᵥ (1 + (2 : ℂ) • partialTranspose (vecMulVec ψ (star ψ))).mulVec v)
    simp only [Complex.star_def, Complex.conj_im] at hconj
    linarith

end ConeDuality

end OpenQuantumProblem15
end
