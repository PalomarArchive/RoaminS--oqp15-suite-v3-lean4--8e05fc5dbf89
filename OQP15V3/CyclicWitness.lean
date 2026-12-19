module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.ConeDuality
public import OQP15V3.Frobenius

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix

namespace OpenQuantumProblem15.Cyclic143

/-! # Phase 3A: Cyclic Strictly-PPT State & Tanahashi–Tomiyama Witness (`d ≥ 3`)

Certifies `PROOF_v143.md §2`:
1. Fifth-root phase sum representation of `R_d`, yielding `R_d ⪰ 0`, `R_d^Γ ⪰ 0`, and
   `R_d ∈ IsSeparableCone` together with exact product-state domination `⟨h⊗h, V(h⊗h)⟩ ≤ Tr(V R_d)`.
2. Strict positivity of `Y_d` and `Y_d^Γ`, hence `S_d ≻ 0`, `S_d^Γ ≻ 0`, `IsDensityMatrix ρ_d`,
   `ρ_d ≻ 0`, `ρ_d^Γ ≻ 0`, and Frobenius bound `‖Y_d‖_F^2 ≤ 16 d^2`.
3. Product-positivity of the Tanahashi–Tomiyama cyclic witness `T_d = (d - 1) I_D + I_C - F`
   via the elementary symmetric / AM–GM identity `∑_i 1 / ((d - 1) + x_{i-1}/x_i) ≤ 1`.
4. Exact pairing `Tr(T_d R_d) = 0` and `Tr(T_d Y_d) = -d η / (2 (d - 1 + η)) < 0`, certifying
   `Tr(T_d ρ_d) < 0` and `¬ IsSeparable ρ_d`. -/

/-! ## Section 0: Small Complex / Matrix / Modular Helpers -/

theorem conj_mul_eq_normSq (z : ℂ) : (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.mul_conj]

private theorem posSemidef_finset_sum {ι n : Type*} [DecidableEq ι] [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix n n ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem posSemidef_ofReal_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • A).PosSemidef :=
  hA.smul (Complex.nonneg_iff.mpr ⟨hc, rfl⟩)

private theorem posDef_ofReal_smul {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • A).PosDef :=
  hA.smul (Complex.pos_iff.mpr ⟨hc, rfl⟩)

private theorem posSemidef_add_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosDef) :
    (A + B).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.add hB.isHermitian, fun v hv => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  exact add_pos_of_nonneg_of_pos (hA.dotProduct_mulVec_nonneg v) (hB.dotProduct_mulVec_pos hv)

private theorem mod_succ_ne_self {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    i.val ≠ (i.val + 1) % d := by
  have hi := i.isLt
  by_cases h : i.val + 1 < d
  · rw [Nat.mod_eq_of_lt h]; omega
  · have htop : i.val + 1 = d := by omega
    rw [htop, Nat.mod_self]; omega

/-! ## Section 1: Primitive Fifth Root of Unity and Phase Vectors -/

/-- Primitive 5th root of unity `ζ₅ = exp(2πi / 5)`. -/
noncomputable def zeta5 : ℂ := Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)

theorem zeta5_pow_five : zeta5 ^ 5 = 1 := by
  dsimp only [zeta5]
  rw [← Complex.exp_nat_mul]
  have h : ((5 : ℕ) : ℂ) * (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.exp_two_pi_mul_I

theorem zeta5_ne_zero : zeta5 ≠ 0 := Complex.exp_ne_zero _

theorem star_zeta5 : star zeta5 = zeta5⁻¹ := by
  dsimp only [zeta5]
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, Complex.exp_neg]

theorem zeta5_mul_star : zeta5 * star zeta5 = 1 := by
  rw [star_zeta5, mul_inv_cancel₀ zeta5_ne_zero]

theorem zeta5_pow_mul_star (n : ℕ) : zeta5 ^ n * star (zeta5 ^ n) = 1 := by
  rw [star_pow, ← mul_pow, zeta5_mul_star, one_pow]

theorem zeta5_zpow_mul_star (e : ℤ) : zeta5 ^ e * star (zeta5 ^ e) = 1 := by
  rw [star_zpow₀, star_zeta5, _root_.inv_zpow', ← zpow_add₀ zeta5_ne_zero, add_neg_cancel, zpow_zero]

theorem zeta5_zpow_five_mul (q : ℤ) : zeta5 ^ (5 * q) = 1 := by
  rw [_root_.zpow_mul, show (5 : ℤ) = ((5 : ℕ) : ℤ) by rfl, zpow_natCast, zeta5_pow_five,
    _root_.one_zpow]

theorem zeta5_pow_ne_one {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) : zeta5 ^ k ≠ 1 := by
  intro heq
  have him : (zeta5 ^ k).im = 0 := by rw [heq]; simp
  have hexp : zeta5 ^ k = Complex.exp (((k : ℝ) * (2 * Real.pi / 5) : ℝ) * Complex.I) := by
    dsimp only [zeta5]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_im] at him
  have hpi := Real.pi_pos
  interval_cases k
  · have hpos : 0 < Real.sin ((1 : ℕ) * (2 * Real.pi / 5)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by push_cast; linarith)
    linarith
  · have hpos : 0 < Real.sin ((2 : ℕ) * (2 * Real.pi / 5)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by push_cast; linarith)
    linarith
  · have hneg : Real.sin ((3 : ℕ) * (2 * Real.pi / 5)) < 0 := by
      have harg : (3 : ℕ) * (2 * Real.pi / 5) = Real.pi / 5 + Real.pi := by push_cast; ring
      rw [harg, Real.sin_add_pi]
      linarith [Real.sin_pos_of_pos_of_lt_pi (show 0 < Real.pi / 5 by linarith)
        (show Real.pi / 5 < Real.pi by linarith)]
    linarith
  · have hneg : Real.sin ((4 : ℕ) * (2 * Real.pi / 5)) < 0 := by
      have harg : (4 : ℕ) * (2 * Real.pi / 5) = 3 * Real.pi / 5 + Real.pi := by push_cast; ring
      rw [harg, Real.sin_add_pi]
      linarith [Real.sin_pos_of_pos_of_lt_pi (show 0 < 3 * Real.pi / 5 by linarith)
        (show 3 * Real.pi / 5 < Real.pi by linarith)]
    linarith

/-- Orthogonality of 5th roots of unity for arbitrary integer exponents. -/
theorem sum_zeta5_zpow (e : ℤ) :
    ∑ c : Fin 5, zeta5 ^ (e * (c.val : ℤ)) = if (5 : ℤ) ∣ e then (5 : ℂ) else 0 := by
  let w : ℂ := zeta5 ^ e
  have hterm (c : Fin 5) : zeta5 ^ (e * (c.val : ℤ)) = w ^ c.val := by
    dsimp only [w]; rw [_root_.zpow_mul, zpow_natCast]
  simp_rw [hterm]
  by_cases hd : (5 : ℤ) ∣ e
  · obtain ⟨q, rfl⟩ := hd
    have hw : w = 1 := zeta5_zpow_five_mul q
    simp [hw]
  · simp only [hd, ↓reduceIte]
    have hw_ne : w ≠ 1 := by
      have hdiv : e = 5 * (e / 5) + e % 5 := by linarith [Int.emod_add_mul_ediv e 5]
      have hmod_ge : 0 ≤ e % 5 := Int.emod_nonneg e (by norm_num)
      have hmod_lt : e % 5 < 5 := Int.emod_lt_of_pos e (by norm_num)
      have hmod_ne : e % 5 ≠ 0 := fun h0 => hd (Int.dvd_of_emod_eq_zero h0)
      have hw_eq : w = zeta5 ^ (e % 5).toNat := by
        dsimp only [w]
        conv_lhs => rw [hdiv]
        rw [zpow_add₀ zeta5_ne_zero, zeta5_zpow_five_mul, one_mul,
          ← zpow_natCast, Int.toNat_of_nonneg hmod_ge]
      rw [hw_eq]
      exact zeta5_pow_ne_one (by omega) (by omega)
    have hmul : (w - 1) * (∑ c : Fin 5, w ^ c.val) = 0 := by
      have hw5 : w ^ 5 = 1 := by
        dsimp only [w]
        rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, show ((5 : ℕ) : ℤ) = 5 by rfl,
          zeta5_zpow_five_mul]
      rw [Fin.sum_univ_five]
      change (w - 1) * (w ^ 0 + w ^ 1 + w ^ 2 + w ^ 3 + w ^ 4) = 0
      linear_combination hw5
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hw_ne)

/-- Phase vector `h ↦ (ζ₅^{h(0)}, ..., ζ₅^{h(d-1)}) ∈ ℂ^d`. -/
noncomputable def phaseVec {d : ℕ} (h : Fin d → Fin 5) : Fin d → ℂ :=
  fun i => zeta5 ^ (h i).val

/-- Product phase vector `h ⊗ h ∈ ℂ^d ⊗ ℂ^d`. -/
noncomputable def phaseProd {d : ℕ} (h : Fin d → Fin 5) : Fin d × Fin d → ℂ :=
  fun p => phaseVec h p.1 * phaseVec h p.2

theorem phaseVec_mul_star {d : ℕ} (h : Fin d → Fin 5) (i : Fin d) :
    phaseVec h i * star (phaseVec h i) = 1 := zeta5_pow_mul_star _

theorem phaseVec_normSq {d : ℕ} (h : Fin d → Fin 5) (i : Fin d) :
    Complex.normSq (phaseVec h i) = 1 := by
  have := congrArg Complex.re (phaseVec_mul_star h i)
  simpa [Complex.star_def, Complex.mul_conj] using this

theorem star_phaseVec {d : ℕ} (h : Fin d → Fin 5) (i : Fin d) :
    star (phaseVec h i) = zeta5 ^ (-(h i).val : ℤ) := by
  dsimp only [phaseVec]
  rw [star_pow, star_zeta5, inv_pow, ← zpow_natCast, ← _root_.zpow_neg]

/-- Product-of-sums identity over all `h : Fin d → Fin 5`:
`∑ h, ∏ r, zeta5^(e r * h r) = if ∀ r, 5 ∣ e r then 5^d else 0`. -/
theorem sum_phase_exp {d : ℕ} (e : Fin d → ℤ) :
    ∑ h : Fin d → Fin 5, ∏ r : Fin d, zeta5 ^ (e r * ((h r).val : ℤ)) =
    if ∀ r : Fin d, (5 : ℤ) ∣ e r then ((5 : ℝ) ^ d : ℂ) else 0 := by
  rw [← Fintype.prod_sum (fun (r : Fin d) (c : Fin 5) => zeta5 ^ (e r * (c.val : ℤ)))]
  simp_rw [sum_zeta5_zpow]
  by_cases hall : ∀ r : Fin d, (5 : ℤ) ∣ e r
  · have hite : (if ∀ r : Fin d, (5 : ℤ) ∣ e r then ((5 : ℝ) ^ d : ℂ) else 0) =
        ((5 : ℝ) ^ d : ℂ) := ite_eq_left_iff.mpr fun hn => absurd hall hn
    rw [hite]
    simp only [hall, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  · simp only [hall, ↓reduceIte]
    push Not at hall
    obtain ⟨r0, hr0⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ r0) (by simp [hr0])

/-! ## Section 2: Components `R_d`, `Y_d`, Fifth-Root Representation & Strict PPT -/

noncomputable def cyclicEta (d : ℕ) : ℝ := 1 / (100 * (d : ℝ) ^ 3)

noncomputable def cyclicAlpha (d : ℕ) : ℝ := 1 / (2 * ((d : ℝ) - 1 + cyclicEta d))

noncomputable def cyclicRPhase (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of (fun (i j : Fin d × Fin d) =>
    if i = j ∨ (i.1 = j.2 ∧ i.2 = j.1) then (((5 : ℝ) ^ (d - 1) : ℝ) : ℂ) else 0)

noncomputable def cyclicR (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  cyclicRPhase d + cyclicOtherProj d

noncomputable def cyclicY (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  flipOp d + ((1 / 2 : ℝ) : ℂ) • cyclicShiftProj d + (2 : ℂ) • cyclicOtherProj d +
    (cyclicAlpha d : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)

theorem cyclicObstructionUnnorm_eq (d : ℕ) :
    cyclicObstructionUnnorm d =
      cyclicR d + (((((d : ℝ) ^ (40 * d))⁻¹ : ℝ) : ℂ)) • cyclicY d := rfl

theorem cyclicEta_pos {d : ℕ} (hd : 3 ≤ d) : 0 < cyclicEta d := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  dsimp only [cyclicEta]; positivity

theorem cyclicAlpha_pos {d : ℕ} (hd : 3 ≤ d) : 0 < cyclicAlpha d := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have heta := cyclicEta_pos hd
  dsimp only [cyclicAlpha]
  exact div_pos one_pos (by linarith)

theorem cyclicAlpha_le_quarter {d : ℕ} (hd : 3 ≤ d) : cyclicAlpha d ≤ 1 / 4 := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have heta := cyclicEta_pos hd
  dsimp only [cyclicAlpha]
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- Entry-level exact characterization of the 4-index multiset equation `{p.1, p.2} = {q.1, q.2}`. -/
theorem pair_exp_zero_iff {d : ℕ} (p q : Fin d × Fin d) :
    (∀ r : Fin d,
      (5 : ℤ) ∣ ((if r = p.1 then (1 : ℤ) else 0) + (if r = p.2 then 1 else 0) -
        (if r = q.1 then 1 else 0) - (if r = q.2 then 1 else 0))) ↔
    (p = q ∨ (p.1 = q.2 ∧ p.2 = q.1)) := by
  have hsmall (r : Fin d) :
      ((5 : ℤ) ∣ ((if r = p.1 then (1 : ℤ) else 0) + (if r = p.2 then 1 else 0) -
        (if r = q.1 then 1 else 0) - (if r = q.2 then 1 else 0))) ↔
      ((if r = p.1 then (1 : ℤ) else 0) + (if r = p.2 then 1 else 0) =
        (if r = q.1 then 1 else 0) + (if r = q.2 then 1 else 0)) := by
    split_ifs <;> omega
  simp_rw [hsmall]
  rcases p with ⟨i, j⟩; rcases q with ⟨k, l⟩
  constructor
  · intro hall
    have hi := hall i
    have hj := hall j
    by_cases hik : i = k
    · subst hik
      by_cases hjl : j = l
      · left; exact Prod.ext rfl hjl
      · simp only [↓reduceIte, hjl] at hj
        by_cases hji : j = i
        · subst hji
          have hl := hall l
          simp only [↓reduceIte, Ne.symm hjl] at hl
          omega
        · simp only [hji, ↓reduceIte] at hj; omega
    · simp only [↓reduceIte, hik] at hi
      by_cases hil : i = l
      · subst hil
        by_cases hjk : j = k
        · right; exact ⟨rfl, hjk⟩
        · simp only [↓reduceIte, hjk] at hj
          by_cases hji : j = i
          · subst hji
            have hk := hall k
            simp only [↓reduceIte, Ne.symm hik] at hk
            omega
          · simp only [hji, ↓reduceIte] at hj; omega
      · simp only [hil, ↓reduceIte] at hi; omega
  · rintro (h | ⟨h1, h2⟩)
    · cases h; intro r; rfl
    · subst h1; subst h2; intro r; ring

/-- Exact fifth-root sum representation of `cyclicRPhase d` over all `h : Fin d → Fin 5`. -/
theorem cyclicRPhase_eq_sum_phase {d : ℕ} (hd : 1 ≤ d) :
    cyclicRPhase d =
      ((5 : ℂ)⁻¹) • ∑ h : Fin d → Fin 5,
        vecMulVec (phaseProd h) (star (phaseProd h)) := by
  ext p q
  simp only [cyclicRPhase, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply,
    vecMulVec_apply, Pi.star_apply, smul_eq_mul, phaseProd, star_mul]
  let e : Fin d → ℤ := fun r =>
    (if r = p.1 then (1 : ℤ) else 0) + (if r = p.2 then 1 else 0) -
    (if r = q.1 then 1 else 0) - (if r = q.2 then 1 else 0)
  have hterm (h : Fin d → Fin 5) :
      phaseVec h p.1 * phaseVec h p.2 * (star (phaseVec h q.2) * star (phaseVec h q.1)) =
      ∏ r : Fin d, zeta5 ^ (e r * ((h r).val : ℤ)) := by
    have hsplit (r : Fin d) :
        zeta5 ^ (e r * ((h r).val : ℤ)) =
        (if r = p.1 then phaseVec h r else 1) *
        (if r = p.2 then phaseVec h r else 1) *
        (if r = q.1 then star (phaseVec h r) else 1) *
        (if r = q.2 then star (phaseVec h r) else 1) := by
      dsimp only [e]
      have h1 : zeta5 ^ ((if r = p.1 then (1 : ℤ) else 0) * ((h r).val : ℤ)) =
          if r = p.1 then phaseVec h r else 1 := by
        split_ifs <;> simp [phaseVec]
      have h2 : zeta5 ^ ((if r = p.2 then (1 : ℤ) else 0) * ((h r).val : ℤ)) =
          if r = p.2 then phaseVec h r else 1 := by
        split_ifs <;> simp [phaseVec]
      have h3 : zeta5 ^ ((-(if r = q.1 then (1 : ℤ) else 0)) * ((h r).val : ℤ)) =
          if r = q.1 then star (phaseVec h r) else 1 := by
        split_ifs <;> simp [star_phaseVec]
      have h4 : zeta5 ^ ((-(if r = q.2 then (1 : ℤ) else 0)) * ((h r).val : ℤ)) =
          if r = q.2 then star (phaseVec h r) else 1 := by
        split_ifs <;> simp [star_phaseVec]
      have hexp_eq :
          ((if r = p.1 then (1 : ℤ) else 0) + (if r = p.2 then 1 else 0) -
           (if r = q.1 then 1 else 0) - (if r = q.2 then 1 else 0)) * ((h r).val : ℤ) =
          (if r = p.1 then (1 : ℤ) else 0) * ((h r).val : ℤ) +
          (if r = p.2 then (1 : ℤ) else 0) * ((h r).val : ℤ) +
          (-(if r = q.1 then (1 : ℤ) else 0)) * ((h r).val : ℤ) +
          (-(if r = q.2 then (1 : ℤ) else 0)) * ((h r).val : ℤ) := by ring
      rw [hexp_eq, zpow_add₀ zeta5_ne_zero, zpow_add₀ zeta5_ne_zero, zpow_add₀ zeta5_ne_zero,
        h1, h2, h3, h4]
    simp only [hsplit, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [hterm]
  rw [sum_phase_exp e]
  by_cases hcond : p = q ∨ (p.1 = q.2 ∧ p.2 = q.1)
  · have hall : ∀ r : Fin d, (5 : ℤ) ∣ e r := (pair_exp_zero_iff p q).mpr hcond
    have hite1 : (if p = q ∨ (p.1 = q.2 ∧ p.2 = q.1) then (((5 : ℝ) ^ (d - 1) : ℝ) : ℂ) else 0) =
        (((5 : ℝ) ^ (d - 1) : ℝ) : ℂ) := ite_eq_left_iff.mpr fun hn => absurd hcond hn
    have hite2 : (if ∀ r : Fin d, (5 : ℤ) ∣ e r then ((5 : ℝ) ^ d : ℂ) else 0) =
        ((5 : ℝ) ^ d : ℂ) := ite_eq_left_iff.mpr fun hn => absurd hall hn
    rw [hite1, hite2]
    have hpow : ((5 : ℝ) ^ d : ℂ) = 5 * (((5 : ℝ) ^ (d - 1) : ℝ) : ℂ) := by
      have hd1 : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd1]
      push_cast; rw [pow_succ]; ring
    rw [hpow, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (5 : ℂ) ≠ 0), one_mul]
  · have hnot : ¬ ∀ r : Fin d, (5 : ℤ) ∣ e r := fun h => hcond ((pair_exp_zero_iff p q).mp h)
    simp only [hcond, hnot, ↓reduceIte, mul_zero]

/-- Global phase shift leaves the rank-1 projector `|phaseProd h⟩⟨phaseProd h|` invariant. -/
theorem vecMulVec_phaseProd_shift {d : ℕ} (h : Fin d → Fin 5) (c : Fin 5) :
    vecMulVec (phaseProd (fun i => h i + c)) (star (phaseProd (fun i => h i + c))) =
    vecMulVec (phaseProd h) (star (phaseProd h)) := by
  have hfac (i : Fin d) : phaseVec (fun j => h j + c) i = zeta5 ^ c.val * phaseVec h i := by
    dsimp only [phaseVec]
    have hmod : ((h i + c).val : ℤ) = ((h i).val : ℤ) + (c.val : ℤ) -
        5 * ((((h i).val + c.val) / 5 : ℕ) : ℤ) := by
      have h1 : (h i + c).val = ((h i).val + c.val) % 5 := rfl
      have := Nat.div_add_mod ((h i).val + c.val) 5
      omega
    rw [← zpow_natCast, hmod, sub_eq_add_neg, zpow_add₀ zeta5_ne_zero, zpow_add₀ zeta5_ne_zero,
      ← mul_neg, zeta5_zpow_five_mul, mul_one, zpow_natCast, zpow_natCast, mul_comm]
  ext p q
  simp only [vecMulVec_apply, Pi.star_apply, phaseProd, hfac, star_mul]
  have hu := zeta5_pow_mul_star c.val
  calc zeta5 ^ c.val * phaseVec h p.1 * (zeta5 ^ c.val * phaseVec h p.2) *
        (star (phaseVec h q.2) * star (zeta5 ^ c.val) * (star (phaseVec h q.1) * star (zeta5 ^ c.val)))
      = (zeta5 ^ c.val * star (zeta5 ^ c.val)) * (zeta5 ^ c.val * star (zeta5 ^ c.val)) *
          (phaseVec h p.1 * phaseVec h p.2 * (star (phaseVec h q.2) * star (phaseVec h q.1))) := by ring
    _ = phaseVec h p.1 * phaseVec h p.2 * (star (phaseVec h q.2) * star (phaseVec h q.1)) := by
          rw [hu, one_mul, one_mul]

/-- Every product phase vector `phaseProd h` has cost `≤ (V * cyclicR d).trace.re` for any
product-positive `V`, and every `B`-diagonal entry has `0 ≤ (V p p).re ≤ (V * cyclicR d).trace.re`. -/
theorem bp_trace_cyclicR_ge {d : ℕ} (hd : 3 ≤ d)
    {V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hV : IsProductPositive V) :
    0 ≤ (V * cyclicR d).trace.re ∧
    (∀ h : Fin d → Fin 5,
      (star (phaseProd h) ⬝ᵥ V.mulVec (phaseProd h)).re ≤ (V * cyclicR d).trace.re) ∧
    (∀ p : Fin d × Fin d, p.1 ≠ p.2 → p.2.val ≠ (p.1.val + 1) % d →
      0 ≤ (V p p).re ∧ (V p p).re ≤ (V * cyclicR d).trace.re) := by
  have hd1 : 1 ≤ d := by omega
  have htr_R : (V * cyclicR d).trace.re =
      (5 : ℝ)⁻¹ * (∑ h : Fin d → Fin 5, (star (phaseProd h) ⬝ᵥ V.mulVec (phaseProd h)).re) +
      ∑ p : Fin d × Fin d,
        if p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d then (V p p).re else 0 := by
    rw [cyclicR, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    congr 1
    · rw [cyclicRPhase_eq_sum_phase hd1, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.mul_sum, Matrix.trace_sum, Complex.mul_re,
        show ((5 : ℂ)⁻¹).re = (5 : ℝ)⁻¹ by norm_num,
        show ((5 : ℂ)⁻¹).im = 0 by norm_num, zero_mul, sub_zero, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      have hquad : (V * vecMulVec (phaseProd h) (star (phaseProd h))).trace =
          star (phaseProd h) ⬝ᵥ V.mulVec (phaseProd h) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply,
          Pi.star_apply, dotProduct, mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [hquad]
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cyclicOtherProj,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p]
      · by_cases hB : p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d <;> simp [hB]
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (Finset.mem_univ p) h
  have hnn_h (h : Fin d → Fin 5) :
      0 ≤ (star (phaseProd h) ⬝ᵥ V.mulVec (phaseProd h)).re :=
    hV.2 (phaseVec h) (phaseVec h)
  have hnn_diag (p : Fin d × Fin d) : 0 ≤ (V p p).re := by
    let ea : Fin d → ℂ := fun i => if i = p.1 then 1 else 0
    let eb : Fin d → ℂ := fun j => if j = p.2 then 1 else 0
    have hq := hV.2 ea eb
    have heq : (star (fun q : Fin d × Fin d => ea q.1 * eb q.2) ⬝ᵥ
        V.mulVec (fun q => ea q.1 * eb q.2)) = V p p := by
      simp only [dotProduct, mulVec, Pi.star_apply, ea, eb]
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, mul_one, star_one, one_mul]
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hq
          by_cases h1 : q.1 = p.1
          · have h2 : q.2 ≠ p.2 := fun h2 => hq (Prod.ext h1 h2)
            simp [h1, h2]
          · simp [h1]
        · intro h; exact absurd (Finset.mem_univ p) h
      · intro q _ hq
        by_cases h1 : q.1 = p.1
        · have h2 : q.2 ≠ p.2 := fun h2 => hq (Prod.ext h1 h2)
          simp [h1, h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ p) h
    rwa [heq] at hq
  have hB_nn : 0 ≤ ∑ p : Fin d × Fin d,
      if p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d then (V p p).re else 0 :=
    Finset.sum_nonneg fun p _ => by split_ifs <;> [exact hnn_diag p; exact le_rfl]
  have hP_nn : 0 ≤ (5 : ℝ)⁻¹ * ∑ h : Fin d → Fin 5,
      (star (phaseProd h) ⬝ᵥ V.mulVec (phaseProd h)).re :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun h _ => hnn_h h)
  refine ⟨by linarith [htr_R], ?_, ?_⟩
  · intro h0
    let orbit : Finset (Fin d → Fin 5) :=
      Finset.univ.image (fun c : Fin 5 => fun i : Fin d => h0 i + c)
    have hcard : orbit.card = 5 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro c1 c2 heq
        have h0eq := congrFun heq ⟨0, by omega⟩
        exact add_left_cancel h0eq
    have hval (h : Fin d → Fin 5) (hh : h ∈ orbit) :
        (star (phaseProd h) ⬝ᵥ V.mulVec (phaseProd h)).re =
        (star (phaseProd h0) ⬝ᵥ V.mulVec (phaseProd h0)).re := by
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hh
      have htr1 : (star (phaseProd (fun i => h0 i + c)) ⬝ᵥ
          V.mulVec (phaseProd (fun i => h0 i + c))) =
          (V * vecMulVec (phaseProd (fun i => h0 i + c))
            (star (phaseProd (fun i => h0 i + c)))).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply,
          Pi.star_apply, dotProduct, mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      have htr0 : (star (phaseProd h0) ⬝ᵥ V.mulVec (phaseProd h0)) =
          (V * vecMulVec (phaseProd h0) (star (phaseProd h0))).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply,
          Pi.star_apply, dotProduct, mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
      rw [htr1, vecMulVec_phaseProd_shift, ← htr0]
    have hsub : ∑ h ∈ orbit, (star (phaseProd h) ⬝ᵥ V.mulVec (phaseProd h)).re ≤
        ∑ h : Fin d → Fin 5, (star (phaseProd h) ⬝ᵥ V.mulVec (phaseProd h)).re :=
      Finset.sum_le_univ_sum_of_nonneg hnn_h
    have horb : ∑ h ∈ orbit, (star (phaseProd h) ⬝ᵥ V.mulVec (phaseProd h)).re =
        5 * (star (phaseProd h0) ⬝ᵥ V.mulVec (phaseProd h0)).re := by
      rw [Finset.sum_congr rfl hval, Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
    linarith [htr_R, hsub, horb, hB_nn]
  · intro p hp1 hp2
    refine ⟨hnn_diag p, ?_⟩
    have hle : (if p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d then (V p p).re else 0) ≤
        ∑ q : Fin d × Fin d,
          if q.1 ≠ q.2 ∧ q.2.val ≠ (q.1.val + 1) % d then (V q q).re else 0 :=
      Finset.single_le_sum
        (f := fun q : Fin d × Fin d =>
          if q.1 ≠ q.2 ∧ q.2.val ≠ (q.1.val + 1) % d then (V q q).re else 0)
        (fun q _ => by split_ifs <;> [exact hnn_diag q; exact le_rfl]) (Finset.mem_univ p)
    simp only [hp1, hp2, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hle
    linarith [htr_R, hP_nn]

/-- `cyclicR d` is positive semidefinite and remains positive semidefinite under PT. -/
theorem cyclicR_posSemidef_and_pt {d : ℕ} (hd : 3 ≤ d) :
    (cyclicR d).PosSemidef ∧ (partialTranspose (cyclicR d)).PosSemidef := by
  have hd1 : 1 ≤ d := by omega
  have hB_psd : (cyclicOtherProj d).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext p q
      simp only [conjTranspose_apply, cyclicOtherProj]
      by_cases h : p = q
      · subst h; by_cases hB : p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d <;> simp [hB]
      · simp [h, Ne.symm h]
    · have hq : star v ⬝ᵥ (cyclicOtherProj d).mulVec v =
          ((∑ p : Fin d × Fin d,
            if p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d then Complex.normSq (v p) else 0 : ℝ) : ℂ) := by
        simp only [dotProduct, mulVec, Pi.star_apply, cyclicOtherProj, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p]
        · by_cases hB : p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d
          · have h1 : (if p = p ∧ p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d then (1 : ℂ) else 0) = 1 := by
              simp [hB]
            have h2 : (if p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d then Complex.normSq (v p) else 0) =
                Complex.normSq (v p) := by simp [hB]
            rw [h1, h2, one_mul, Complex.star_def, conj_mul_eq_normSq]
          · simp [hB]
        · intro q _ hq; simp [Ne.symm hq]
        · intro h; exact absurd (Finset.mem_univ p) h
      rw [hq, Complex.nonneg_iff]
      refine ⟨?_, by simp⟩
      simp only [Complex.ofReal_re]
      exact Finset.sum_nonneg fun p _ => by split_ifs <;> [exact Complex.normSq_nonneg _; exact le_rfl]
  have hB_pt : partialTranspose (cyclicOtherProj d) = cyclicOtherProj d := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [partialTranspose, cyclicOtherProj, Prod.mk.injEq]
    by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2, eq_comm]
  have hP_psd : (cyclicRPhase d).PosSemidef := by
    rw [cyclicRPhase_eq_sum_phase hd1]
    have hsum : (∑ h : Fin d → Fin 5,
        vecMulVec (phaseProd h) (star (phaseProd h))).PosSemidef :=
      posSemidef_finset_sum _ _ fun h _ => posSemidef_vecMulVec_self_star (phaseProd h)
    rw [show (5 : ℂ)⁻¹ = ((5⁻¹ : ℝ) : ℂ) by norm_num]
    exact posSemidef_ofReal_smul hsum (by norm_num : (0 : ℝ) ≤ 5⁻¹)
  have hP_pt : (partialTranspose (cyclicRPhase d)).PosSemidef := by
    have hpt_eq : partialTranspose (cyclicRPhase d) =
        ((5⁻¹ : ℝ) : ℂ) • ∑ h : Fin d → Fin 5,
          vecMulVec (fun p : Fin d × Fin d => phaseVec h p.1 * star (phaseVec h p.2))
            (star (fun p : Fin d × Fin d => phaseVec h p.1 * star (phaseVec h p.2))) := by
      rw [cyclicRPhase_eq_sum_phase hd1]
      ext ⟨i, j⟩ ⟨k, l⟩
      simp only [partialTranspose, Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply,
        Pi.star_apply, smul_eq_mul, phaseProd, star_mul, star_star]
      rw [show (5 : ℂ)⁻¹ = ((5⁻¹ : ℝ) : ℂ) by norm_num]
      congr 1
      refine Finset.sum_congr rfl fun h _ => by ring
    rw [hpt_eq]
    have hsum : (∑ h : Fin d → Fin 5,
        vecMulVec (fun p : Fin d × Fin d => phaseVec h p.1 * star (phaseVec h p.2))
          (star (fun p : Fin d × Fin d => phaseVec h p.1 * star (phaseVec h p.2)))).PosSemidef :=
      posSemidef_finset_sum _ _ fun h _ => posSemidef_vecMulVec_self_star _
    exact posSemidef_ofReal_smul hsum (by norm_num : (0 : ℝ) ≤ 5⁻¹)
  refine ⟨hP_psd.add hB_psd, ?_⟩
  have hpt_add : partialTranspose (cyclicR d) =
      partialTranspose (cyclicRPhase d) + partialTranspose (cyclicOtherProj d) := by
    ext ⟨i, j⟩ ⟨k, l⟩; simp [partialTranspose, cyclicR]
  rw [hpt_add, hB_pt]
  exact hP_pt.add hB_psd

/-- `d ≥ 3` implies `(i, j)` and `(j, i)` cannot both lie in the cyclic shift set `C`. -/
theorem not_both_cyclic_shift {d : ℕ} (hd : 3 ≤ d) (i j : Fin d)
    (h1 : j.val = (i.val + 1) % d) (h2 : i.val = (j.val + 1) % d) : False := by
  have hi := i.isLt; have hj := j.isLt
  by_cases hi1 : i.val + 1 < d <;> by_cases hj1 : j.val + 1 < d
  · rw [Nat.mod_eq_of_lt hi1] at h1; rw [Nat.mod_eq_of_lt hj1] at h2; omega
  · have hjt : j.val + 1 = d := by omega
    rw [Nat.mod_eq_of_lt hi1] at h1; rw [hjt, Nat.mod_self] at h2; omega
  · have hit : i.val + 1 = d := by omega
    rw [hit, Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt hj1] at h2; omega
  · have hit : i.val + 1 = d := by omega
    have hjt : j.val + 1 = d := by omega
    rw [hit, Nat.mod_self] at h1
    omega

/-- Strict positivity of `cyclicY d` and `partialTranspose (cyclicY d)`. -/
theorem cyclicY_posDef_and_pt {d : ℕ} (hd : 3 ≤ d) :
    (cyclicY d).PosDef ∧ (partialTranspose (cyclicY d)).PosDef := by
  have hα := cyclicAlpha_pos hd
  have hF_herm : (flipOp d).IsHermitian := by
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [conjTranspose_apply, flipOp]
    by_cases h : i = l ∧ j = k
    · simp [h]
    · have h' : ¬(k = j ∧ l = i) := fun ⟨a, b⟩ => h ⟨b.symm, a.symm⟩
      simp [h, h']
  have hC_herm : (cyclicShiftProj d).IsHermitian := by
    ext p q
    simp only [conjTranspose_apply, cyclicShiftProj]
    by_cases h : p = q
    · subst h; by_cases hC : p.2.val = (p.1.val + 1) % d <;> simp [hC]
    · simp [h, Ne.symm h]
  have hB_herm : (cyclicOtherProj d).IsHermitian := by
    ext p q
    simp only [conjTranspose_apply, cyclicOtherProj]
    by_cases h : p = q
    · subst h; by_cases hB : p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d <;> simp [hB]
    · simp [h, Ne.symm h]
  have hY_herm : (cyclicY d).IsHermitian := by
    dsimp only [cyclicY]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
      Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, conjTranspose_one, hF_herm.eq, hC_herm.eq, hB_herm.eq]
    simp
  have hY_pd : (cyclicY d).PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨hY_herm, fun v hv => ?_⟩
    have hv_pos : 0 < ∑ p : Fin d × Fin d, Complex.normSq (v p) := by
      have hne : ∃ p, v p ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      obtain ⟨p0, hp0⟩ := hne
      have h0 : 0 < Complex.normSq (v p0) := Complex.normSq_pos.mpr hp0
      have hle : Complex.normSq (v p0) ≤ ∑ p : Fin d × Fin d, Complex.normSq (v p) :=
        Finset.single_le_sum (fun p _ => Complex.normSq_nonneg _) (Finset.mem_univ p0)
      linarith
    -- Compute `⟨v, Y v⟩` cleanly via the symmetric pair sum over all `(i, j)`.
    have hcore_nn :
        0 ≤ (star v ⬝ᵥ (flipOp d + ((1 / 2 : ℝ) : ℂ) • cyclicShiftProj d +
          (2 : ℂ) • cyclicOtherProj d).mulVec v).re := by
      have hexp : (star v ⬝ᵥ (flipOp d + ((1 / 2 : ℝ) : ℂ) • cyclicShiftProj d +
            (2 : ℂ) • cyclicOtherProj d).mulVec v).re =
          (2 : ℝ)⁻¹ * ∑ i : Fin d, ∑ j : Fin d,
            (if i = j then 2 * Complex.normSq (v (i, i))
             else (if j.val = (i.val + 1) % d then (1 / 2 : ℝ) else 2) * Complex.normSq (v (i, j)) +
                  (if i.val = (j.val + 1) % d then (1 / 2 : ℝ) else 2) * Complex.normSq (v (j, i)) +
                  (star (v (i, j)) * v (j, i) + star (v (j, i)) * v (i, j)).re) := by
        have h1 : (star v ⬝ᵥ (flipOp d + ((1 / 2 : ℝ) : ℂ) • cyclicShiftProj d +
              (2 : ℂ) • cyclicOtherProj d).mulVec v) =
            ∑ i : Fin d, ∑ j : Fin d,
              (star (v (i, j)) * v (j, i) +
               ((if i = j then (0 : ℝ) else if j.val = (i.val + 1) % d then (1 / 2 : ℝ) else 2 : ℝ) : ℂ) *
                 (star (v (i, j)) * v (i, j))) := by
          simp only [dotProduct, mulVec, Pi.star_apply, Matrix.add_apply, Matrix.smul_apply,
            smul_eq_mul, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          have hpair : ∑ k : Fin d, ∑ l : Fin d,
              star (v (i, j)) *
                ((flipOp d (i, j) (k, l) + ((1 / 2 : ℝ) : ℂ) * cyclicShiftProj d (i, j) (k, l) +
                  (2 : ℂ) * cyclicOtherProj d (i, j) (k, l)) * v (k, l)) =
              star (v (i, j)) * v (j, i) +
              ((if i = j then (0 : ℝ) else if j.val = (i.val + 1) % d then (1 / 2 : ℝ) else 2 : ℝ) : ℂ) *
                (star (v (i, j)) * v (i, j)) := by
            simp only [add_mul, mul_add, Finset.sum_add_distrib]
            have hF : ∑ k : Fin d, ∑ l : Fin d, star (v (i, j)) * (flipOp d (i, j) (k, l) * v (k, l)) =
                star (v (i, j)) * v (j, i) := by
              rw [Finset.sum_eq_single j]
              · rw [Finset.sum_eq_single i]
                · simp [flipOp]
                · intro l _ hl; simp [flipOp, Ne.symm hl]
                · intro h; exact absurd (Finset.mem_univ i) h
              · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [flipOp, Ne.symm hk]
              · intro h; exact absurd (Finset.mem_univ j) h
            have hC : ∑ k : Fin d, ∑ l : Fin d,
                star (v (i, j)) * (((1 / 2 : ℝ) : ℂ) * cyclicShiftProj d (i, j) (k, l) * v (k, l)) =
                (if j.val = (i.val + 1) % d then ((1 / 2 : ℝ) : ℂ) else 0) *
                  (star (v (i, j)) * v (i, j)) := by
              rw [Finset.sum_eq_single i]
              · rw [Finset.sum_eq_single j]
                · by_cases hc : j.val = (i.val + 1) % d
                  · simp [cyclicShiftProj, hc]; ring
                  · simp [cyclicShiftProj, hc]
                · intro l _ hl; simp [cyclicShiftProj, Ne.symm hl]
                · intro h; exact absurd (Finset.mem_univ j) h
              · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [cyclicShiftProj, Ne.symm hk]
              · intro h; exact absurd (Finset.mem_univ i) h
            have hB : ∑ k : Fin d, ∑ l : Fin d,
                star (v (i, j)) * ((2 : ℂ) * cyclicOtherProj d (i, j) (k, l) * v (k, l)) =
                (if i ≠ j ∧ j.val ≠ (i.val + 1) % d then (2 : ℂ) else 0) *
                  (star (v (i, j)) * v (i, j)) := by
              rw [Finset.sum_eq_single i]
              · rw [Finset.sum_eq_single j]
                · by_cases h1 : i = j
                  · subst h1; simp [cyclicOtherProj]
                  · by_cases hc : j.val = (i.val + 1) % d
                    · simp [cyclicOtherProj, h1, hc]
                    · simp [cyclicOtherProj, h1, hc]; ring
                · intro l _ hl; simp [cyclicOtherProj, Ne.symm hl]
                · intro h; exact absurd (Finset.mem_univ j) h
              · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [cyclicOtherProj, Ne.symm hk]
              · intro h; exact absurd (Finset.mem_univ i) h
            have hne_c : i = j → j.val ≠ (i.val + 1) % d := fun hij => by
              subst hij; exact mod_succ_ne_self (by omega) i
            rw [hF, hC, hB]
            by_cases hij : i = j
            · have h0 : (if j.val = (i.val + 1) % d then ((1 / 2 : ℝ) : ℂ) else 0) = 0 := by
                simp [hne_c hij]
              rw [h0]; simp [hij]
            · by_cases hc : j.val = (i.val + 1) % d
              · simp [hij, hc]
              · simp [hij, hc]
          simpa only [Finset.mul_sum] using hpair
        rw [h1, Complex.re_sum]
        have hre2 : ∑ i : Fin d, (∑ j : Fin d,
              (star (v (i, j)) * v (j, i) +
               ((if i = j then (0 : ℝ) else if j.val = (i.val + 1) % d then (1 / 2 : ℝ) else 2 : ℝ) : ℂ) *
                 (star (v (i, j)) * v (i, j)))).re =
            ∑ i : Fin d, ∑ j : Fin d,
              ((star (v (i, j)) * v (j, i)).re +
               (if i = j then (0 : ℝ) else if j.val = (i.val + 1) % d then (1 / 2 : ℝ) else 2) *
                 Complex.normSq (v (i, j))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.add_re, Complex.star_def, conj_mul_eq_normSq, ← Complex.ofReal_mul,
            Complex.ofReal_re]
        rw [hre2]
        have hsym : ∑ i : Fin d, ∑ j : Fin d,
            ((star (v (i, j)) * v (j, i)).re +
             (if i = j then (0 : ℝ) else if j.val = (i.val + 1) % d then (1 / 2 : ℝ) else 2) *
               Complex.normSq (v (i, j))) =
            ∑ i : Fin d, ∑ j : Fin d,
            ((star (v (j, i)) * v (i, j)).re +
             (if j = i then (0 : ℝ) else if i.val = (j.val + 1) % d then (1 / 2 : ℝ) else 2) *
               Complex.normSq (v (j, i))) := Finset.sum_comm
        have havg : 2 * ∑ i : Fin d, ∑ j : Fin d,
            ((star (v (i, j)) * v (j, i)).re +
             (if i = j then (0 : ℝ) else if j.val = (i.val + 1) % d then (1 / 2 : ℝ) else 2) *
               Complex.normSq (v (i, j))) =
            ∑ i : Fin d, ∑ j : Fin d,
              (if i = j then 2 * Complex.normSq (v (i, i))
               else (if j.val = (i.val + 1) % d then (1 / 2 : ℝ) else 2) * Complex.normSq (v (i, j)) +
                    (if i.val = (j.val + 1) % d then (1 / 2 : ℝ) else 2) * Complex.normSq (v (j, i)) +
                    (star (v (i, j)) * v (j, i) + star (v (j, i)) * v (i, j)).re) := by
          calc 2 * ∑ i, ∑ j, _
              = (∑ i, ∑ j, _) + (∑ i, ∑ j, _) := two_mul _
            _ = (∑ i, ∑ j,
                  ((star (v (i, j)) * v (j, i)).re +
                   (if i = j then (0 : ℝ) else if j.val = (i.val + 1) % d then (1 / 2 : ℝ) else 2) *
                     Complex.normSq (v (i, j)))) +
                (∑ i, ∑ j,
                  ((star (v (j, i)) * v (i, j)).re +
                   (if j = i then (0 : ℝ) else if i.val = (j.val + 1) % d then (1 / 2 : ℝ) else 2) *
                     Complex.normSq (v (j, i)))) := by rw [← hsym]
            _ = _ := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                by_cases hij : i = j
                · subst hij
                  simp only [↓reduceIte, zero_mul, add_zero, Complex.star_def, conj_mul_eq_normSq,
                    Complex.ofReal_re]
                  ring
                · have hji : j ≠ i := Ne.symm hij
                  simp only [hij, hji, ↓reduceIte, Complex.add_re]
                  ring
        linarith
      rw [hexp]
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
      · simp only [hij, ↓reduceIte]
        have hcross : (star (v (i, j)) * v (j, i) + star (v (j, i)) * v (i, j)).re =
            2 * ((v (i, j)).re * (v (j, i)).re + (v (i, j)).im * (v (j, i)).im) := by
          simp; ring
        rw [hcross, Complex.normSq_apply, Complex.normSq_apply]
        by_cases hc1 : j.val = (i.val + 1) % d
        · have hc2 : i.val ≠ (j.val + 1) % d := fun h => not_both_cyclic_shift hd i j hc1 h
          have h1 : (if j.val = (i.val + 1) % d then (1 / 2 : ℝ) else 2) = 1 / 2 := by simp [hc1]
          have h2 : (if i.val = (j.val + 1) % d then (1 / 2 : ℝ) else 2) = 2 := by simp [hc2]
          rw [h1, h2]
          nlinarith [sq_nonneg ((v (i, j)).re + 2 * (v (j, i)).re),
            sq_nonneg ((v (i, j)).im + 2 * (v (j, i)).im)]
        · by_cases hc2 : i.val = (j.val + 1) % d
          · have h1 : (if j.val = (i.val + 1) % d then (1 / 2 : ℝ) else 2) = 2 := by simp [hc1]
            have h2 : (if i.val = (j.val + 1) % d then (1 / 2 : ℝ) else 2) = 1 / 2 := by simp [hc2]
            rw [h1, h2]
            nlinarith [sq_nonneg (2 * (v (i, j)).re + (v (j, i)).re),
              sq_nonneg (2 * (v (i, j)).im + (v (j, i)).im)]
          · have h1 : (if j.val = (i.val + 1) % d then (1 / 2 : ℝ) else 2) = 2 := by simp [hc1]
            have h2 : (if i.val = (j.val + 1) % d then (1 / 2 : ℝ) else 2) = 2 := by simp [hc2]
            rw [h1, h2]
            nlinarith [sq_nonneg ((v (i, j)).re + (v (j, i)).re),
              sq_nonneg ((v (i, j)).im + (v (j, i)).im)]
    have hsplit : (star v ⬝ᵥ (cyclicY d).mulVec v) =
        (star v ⬝ᵥ (flipOp d + ((1 / 2 : ℝ) : ℂ) • cyclicShiftProj d +
          (2 : ℂ) • cyclicOtherProj d).mulVec v) +
        (cyclicAlpha d : ℂ) * ((∑ p : Fin d × Fin d, Complex.normSq (v p) : ℝ) : ℂ) := by
      dsimp only [cyclicY]
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, one_mulVec,
        smul_eq_mul]
      congr 1
      rw [Complex.ofReal_sum]
      simp only [dotProduct, Pi.star_apply, Complex.star_def, conj_mul_eq_normSq]
    have him : (star v ⬝ᵥ (cyclicY d).mulVec v).im = 0 := by
      have hself : (starRingEnd ℂ) (star v ⬝ᵥ (cyclicY d).mulVec v) =
          star v ⬝ᵥ (cyclicY d).mulVec v := by
        simp only [dotProduct, mulVec, Pi.star_apply, map_sum, map_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have hh := congrFun (congrFun hY_herm.eq p) q
        simp only [conjTranspose_apply, Complex.star_def] at hh
        simp only [Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
        rw [← hh]; ring
      have h2 := congrArg Complex.im hself
      simp only [Complex.conj_im] at h2
      linarith
    rw [Complex.pos_iff]
    refine ⟨?_, him.symm⟩
    rw [hsplit, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    nlinarith
  -- Partial transpose `Y_d^Γ = |Ω⟩⟨Ω| + (1/2) I_C + 2 I_B + α I` is visibly positive definite.
  have hY_pt_pd : (partialTranspose (cyclicY d)).PosDef := by
    let omega : Fin d × Fin d → ℂ := fun p => if p.1 = p.2 then 1 else 0
    have hpt_eq : partialTranspose (cyclicY d) =
        vecMulVec omega (star omega) +
        ((1 / 2 : ℝ) : ℂ) • cyclicShiftProj d + (2 : ℂ) • cyclicOtherProj d +
        (cyclicAlpha d : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
      ext ⟨i, j⟩ ⟨k, l⟩
      simp only [partialTranspose, cyclicY, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        flipOp, cyclicShiftProj, cyclicOtherProj, Matrix.one_apply, vecMulVec_apply, Pi.star_apply,
        omega, Prod.mk.injEq]
      congr 1
      · congr 1
        · congr 1
          · by_cases h1 : i = j <;> by_cases h2 : k = l <;> simp [h1, h2, eq_comm]
          · by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2, eq_comm]
        · by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2, eq_comm]
      · by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2, eq_comm]
    rw [hpt_eq]
    have h1 : (vecMulVec omega (star omega)).PosSemidef := posSemidef_vecMulVec_self_star omega
    have h2 : (((1 / 2 : ℝ) : ℂ) • cyclicShiftProj d).PosSemidef := by
      have hC_psd : (cyclicShiftProj d).PosSemidef := by
        rw [posSemidef_iff_dotProduct_mulVec]
        refine ⟨hC_herm, fun v => ?_⟩
        have hq : star v ⬝ᵥ (cyclicShiftProj d).mulVec v =
            ((∑ p : Fin d × Fin d,
              if p.2.val = (p.1.val + 1) % d then Complex.normSq (v p) else 0 : ℝ) : ℂ) := by
          simp only [dotProduct, mulVec, Pi.star_apply, cyclicShiftProj, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single p]
          · by_cases hc : p.2.val = (p.1.val + 1) % d
            · have h1 : (if p = p ∧ p.2.val = (p.1.val + 1) % d then (1 : ℂ) else 0) = 1 := by simp [hc]
              have h2 : (if p.2.val = (p.1.val + 1) % d then Complex.normSq (v p) else 0) =
                  Complex.normSq (v p) := by simp [hc]
              rw [h1, h2, one_mul, Complex.star_def, conj_mul_eq_normSq]
            · simp [hc]
          · intro q _ hq; simp [Ne.symm hq]
          · intro h; exact absurd (Finset.mem_univ p) h
        rw [hq, Complex.nonneg_iff]
        refine ⟨?_, by simp⟩
        simp only [Complex.ofReal_re]
        exact Finset.sum_nonneg fun p _ => by split_ifs <;> [exact Complex.normSq_nonneg _; exact le_rfl]
      exact posSemidef_ofReal_smul hC_psd (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h3 : ((2 : ℂ) • cyclicOtherProj d).PosSemidef := by
      have hB_psd : (cyclicOtherProj d).PosSemidef := by
        rw [posSemidef_iff_dotProduct_mulVec]
        refine ⟨hB_herm, fun v => ?_⟩
        have hq : star v ⬝ᵥ (cyclicOtherProj d).mulVec v =
            ((∑ p : Fin d × Fin d,
              if p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d then Complex.normSq (v p) else 0 : ℝ) : ℂ) := by
          simp only [dotProduct, mulVec, Pi.star_apply, cyclicOtherProj, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single p]
          · by_cases hB : p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d
            · have h1 : (if p = p ∧ p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d then (1 : ℂ) else 0) = 1 := by
                simp [hB]
              have h2 : (if p.1 ≠ p.2 ∧ p.2.val ≠ (p.1.val + 1) % d then Complex.normSq (v p) else 0) =
                  Complex.normSq (v p) := by simp [hB]
              rw [h1, h2, one_mul, Complex.star_def, conj_mul_eq_normSq]
            · simp [hB]
          · intro q _ hq; simp [Ne.symm hq]
          · intro h; exact absurd (Finset.mem_univ p) h
        rw [hq, Complex.nonneg_iff]
        refine ⟨?_, by simp⟩
        simp only [Complex.ofReal_re]
        exact Finset.sum_nonneg fun p _ => by split_ifs <;> [exact Complex.normSq_nonneg _; exact le_rfl]
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
      exact posSemidef_ofReal_smul hB_psd (by norm_num : (0 : ℝ) ≤ 2)
    have h4 : ((cyclicAlpha d : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)).PosDef :=
      posDef_ofReal_smul Matrix.PosDef.one hα
    exact posSemidef_add_posDef ((h1.add h2).add h3) h4
  exact ⟨hY_pd, hY_pt_pd⟩

/-- Frobenius norm bound `‖Y_d‖_F^2 ≤ 16 d^2` (`PROOF_v143.md §3`). -/
theorem cyclicY_frobenius_sq_le {d : ℕ} (hd : 3 ≤ d) :
    (cyclicY d * cyclicY d).trace.re ≤ 16 * (d : ℝ) ^ 2 := by
  have hY_herm : (cyclicY d).IsHermitian := (cyclicY_posDef_and_pt hd).1.isHermitian
  have hα0 : 0 ≤ cyclicAlpha d := (cyclicAlpha_pos hd).le
  have hα1 : cyclicAlpha d ≤ 1 / 4 := cyclicAlpha_le_quarter hd
  have hsq : (cyclicY d * cyclicY d).trace.re =
      ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, Complex.normSq (cyclicY d p q) := by
    conv_lhs => rw [← hY_herm.eq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
      Complex.re_sum, Complex.star_def]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hh := congrFun (congrFun hY_herm.eq p) q
    simp only [conjTranspose_apply, Complex.star_def] at hh
    rw [← hh, RingHomCompTriple.comp_apply, RingHom.id_apply, conj_mul_eq_normSq,
      Complex.ofReal_re, Complex.normSq_conj]
  rw [hsq]
  have hrow (p : Fin d × Fin d) :
      ∑ q : Fin d × Fin d, Complex.normSq (cyclicY d p q) ≤ 16 := by
    by_cases hdiag : p.1 = p.2
    · rw [Finset.sum_eq_single p]
      · have hent : cyclicY d p p = ((1 + cyclicAlpha d : ℝ) : ℂ) := by
          have hnc : p.2.val ≠ (p.2.val + 1) % d := mod_succ_ne_self (by omega) p.2
          simp [cyclicY, flipOp, cyclicShiftProj, cyclicOtherProj, hdiag, hnc]
        rw [hent, Complex.normSq_ofReal]; nlinarith
      · intro q _ hq
        have hfl : ¬(p.1 = q.2 ∧ p.2 = q.1) := fun ⟨a, b⟩ =>
          hq (Prod.ext (by rw [← b, hdiag]) (by rw [← a, ← hdiag]))
        simp [cyclicY, flipOp, cyclicShiftProj, cyclicOtherProj, Ne.symm hq, hfl]
      · intro h; exact absurd (Finset.mem_univ p) h
    · let p' : Fin d × Fin d := (p.2, p.1)
      have hpp' : p ≠ p' := fun h => hdiag (congrArg Prod.fst h)
      have hsupp : ∑ q : Fin d × Fin d, Complex.normSq (cyclicY d p q) =
          Complex.normSq (cyclicY d p p) + Complex.normSq (cyclicY d p p') := by
        rw [← Finset.sum_subset (show ({p, p'} : Finset _) ⊆ Finset.univ from Finset.subset_univ _)]
        · rw [Finset.sum_pair hpp']
        · intro q _ hq
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          have hfl : ¬(p.1 = q.2 ∧ p.2 = q.1) := fun ⟨a, b⟩ =>
            hq.2 (Prod.ext b.symm a.symm)
          simp [cyclicY, flipOp, cyclicShiftProj, cyclicOtherProj, Ne.symm hq.1, hfl]
      rw [hsupp]
      have h1 : Complex.normSq (cyclicY d p p') = 1 := by
        have hent : cyclicY d p p' = 1 := by
          simp [cyclicY, flipOp, cyclicShiftProj, cyclicOtherProj, p', hpp']
        rw [hent, Complex.normSq_one]
      have h2 : Complex.normSq (cyclicY d p p) ≤ 9 := by
        by_cases hc : p.2.val = (p.1.val + 1) % d
        · have hent : cyclicY d p p = ((1 / 2 + cyclicAlpha d : ℝ) : ℂ) := by
            simp [cyclicY, flipOp, cyclicShiftProj, cyclicOtherProj, hdiag, hc]
          rw [hent, Complex.normSq_ofReal]; nlinarith
        · have hent : cyclicY d p p = ((2 + cyclicAlpha d : ℝ) : ℂ) := by
            simp [cyclicY, flipOp, cyclicShiftProj, cyclicOtherProj, hdiag, hc]
          rw [hent, Complex.normSq_ofReal]; nlinarith
      linarith
  calc ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, Complex.normSq (cyclicY d p q)
      ≤ ∑ _p : Fin d × Fin d, (16 : ℝ) := Finset.sum_le_sum fun p _ => hrow p
    _ = 16 * (d : ℝ) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]; ring

/-- Unnormalized `S_d` and normalized `ρ_d = cyclicObstructionState d` are strictly PPT density matrices. -/
theorem cyclicState_strict_ppt {d : ℕ} (hd : 3 ≤ d) :
    (cyclicObstructionUnnorm d).PosDef ∧
    (partialTranspose (cyclicObstructionUnnorm d)).PosDef ∧
    0 < (cyclicObstructionUnnorm d).trace.re ∧
    (cyclicObstructionUnnorm d).trace.im = 0 ∧
    IsDensityMatrix (cyclicObstructionState d) ∧
    (cyclicObstructionState d).PosDef ∧
    (partialTranspose (cyclicObstructionState d)).PosDef := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hwt_pos : (0 : ℝ) < ((d : ℝ) ^ (40 * d))⁻¹ := by positivity
  obtain ⟨hR_psd, hR_pt⟩ := cyclicR_posSemidef_and_pt hd
  obtain ⟨hY_pd, hY_pt⟩ := cyclicY_posDef_and_pt hd
  have hS_pd : (cyclicObstructionUnnorm d).PosDef := by
    rw [cyclicObstructionUnnorm_eq]
    exact posSemidef_add_posDef hR_psd (posDef_ofReal_smul hY_pd hwt_pos)
  have hS_pt : (partialTranspose (cyclicObstructionUnnorm d)).PosDef := by
    have hpt : partialTranspose (cyclicObstructionUnnorm d) =
        partialTranspose (cyclicR d) +
        (((((d : ℝ) ^ (40 * d))⁻¹ : ℝ) : ℂ)) • partialTranspose (cyclicY d) := by
      rw [cyclicObstructionUnnorm_eq]
      ext ⟨i, j⟩ ⟨k, l⟩; simp [partialTranspose]
    rw [hpt]
    exact posSemidef_add_posDef hR_pt (posDef_ofReal_smul hY_pt hwt_pos)
  have htr_pos : 0 < (cyclicObstructionUnnorm d).trace.re := by
    have hdiag_pos (p : Fin d × Fin d) : 0 < (cyclicObstructionUnnorm d p p).re := by
      let e : Fin d × Fin d → ℂ := fun q => if q = p then 1 else 0
      have he : e ≠ 0 := fun h => by
        have := congrFun h p; simp [e] at this
      have hq := hS_pd.dotProduct_mulVec_pos he
      have heq : star e ⬝ᵥ (cyclicObstructionUnnorm d).mulVec e = cyclicObstructionUnnorm d p p := by
        simp only [dotProduct, mulVec, Pi.star_apply, e]
        rw [Finset.sum_eq_single p]
        · simp only [↓reduceIte, star_one, one_mul]
          rw [Finset.sum_eq_single p]
          · simp
          · intro q _ hq; simp [hq]
          · intro h; exact absurd (Finset.mem_univ p) h
        · intro q _ hq; simp [hq]
        · intro h; exact absurd (Finset.mem_univ p) h
      rw [heq, Complex.pos_iff] at hq
      exact hq.1
    rw [Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply]
    have h0 : 0 < (cyclicObstructionUnnorm d (⟨0, by omega⟩, ⟨0, by omega⟩)
        (⟨0, by omega⟩, ⟨0, by omega⟩)).re := hdiag_pos _
    have hle : (cyclicObstructionUnnorm d (⟨0, by omega⟩, ⟨0, by omega⟩)
        (⟨0, by omega⟩, ⟨0, by omega⟩)).re ≤
        ∑ p : Fin d × Fin d, (cyclicObstructionUnnorm d p p).re :=
      Finset.single_le_sum (fun p _ => (hdiag_pos p).le) (Finset.mem_univ _)
    linarith
  have htr_im : (cyclicObstructionUnnorm d).trace.im = 0 :=
    (Complex.nonneg_iff.mp hS_pd.posSemidef.trace_nonneg).2.symm
  have htr_real : (cyclicObstructionUnnorm d).trace = ((cyclicObstructionUnnorm d).trace.re : ℂ) :=
    Complex.ext rfl htr_im
  have htr_ne : (cyclicObstructionUnnorm d).trace ≠ 0 := by
    rw [htr_real]; exact Complex.ofReal_ne_zero.mpr htr_pos.ne'
  have hinv_eq : (cyclicObstructionUnnorm d).trace⁻¹ =
      (((cyclicObstructionUnnorm d).trace.re⁻¹ : ℝ) : ℂ) := by
    conv_lhs => rw [htr_real]
    rw [Complex.ofReal_inv]
  have hrho_pd : (cyclicObstructionState d).PosDef := by
    dsimp only [cyclicObstructionState]
    rw [hinv_eq]
    exact posDef_ofReal_smul hS_pd (inv_pos.mpr htr_pos)
  have hrho_pt : (partialTranspose (cyclicObstructionState d)).PosDef := by
    have hpt : partialTranspose (cyclicObstructionState d) =
        (((cyclicObstructionUnnorm d).trace.re⁻¹ : ℝ) : ℂ) •
          partialTranspose (cyclicObstructionUnnorm d) := by
      dsimp only [cyclicObstructionState]
      rw [hinv_eq]
      ext ⟨i, j⟩ ⟨k, l⟩; simp [partialTranspose]
    rw [hpt]
    exact posDef_ofReal_smul hS_pt (inv_pos.mpr htr_pos)
  have hrho_dm : IsDensityMatrix (cyclicObstructionState d) := by
    refine ⟨hrho_pd.posSemidef, ?_⟩
    dsimp only [cyclicObstructionState]
    rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr_ne]
  exact ⟨hS_pd, hS_pt, htr_pos, htr_im, hrho_dm, hrho_pd, hrho_pt⟩

/-! ## Section 3: Tanahashi–Tomiyama Cyclic Inequality and Detection -/

/-- Equal-weight AM–GM from `log x + 1 ≤ x`: if `∀ a ∈ S, 0 < f a` and `∏ a ∈ S, f a = 1`,
then `S.card ≤ ∑ a ∈ S, f a`. -/
private theorem card_le_sum_of_prod_eq_one {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf_pos : ∀ a ∈ S, 0 < f a) (hprod : ∏ a ∈ S, f a = 1) :
    (S.card : ℝ) ≤ ∑ a ∈ S, f a := by
  have h1 : ∀ a ∈ S, Real.log (f a) + 1 ≤ f a := fun a ha => by
    have hle := Real.add_one_le_exp (Real.log (f a))
    rwa [Real.exp_log (hf_pos a ha)] at hle
  have hsum := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hlog : ∑ a ∈ S, Real.log (f a) = 0 := by
    rw [← Real.log_prod (fun a ha => (hf_pos a ha).ne'), hprod, Real.log_one]
  linarith

/-- Product expansion `∏ i, (u + r i) = ∑ k ∈ range (d + 1), u^(d - k) * e_k(r)`. -/
private theorem prod_add_eq_sum_esymm {d : ℕ} (u : ℝ) (r : Fin d → ℝ) :
    ∏ i : Fin d, (u + r i) =
    ∑ k ∈ Finset.range (d + 1),
      u ^ (d - k) * ∑ A ∈ Finset.univ.powersetCard k, ∏ i ∈ A, r i := by
  rw [Finset.prod_add]
  have hpart :
      (∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
        (∏ _i ∈ (Finset.univ : Finset (Fin d)) \ S, u) * ∏ i ∈ S, r i) =
      ∑ k ∈ Finset.range (d + 1),
        ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
          u ^ (d - k) * ∏ i ∈ A, r i := by
    symm
    have hcard_eq :
        (∑ k ∈ Finset.range (d + 1),
          ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard k, u ^ (d - k) * ∏ i ∈ A, r i) =
        ∑ k ∈ Finset.range (d + 1),
          ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard k, u ^ (d - A.card) * ∏ i ∈ A, r i :=
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun A hA => by
        rw [(Finset.mem_powersetCard.mp hA).2]
    rw [hcard_eq, ← Finset.sum_biUnion]
    · have hunion : (Finset.range (d + 1)).biUnion
          (fun k => (Finset.univ : Finset (Fin d)).powersetCard k) =
          (Finset.univ : Finset (Fin d)).powerset := by
        ext A
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
          Finset.mem_powerset]
        constructor
        · rintro ⟨_, _, hsub, _⟩; exact hsub
        · intro hsub
          refine ⟨A.card, ?_, hsub, rfl⟩
          have := Finset.card_le_card hsub
          simp only [Finset.card_univ, Fintype.card_fin] at this
          omega
      rw [hunion]
      refine Finset.sum_congr rfl fun A _ => ?_
      have hcard : ((Finset.univ : Finset (Fin d)) \ A).card = d - A.card := by
        rw [Finset.card_sdiff, Finset.inter_univ]; simp
      rw [Finset.prod_const, hcard]
    · intro k1 _ k2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro A h1 h2
      rw [Finset.mem_powersetCard] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hflip :
      (∑ t ∈ (Finset.univ : Finset (Fin d)).powerset,
        (∏ _i ∈ t, u) * ∏ i ∈ (Finset.univ : Finset (Fin d)) \ t, r i) =
      ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset,
        (∏ _i ∈ (Finset.univ : Finset (Fin d)) \ S, u) * ∏ i ∈ S, r i := by
    refine Finset.sum_bij (fun t _ => (Finset.univ : Finset (Fin d)) \ t)
      (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
      (fun t1 _ t2 _ h => by
        have h1 := congrArg (fun X => (Finset.univ : Finset (Fin d)) \ X) h
        simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using h1)
      (fun S _ => ⟨Finset.univ \ S, Finset.mem_powerset.mpr (Finset.subset_univ _),
        by simp [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]⟩)
      (fun t _ => by simp [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)])
  rw [hflip, hpart]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]

/-- Deleted-factor sum expansion:
`∑ j, ∏ i ∈ univ.erase j, (u + r i) = ∑ k ∈ range d, (d - k) * u^(d - 1 - k) * e_k(r)`. -/
private theorem sum_prod_erase_eq_sum_esymm {d : ℕ} (hd : 1 ≤ d) (u : ℝ) (r : Fin d → ℝ) :
    ∑ j : Fin d, ∏ i ∈ (Finset.univ : Finset (Fin d)).erase j, (u + r i) =
    ∑ k ∈ Finset.range d,
      ((d - k : ℕ) : ℝ) * u ^ (d - 1 - k) *
        ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard k, ∏ i ∈ A, r i := by
  have hsingle (j : Fin d) :
      ∏ i ∈ (Finset.univ : Finset (Fin d)).erase j, (u + r i) =
      ∑ A ∈ ((Finset.univ : Finset (Fin d)).erase j).powerset,
        u ^ (d - 1 - A.card) * ∏ i ∈ A, r i := by
    rw [Finset.prod_add]
    refine Finset.sum_bij (fun t _ => (Finset.univ.erase j) \ t)
      (fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
      (fun t1 ht1 t2 ht2 h => by
        have h1 := congrArg (fun X => (Finset.univ.erase j) \ X) h
        simpa [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht1),
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp ht2)] using h1)
      (fun A hA => ⟨(Finset.univ.erase j) \ A, Finset.mem_powerset.mpr Finset.sdiff_subset,
        by simp [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hA)]⟩)
      (fun t ht => by
        have hsub : t ⊆ Finset.univ.erase j := Finset.mem_powerset.mp ht
        rw [Finset.prod_const]
        have hcard : t.card = d - 1 - ((Finset.univ.erase j) \ t).card := by
          have hc1 : ((Finset.univ.erase j) \ t).card = (Finset.univ.erase j).card - t.card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
          have hc2 : (Finset.univ.erase j).card = d - 1 := by simp
          have hc3 := Finset.card_le_card hsub
          omega
        rw [hcard])
  simp_rw [hsingle]
  -- Swap `j` and `A`: each `A ⊆ univ` with `A.card < d` appears for all `j ∉ A` (`d - A.card` times).
  have hswap :
      (∑ j : Fin d, ∑ A ∈ ((Finset.univ : Finset (Fin d)).erase j).powerset,
        u ^ (d - 1 - A.card) * ∏ i ∈ A, r i) =
      ∑ A ∈ (Finset.univ : Finset (Fin d)).powerset,
        ((d - A.card : ℕ) : ℝ) * (u ^ (d - 1 - A.card) * ∏ i ∈ A, r i) := by
    have hrewrite (j : Fin d) :
        (∑ A ∈ ((Finset.univ : Finset (Fin d)).erase j).powerset,
          u ^ (d - 1 - A.card) * ∏ i ∈ A, r i) =
        ∑ A ∈ (Finset.univ : Finset (Fin d)).powerset,
          if j ∉ A then u ^ (d - 1 - A.card) * ∏ i ∈ A, r i else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext A
      simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_univ, true_and]
      constructor
      · intro hsub hjA; exact (Finset.mem_erase.mp (hsub hjA)).1 rfl
      · intro hjA x hx; exact Finset.mem_erase.mpr ⟨fun h => hjA (h ▸ hx), Finset.mem_univ x⟩
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    have hfilt : (Finset.univ.filter fun j : Fin d => j ∉ A) = Finset.univ \ A := by
      ext j; simp
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ]
    simp
  rw [hswap]
  have hpart :
      (∑ A ∈ (Finset.univ : Finset (Fin d)).powerset,
        ((d - A.card : ℕ) : ℝ) * (u ^ (d - 1 - A.card) * ∏ i ∈ A, r i)) =
      ∑ k ∈ Finset.range (d + 1),
        ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
          ((d - k : ℕ) : ℝ) * (u ^ (d - 1 - k) * ∏ i ∈ A, r i) := by
    symm
    have hcard_eq :
        (∑ k ∈ Finset.range (d + 1),
          ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
            ((d - k : ℕ) : ℝ) * (u ^ (d - 1 - k) * ∏ i ∈ A, r i)) =
        ∑ k ∈ Finset.range (d + 1),
          ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
            ((d - A.card : ℕ) : ℝ) * (u ^ (d - 1 - A.card) * ∏ i ∈ A, r i) :=
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun A hA => by
        rw [(Finset.mem_powersetCard.mp hA).2]
    rw [hcard_eq, ← Finset.sum_biUnion]
    · have hunion : (Finset.range (d + 1)).biUnion
          (fun k => (Finset.univ : Finset (Fin d)).powersetCard k) =
          (Finset.univ : Finset (Fin d)).powerset := by
        ext A
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
          Finset.mem_powerset]
        constructor
        · rintro ⟨_, _, hsub, _⟩; exact hsub
        · intro hsub
          refine ⟨A.card, ?_, hsub, rfl⟩
          have := Finset.card_le_card hsub
          simp only [Finset.card_univ, Fintype.card_fin] at this
          omega
      rw [hunion]
    · intro k1 _ k2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro A h1 h2
      rw [Finset.mem_powersetCard] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hpart, Finset.sum_range_succ]
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => by ring

/-- AM–GM lower bound on elementary symmetric polynomials: if `∀ i, 0 < r i` and `∏ i, r i = 1`,
then `e_k(r) ≥ C(d, k)` for every `k ≤ d`. -/
private theorem esymm_ge_choose {d : ℕ} (r : Fin d → ℝ)
    (hr_pos : ∀ i : Fin d, 0 < r i) (hprod : ∏ i : Fin d, r i = 1) (k : ℕ) (hk : k ≤ d) :
    ((Nat.choose d k : ℕ) : ℝ) ≤
      ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard k, ∏ i ∈ A, r i := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hcard : ((Finset.univ : Finset (Fin d)).powersetCard k).card = Nat.choose d k := by
    simp
  rw [← hcard]
  refine card_le_sum_of_prod_eq_one _ (fun A => ∏ i ∈ A, r i)
    (fun A _ => Finset.prod_pos fun i _ => hr_pos i) ?_
  -- Double-count the multiplicity of each `r i` across all `k`-subsets of `Fin d`.
  have hmult :
      (∏ A ∈ (Finset.univ : Finset (Fin d)).powersetCard k, ∏ i ∈ A, r i) =
      ∏ i : Fin d, (r i) ^ (Nat.choose (d - 1) (k - 1)) := by
    have hite (A : Finset (Fin d)) :
        ∏ i ∈ A, r i = ∏ i : Fin d, if i ∈ A then r i else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      refine Finset.prod_congr ?_ (fun _ _ => rfl)
      ext i; simp
    simp_rw [hite]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    congr 1
    have hbij : ((Finset.univ : Finset (Fin d)).powersetCard k).filter (fun A => i ∈ A) =
        (((Finset.univ : Finset (Fin d)).erase i).powersetCard (k - 1)).image (insert i) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · rintro ⟨⟨_, hAc⟩, hiA⟩
        refine ⟨A.erase i, ⟨?_, ?_⟩, Finset.insert_erase hiA⟩
        · intro x hx; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
        · rw [Finset.card_erase_of_mem hiA, hAc]
      · rintro ⟨B, ⟨hBsub, hBc⟩, rfl⟩
        have hiB : i ∉ B := fun h => (Finset.mem_erase.mp (hBsub h)).1 rfl
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self i B⟩
        rw [Finset.card_insert_of_notMem hiB, hBc]; omega
    rw [hbij, Finset.card_image_of_injOn]
    · simp
    · intro B1 hB1 B2 hB2 heq
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hB1 hB2
      have hi1 : i ∉ B1 := fun h => (Finset.mem_erase.mp (hB1.1 h)).1 rfl
      have hi2 : i ∉ B2 := fun h => (Finset.mem_erase.mp (hB2.1 h)).1 rfl
      have h1 := congrArg (fun S => S.erase i) heq
      simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using h1
  rw [hmult, Finset.prod_pow, hprod, one_pow]

/-- Tanahashi–Tomiyama cyclic inequality: for `d ≥ 3` and positive `r : Fin d → ℝ` with `∏ r = 1`,
`∑ i, 1 / ((d - 1) + r i) ≤ 1`. -/
theorem tanahashi_cyclic_ineq {d : ℕ} (hd : 3 ≤ d) (r : Fin d → ℝ)
    (hr_pos : ∀ i : Fin d, 0 < r i) (hprod : ∏ i : Fin d, r i = 1) :
    ∑ i : Fin d, (1 : ℝ) / (((d : ℝ) - 1) + r i) ≤ 1 := by
  let u : ℝ := (d : ℝ) - 1
  have hu_pos : 0 < u := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp only [u]; linarith
  have hden_pos (i : Fin d) : 0 < u + r i := by linarith [hr_pos i]
  have hP_pos : 0 < ∏ i : Fin d, (u + r i) := Finset.prod_pos fun i _ => hden_pos i
  -- Multiply by `∏ i, (u + r i) > 0` and prove the numerator identity `N(r) ≥ N(1) = 0`.
  have hnum (s : Fin d → ℝ) (hs_prod : ∏ i : Fin d, s i = 1) :
      (∏ i : Fin d, (u + s i)) - ∑ j : Fin d, ∏ i ∈ (Finset.univ : Finset (Fin d)).erase j, (u + s i) =
      -(u ^ (d - 1)) +
        (∑ k ∈ Finset.range (d - 1),
          ((k : ℝ) * u ^ (d - 2 - k)) *
            ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard (k + 1), ∏ i ∈ A, s i) +
        1 := by
    have hsplit_range (f : ℕ → ℝ) :
        ∑ k ∈ Finset.range d, f k = f 0 + ∑ k ∈ Finset.range (d - 1), f (k + 1) := by
      have hd_succ : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd_succ]
      rw [Finset.sum_range_succ', add_comm]
    rw [prod_add_eq_sum_esymm u s, sum_prod_erase_eq_sum_esymm (by omega : 1 ≤ d) u s,
      Finset.sum_range_succ, hsplit_range, hsplit_range]
    have h0 : Finset.powersetCard 0 (Finset.univ : Finset (Fin d)) = {∅} := by simp
    have hd_card : Finset.powersetCard d (Finset.univ : Finset (Fin d)) = {Finset.univ} := by
      ext A; simp only [Finset.mem_powersetCard, Finset.mem_singleton, Finset.subset_univ, true_and]
      have hcard := Finset.card_eq_iff_eq_univ A
      simpa [Fintype.card_fin] using hcard
    simp only [h0, hd_card, Finset.sum_singleton, Finset.prod_empty, Nat.sub_self, pow_zero,
      Nat.sub_zero, mul_one, hs_prod]
    have hsub :
        (∑ x ∈ Finset.range (d - 1),
          u ^ (d - (x + 1)) * ∑ A ∈ Finset.univ.powersetCard (x + 1), ∏ i ∈ A, s i) -
        (∑ x ∈ Finset.range (d - 1),
          ((d - (x + 1) : ℕ) : ℝ) * u ^ (d - 1 - (x + 1)) *
            ∑ A ∈ Finset.univ.powersetCard (x + 1), ∏ i ∈ A, s i) =
        ∑ k ∈ Finset.range (d - 1),
          ((k : ℝ) * u ^ (d - 2 - k)) *
            ∑ A ∈ Finset.univ.powersetCard (k + 1), ∏ i ∈ A, s i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hpow : u ^ (d - (k + 1)) = u * u ^ (d - 2 - k) := by
        have : d - (k + 1) = (d - 2 - k) + 1 := by omega
        rw [this, pow_succ']
      have hpow2 : d - 1 - (k + 1) = d - 2 - k := by omega
      have hcast : ((d - (k + 1) : ℕ) : ℝ) = (d : ℝ) - ((k : ℝ) + 1) := by
        rw [Nat.cast_sub (by omega : k + 1 ≤ d), Nat.cast_add, Nat.cast_one]
      rw [hpow, hpow2, hcast]
      dsimp only [u]; ring
    have hlead : u ^ d - (d : ℝ) * u ^ (d - 1) = -(u ^ (d - 1)) := by
      have hpow : u ^ d = u * u ^ (d - 1) := by
        have : d = (d - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [pow_succ']
      rw [hpow]; dsimp only [u]; ring
    linarith [hsub, hlead]
  -- Wait: rewrite `range d` as `range ((d-1)+1)` BEFORE `Finset.sum_range_succ'` above — done cleanly below!
  have hN_ge : 0 ≤ (∏ i : Fin d, (u + r i)) -
      ∑ j : Fin d, ∏ i ∈ (Finset.univ : Finset (Fin d)).erase j, (u + r i) := by
    have hN1 : (∏ i : Fin d, (u + (1 : ℝ))) -
        ∑ j : Fin d, ∏ i ∈ (Finset.univ : Finset (Fin d)).erase j, (u + (1 : ℝ)) = 0 := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem,
        Finset.mem_univ, Finset.sum_const, nsmul_eq_mul]
      have hpow : (u + 1) ^ d = (u + 1) * (u + 1) ^ (d - 1) := by
        have : d = (d - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [pow_succ']
      rw [hpow]; dsimp only [u]; ring
    have hN_r := hnum r hprod
    have hN_one := hnum (fun _ => 1) (by simp)
    rw [hN1] at hN_one
    have hsum_le :
        (∑ k ∈ Finset.range (d - 1),
          ((k : ℝ) * u ^ (d - 2 - k)) *
            ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard (k + 1), ∏ _i ∈ A, (1 : ℝ)) ≤
        ∑ k ∈ Finset.range (d - 1),
          ((k : ℝ) * u ^ (d - 2 - k)) *
            ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard (k + 1), ∏ i ∈ A, r i := by
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : (∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard (k + 1),
          ∏ _i ∈ A, (1 : ℝ)) = ((Nat.choose d (k + 1) : ℕ) : ℝ) := by
        simp
      rw [h1]
      exact esymm_ge_choose r hr_pos hprod (k + 1) (by omega)
    linarith
  have hmul_eq : (∑ j : Fin d, (1 : ℝ) / (u + r j)) * (∏ i : Fin d, (u + r i)) =
      ∑ j : Fin d, ∏ i ∈ (Finset.univ : Finset (Fin d)).erase j, (u + r i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), one_div,
      ← mul_assoc, inv_mul_cancel₀ (hden_pos j).ne', one_mul]
  nlinarith

/-- Product-positivity of `cyclicTanahashiWitness d` for all `d ≥ 3` (`PROOF_v143.md §2`). -/
theorem cyclicTanahashiWitness_bp {d : ℕ} (hd : 3 ≤ d) :
    IsProductPositive (cyclicTanahashiWitness d) := by
  have hT_herm : (cyclicTanahashiWitness d).IsHermitian := by
    have hD : (cyclicDiagProj d).IsHermitian := by
      ext p q; simp only [conjTranspose_apply, cyclicDiagProj]
      by_cases h : p = q
      · subst h; by_cases h1 : p.1 = p.2 <;> simp [h1]
      · simp [h, Ne.symm h]
    have hC : (cyclicShiftProj d).IsHermitian := by
      ext p q; simp only [conjTranspose_apply, cyclicShiftProj]
      by_cases h : p = q
      · subst h; by_cases h1 : p.2.val = (p.1.val + 1) % d <;> simp [h1]
      · simp [h, Ne.symm h]
    have hF : (flipOp d).IsHermitian := by
      ext ⟨i, j⟩ ⟨k, l⟩; simp only [conjTranspose_apply, flipOp]
      by_cases h : i = l ∧ j = k
      · simp [h]
      · have h' : ¬(k = j ∧ l = i) := fun ⟨a, b⟩ => h ⟨b.symm, a.symm⟩
        simp [h, h']
    dsimp only [cyclicTanahashiWitness]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, hD.eq, hC.eq, hF.eq]
    simp
  -- Reduce to `partialTranspose (cyclicTanahashiWitness d)` via `partialTranspose_bp`.
  have hpt_inv : partialTranspose (partialTranspose (cyclicTanahashiWitness d)) =
      cyclicTanahashiWitness d := by
    ext ⟨i, j⟩ ⟨k, l⟩; simp [partialTranspose]
  rw [← hpt_inv]
  refine ConeDuality.partialTranspose_bp ⟨ConeDuality.partialTranspose_isHermitian hT_herm, fun a b => ?_⟩
  let x : Fin d → ℝ := fun i => Complex.normSq (a i)
  let y : Fin d → ℝ := fun j => Complex.normSq (b j)
  have hx_nn (i : Fin d) : 0 ≤ x i := Complex.normSq_nonneg _
  have hy_nn (j : Fin d) : 0 ≤ y j := Complex.normSq_nonneg _
  let prev (i : Fin d) : Fin d := ⟨(i.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩
  let next (i : Fin d) : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
  have hnext_prev (i : Fin d) : next (prev i) = i := by
    apply Fin.ext; dsimp [next, prev]; have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d),
        show d - 1 + 1 = d by omega, Nat.mod_self]
    · rw [show i.val + d - 1 = (i.val - 1) + d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.val - 1 < d),
        show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
  have hprev_next (i : Fin d) : prev (next i) = i := by
    apply Fin.ext; dsimp [next, prev]; have hi := i.isLt
    by_cases hlt : i.val + 1 < d
    · rw [Nat.mod_eq_of_lt hlt, show i.val + 1 + d - 1 = i.val + d by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have htop : i.val + 1 = d := by omega
      rw [htop, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d)]; omega
  have hquad :
      (star (fun p : Fin d × Fin d => a p.1 * b p.2) ⬝ᵥ
        (partialTranspose (cyclicTanahashiWitness d)).mulVec (fun p => a p.1 * b p.2)).re =
      (∑ i : Fin d, (((d : ℝ) - 1) * x i + x (prev i)) * y i) -
        Complex.normSq (∑ i : Fin d, a i * b i) := by
    have hD_eval :
        (star (fun p : Fin d × Fin d => a p.1 * b p.2) ⬝ᵥ
          (partialTranspose (cyclicDiagProj d)).mulVec (fun p => a p.1 * b p.2)).re =
        ∑ i : Fin d, x i * y i := by
      simp only [dotProduct, mulVec, Pi.star_apply, partialTranspose, cyclicDiagProj,
        Fintype.sum_prod_type, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp only [and_self, ↓reduceIte, one_mul, star_mul]
            have h1 : star (b i) * star (a i) * (a i * b i) =
                ((x i * y i : ℝ) : ℂ) := by
              dsimp only [x, y]
              rw [Complex.ofReal_mul, ← conj_mul_eq_normSq, ← conj_mul_eq_normSq]
              simp only [Complex.star_def]; ring
            rw [h1, Complex.ofReal_re]
          · intro l _ hl; simp [Ne.symm hl]
          · intro h; exact absurd (Finset.mem_univ i) h
        · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro j _ hj
        have : (∑ k : Fin d, ∑ l : Fin d,
            (if (i, l) = (k, j) ∧ i = l then (1 : ℂ) else 0) * (a k * b l)) = 0 :=
          Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
            by_cases h : (i, l) = (k, j) ∧ i = l
            · exact absurd (h.2.trans (congrArg Prod.snd h.1)) (Ne.symm hj)
            · rw [ite_eq_right_iff.mpr fun h' => absurd h' h, zero_mul]
        rw [this, mul_zero, Complex.zero_re]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hC_eval :
        (star (fun p : Fin d × Fin d => a p.1 * b p.2) ⬝ᵥ
          (partialTranspose (cyclicShiftProj d)).mulVec (fun p => a p.1 * b p.2)).re =
        ∑ i : Fin d, x (prev i) * y i := by
      have h1 :
          (star (fun p : Fin d × Fin d => a p.1 * b p.2) ⬝ᵥ
            (partialTranspose (cyclicShiftProj d)).mulVec (fun p => a p.1 * b p.2)).re =
          ∑ i : Fin d, x i * y (next i) := by
        simp only [dotProduct, mulVec, Pi.star_apply, partialTranspose, cyclicShiftProj,
          Fintype.sum_prod_type, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single (next i)]
        · rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single (next i)]
            · simp only [and_self, next, ↓reduceIte, one_mul, star_mul]
              have h2 : star (b (next i)) * star (a i) * (a i * b (next i)) =
                  ((x i * y (next i) : ℝ) : ℂ) := by
                dsimp only [x, y]
                rw [Complex.ofReal_mul, ← conj_mul_eq_normSq, ← conj_mul_eq_normSq]
                simp only [Complex.star_def]; ring
              change (star (b (next i)) * star (a i) * (a i * b (next i))).re = x i * y (next i)
              rw [h2, Complex.ofReal_re]
            · intro l _ hl; simp [hl]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ i) h
        · intro j _ hj
          have : (∑ k : Fin d, ∑ l : Fin d,
              (if (i, l) = (k, j) ∧ l.val = (i.val + 1) % d then (1 : ℂ) else 0) * (a k * b l)) = 0 :=
            Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
              by_cases h : (i, l) = (k, j) ∧ l.val = (i.val + 1) % d
              · have hl : l = j := congrArg Prod.snd h.1
                exact absurd (Fin.ext (hl ▸ h.2)) hj
              · rw [ite_eq_right_iff.mpr fun h' => absurd h' h, zero_mul]
          rw [this, mul_zero, Complex.zero_re]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1]
      refine Finset.sum_bij (fun i _ => next i) (fun _ _ => Finset.mem_univ _)
        (fun i1 _ i2 _ h => by have := congrArg prev h; rwa [hprev_next, hprev_next] at this)
        (fun j _ => ⟨prev j, Finset.mem_univ _, hnext_prev j⟩)
        (fun i _ => by rw [hprev_next])
    have hF_eval :
        (star (fun p : Fin d × Fin d => a p.1 * b p.2) ⬝ᵥ
          (partialTranspose (flipOp d)).mulVec (fun p => a p.1 * b p.2)).re =
        Complex.normSq (∑ i : Fin d, a i * b i) := by
      have heq : (star (fun p : Fin d × Fin d => a p.1 * b p.2) ⬝ᵥ
          (partialTranspose (flipOp d)).mulVec (fun p => a p.1 * b p.2)) =
          star (∑ i : Fin d, a i * b i) * (∑ i : Fin d, a i * b i) := by
        simp only [dotProduct, mulVec, Pi.star_apply, partialTranspose, flipOp,
          Fintype.sum_prod_type, star_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single k]
          · simp
          · intro l _ hl; simp [hl]
          · intro h; exact absurd (Finset.mem_univ k) h
        · intro j _ hj
          have h0 : ∑ k : Fin d, ∑ l : Fin d,
              (if i = j ∧ l = k then (1 : ℂ) else 0) * (a k * b l) = 0 :=
            Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by simp [Ne.symm hj]
          rw [h0, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [heq, Complex.star_def, conj_mul_eq_normSq, Complex.ofReal_re]
    have hpt_lin : partialTranspose (cyclicTanahashiWitness d) =
        (((d : ℝ) - 1 : ℝ) : ℂ) • partialTranspose (cyclicDiagProj d) +
        partialTranspose (cyclicShiftProj d) - partialTranspose (flipOp d) := by
      ext ⟨i, j⟩ ⟨k, l⟩; simp [partialTranspose, cyclicTanahashiWitness]
    rw [hpt_lin, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, hD_eval, hC_eval, hF_eval]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hquad]
  -- Bound `Complex.normSq (∑ i, a i * b i) ≤ (∑ i, √(x i * y i))^2`.
  have htri : Complex.normSq (∑ i : Fin d, a i * b i) ≤
      (∑ i : Fin d, Real.sqrt (x i * y i)) ^ 2 := by
    have hnorm : ‖∑ i : Fin d, a i * b i‖ ≤ ∑ i : Fin d, Real.sqrt (x i * y i) := by
      calc ‖∑ i : Fin d, a i * b i‖
          ≤ ∑ i : Fin d, ‖a i * b i‖ := norm_sum_le _ _
        _ = ∑ i : Fin d, Real.sqrt (x i * y i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_mul, Complex.norm_def, Complex.norm_def, ← Real.sqrt_mul (hx_nn i)]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rwa [Complex.sq_norm] at hsq
  -- Now prove `(∑ i, √(x i * y i))^2 ≤ ∑ i, ((d - 1) x i + x (prev i)) y i`.
  suffices hmain : (∑ i : Fin d, Real.sqrt (x i * y i)) ^ 2 ≤
      ∑ i : Fin d, (((d : ℝ) - 1) * x i + x (prev i)) * y i by linarith
  by_cases hzero : ∃ k : Fin d, x k = 0
  · obtain ⟨k0, hk0⟩ := hzero
    have hdrop : ∑ i : Fin d, Real.sqrt (x i * y i) =
        ∑ i ∈ (Finset.univ : Finset (Fin d)).erase k0, Real.sqrt (x i * y i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0), hk0, zero_mul, Real.sqrt_zero, zero_add]
    rw [hdrop]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq ((Finset.univ : Finset (Fin d)).erase k0)
      (fun _ => (1 : ℝ)) (fun i => Real.sqrt (x i * y i))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k0),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
    have hsq_eq : ∑ i ∈ (Finset.univ : Finset (Fin d)).erase k0, (Real.sqrt (x i * y i)) ^ 2 =
        ∑ i : Fin d, x i * y i := by
      rw [← Finset.add_sum_erase _ (fun i => x i * y i) (Finset.mem_univ k0), hk0, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (mul_nonneg (hx_nn i) (hy_nn i))
    rw [hsq_eq, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hcs
    have hle : ((d : ℝ) - 1) * ∑ i : Fin d, x i * y i ≤
        ∑ i : Fin d, (((d : ℝ) - 1) * x i + x (prev i)) * y i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => by nlinarith [hx_nn (prev i), hy_nn i]
    linarith
  · push Not at hzero
    have hx_pos (i : Fin d) : 0 < x i := lt_of_le_of_ne (hx_nn i) (Ne.symm (hzero i))
    let w (i : Fin d) : ℝ := ((d : ℝ) - 1) * x i + x (prev i)
    have hw_pos (i : Fin d) : 0 < w i := by
      have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
      dsimp only [w]; nlinarith [hx_pos i, hx_pos (prev i)]
    have hsplit_i (i : Fin d) :
        Real.sqrt (x i * y i) = Real.sqrt (x i / w i) * Real.sqrt (w i * y i) := by
      rw [← Real.sqrt_mul (div_nonneg (hx_nn i) (hw_pos i).le)]
      congr 1; field_simp [(hw_pos i).ne']
    simp_rw [hsplit_i]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun i => Real.sqrt (x i / w i)) (fun i => Real.sqrt (w i * y i))
    have h1 : ∑ i : Fin d, (Real.sqrt (x i / w i)) ^ 2 = ∑ i : Fin d, x i / w i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (div_nonneg (hx_nn i) (hw_pos i).le)
    have h2 : ∑ i : Fin d, (Real.sqrt (w i * y i)) ^ 2 = ∑ i : Fin d, w i * y i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (mul_nonneg (hw_pos i).le (hy_nn i))
    rw [h1, h2] at hcs
    let r : Fin d → ℝ := fun i => x (prev i) / x i
    have hr_pos (i : Fin d) : 0 < r i := div_pos (hx_pos _) (hx_pos _)
    have hr_prod : ∏ i : Fin d, r i = 1 := by
      dsimp only [r]
      rw [Finset.prod_div_distrib]
      have hnum_eq : ∏ i : Fin d, x (prev i) = ∏ i : Fin d, x i :=
        Finset.prod_bij (fun i _ => prev i) (fun _ _ => Finset.mem_univ _)
          (fun i1 _ i2 _ h => by have := congrArg next h; rwa [hnext_prev, hnext_prev] at this)
          (fun j _ => ⟨next j, Finset.mem_univ _, hprev_next j⟩)
          (fun _ _ => rfl)
      rw [hnum_eq, div_self (Finset.prod_pos fun i _ => hx_pos i).ne']
    have hratio (i : Fin d) : x i / w i = (1 : ℝ) / (((d : ℝ) - 1) + r i) := by
      dsimp only [w, r]
      have hne1 : x i ≠ 0 := (hx_pos i).ne'
      have hne2 : ((d : ℝ) - 1) * x i + x (prev i) ≠ 0 := (hw_pos i).ne'
      have hne3 : ((d : ℝ) - 1) + x (prev i) / x i ≠ 0 := by
        have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
        have : 0 < x (prev i) / x i := div_pos (hx_pos _) (hx_pos _)
        linarith
      field_simp [hne1, hne2, hne3]
    have hsum_le : ∑ i : Fin d, x i / w i ≤ 1 := by
      simp_rw [hratio]
      exact tanahashi_cyclic_ineq hd r hr_pos hr_prod
    have hwy_nn : 0 ≤ ∑ i : Fin d, w i * y i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw_pos i).le (hy_nn i)
    nlinarith

/-- Exact witness pairings `Tr(T_d R_d) = 0`, `Tr(T_d Y_d) < 0`, `Tr(T_d ρ_d) < 0`, and
entanglement `¬ IsSeparable ρ_d`. -/
theorem cyclicTanahashi_detects {d : ℕ} (hd : 3 ≤ d) :
    (cyclicTanahashiWitness d * cyclicR d).trace.re = 0 ∧
    (cyclicTanahashiWitness d * cyclicY d).trace.re < 0 ∧
    (cyclicTanahashiWitness d * cyclicObstructionState d).trace.re < 0 ∧
    ¬ IsSeparable (cyclicObstructionState d) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hnext_card : ∀ i : Fin d, ∃! j : Fin d, j.val = (i.val + 1) % d := fun i =>
    ⟨⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩, rfl, fun j hj => Fin.ext hj⟩
  -- Helper traces against diagonal projectors and `flipOp`.
  have htr_D (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
      (cyclicDiagProj d * A).trace = ∑ i : Fin d, A (i, i) (i, i) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cyclicDiagProj,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro j _ hj; refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
        simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have htr_C (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
      (cyclicShiftProj d * A).trace =
        ∑ i : Fin d, A (i, ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)
          (i, ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cyclicShiftProj,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    let j0 : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
    rw [Finset.sum_eq_single j0]
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j0]
        · simp [j0]
        · intro l _ hl; simp [Ne.symm hl]
        · intro h; exact absurd (Finset.mem_univ j0) h
      · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro j _ hj; refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
        by_cases h : (i, j) = (k, l) ∧ j.val = (i.val + 1) % d
        · exact absurd (Fin.ext h.2) hj
        · rw [ite_eq_right_iff.mpr fun h' => absurd h' h, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j0) h
  have htr_F (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
      (flipOp d * A).trace = ∑ i : Fin d, ∑ j : Fin d, A (j, i) (i, j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, flipOp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hl; simp [Ne.symm hl]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hTR : (cyclicTanahashiWitness d * cyclicR d).trace.re = 0 := by
    dsimp only [cyclicTanahashiWitness]
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, htr_D, htr_C, htr_F]
    have hD_R : ∑ i : Fin d, cyclicR d (i, i) (i, i) = (d : ℂ) * (((5 : ℝ) ^ (d - 1) : ℝ) : ℂ) := by
      have (i : Fin d) : cyclicR d (i, i) (i, i) = (((5 : ℝ) ^ (d - 1) : ℝ) : ℂ) := by
        simp [cyclicR, cyclicRPhase, cyclicOtherProj]
      simp [this]
    have hC_R : ∑ i : Fin d, cyclicR d (i, ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)
        (i, ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) =
        (d : ℂ) * (((5 : ℝ) ^ (d - 1) : ℝ) : ℂ) := by
      have (i : Fin d) : cyclicR d (i, ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)
          (i, ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) = (((5 : ℝ) ^ (d - 1) : ℝ) : ℂ) := by
        simp [cyclicR, cyclicRPhase, cyclicOtherProj]
      simp [this]
    have hF_R : ∑ i : Fin d, ∑ j : Fin d, cyclicR d (j, i) (i, j) =
        (d : ℂ) * (d : ℂ) * (((5 : ℝ) ^ (d - 1) : ℝ) : ℂ) := by
      have (i j : Fin d) : cyclicR d (j, i) (i, j) = (((5 : ℝ) ^ (d - 1) : ℝ) : ℂ) := by
        by_cases hij : i = j
        · subst hij; simp [cyclicR, cyclicRPhase, cyclicOtherProj]
        · have hne : (j, i) ≠ (i, j) := fun h => hij (congrArg Prod.fst h).symm
          simp [cyclicR, cyclicRPhase, cyclicOtherProj, hne]
      simp [this]; ring
    rw [hD_R, hC_R, hF_R]
    have h0 : (((d : ℝ) - 1 : ℝ) : ℂ) * ((d : ℂ) * (((5 : ℝ) ^ (d - 1) : ℝ) : ℂ)) +
        (d : ℂ) * (((5 : ℝ) ^ (d - 1) : ℝ) : ℂ) -
        (d : ℂ) * (d : ℂ) * (((5 : ℝ) ^ (d - 1) : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0]; simp
  have hTY : (cyclicTanahashiWitness d * cyclicY d).trace.re < 0 := by
    dsimp only [cyclicTanahashiWitness]
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, htr_D, htr_C, htr_F]
    have hD_Y : ∑ i : Fin d, cyclicY d (i, i) (i, i) = (d : ℂ) * (1 + (cyclicAlpha d : ℂ)) := by
      have (i : Fin d) : cyclicY d (i, i) (i, i) = 1 + (cyclicAlpha d : ℂ) := by
        have hnc : i.val ≠ (i.val + 1) % d := mod_succ_ne_self (by omega) i
        simp [cyclicY, flipOp, cyclicShiftProj, cyclicOtherProj, hnc]
      simp [this]; ring
    have hC_Y : ∑ i : Fin d, cyclicY d (i, ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)
        (i, ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) =
        (d : ℂ) * (((1 / 2 : ℝ) : ℂ) + (cyclicAlpha d : ℂ)) := by
      have (i : Fin d) : cyclicY d (i, ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)
          (i, ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) =
          ((1 / 2 : ℝ) : ℂ) + (cyclicAlpha d : ℂ) := by
        have hne : i ≠ ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ := fun h =>
          mod_succ_ne_self (by omega) i (congrArg Fin.val h)
        simp [cyclicY, flipOp, cyclicShiftProj, cyclicOtherProj, hne]
      simp [this]; ring
    have hF_Y : ∑ i : Fin d, ∑ j : Fin d, cyclicY d (j, i) (i, j) =
        (d : ℂ) * (d : ℂ) + (d : ℂ) * (cyclicAlpha d : ℂ) := by
      have hterm (i j : Fin d) : cyclicY d (j, i) (i, j) =
          1 + if i = j then (cyclicAlpha d : ℂ) else 0 := by
        by_cases hij : i = j
        · subst hij
          have hnc : i.val ≠ (i.val + 1) % d := mod_succ_ne_self (by omega) i
          simp [cyclicY, flipOp, cyclicShiftProj, cyclicOtherProj, hnc]
        · have hne : (j, i) ≠ (i, j) := fun h => hij (congrArg Prod.fst h).symm
          simp [cyclicY, flipOp, cyclicShiftProj, cyclicOtherProj, hij, hne]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hdiag : ∑ i : Fin d, ∑ j : Fin d, (if i = j then (cyclicAlpha d : ℂ) else 0) =
          (d : ℂ) * (cyclicAlpha d : ℂ) := by
        simp [Finset.sum_ite_eq]
      rw [hdiag]; simp
    rw [hD_Y, hC_Y, hF_Y]
    have hval :
        ((((d : ℝ) - 1 : ℝ) : ℂ) * ((d : ℂ) * (1 + (cyclicAlpha d : ℂ))) +
          (d : ℂ) * (((1 / 2 : ℝ) : ℂ) + (cyclicAlpha d : ℂ)) -
          ((d : ℂ) * (d : ℂ) + (d : ℂ) * (cyclicAlpha d : ℂ))).re =
        (d : ℝ) * (((d : ℝ) - 1) * cyclicAlpha d - 1 / 2) := by
      have heq :
          (((d : ℝ) - 1 : ℝ) : ℂ) * ((d : ℂ) * (1 + (cyclicAlpha d : ℂ))) +
          (d : ℂ) * (((1 / 2 : ℝ) : ℂ) + (cyclicAlpha d : ℂ)) -
          ((d : ℂ) * (d : ℂ) + (d : ℂ) * (cyclicAlpha d : ℂ)) =
          (((d : ℝ) * (((d : ℝ) - 1) * cyclicAlpha d - 1 / 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq, Complex.ofReal_re]
    rw [hval]
    have hη := cyclicEta_pos hd
    have hα_lt : ((d : ℝ) - 1) * cyclicAlpha d < 1 / 2 := by
      dsimp only [cyclicAlpha]
      rw [mul_one_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    nlinarith
  obtain ⟨_, _, htr_pos, htr_im, _, _, _⟩ := cyclicState_strict_ppt hd
  have hTS : (cyclicTanahashiWitness d * cyclicObstructionUnnorm d).trace.re < 0 := by
    rw [cyclicObstructionUnnorm_eq, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, hTR, zero_add]
    exact mul_neg_of_pos_of_neg (by positivity) hTY
  have hTrho : (cyclicTanahashiWitness d * cyclicObstructionState d).trace.re < 0 := by
    have htr_real : (cyclicObstructionUnnorm d).trace = ((cyclicObstructionUnnorm d).trace.re : ℂ) :=
      Complex.ext rfl htr_im
    have hinv_eq : (cyclicObstructionUnnorm d).trace⁻¹ =
        (((cyclicObstructionUnnorm d).trace.re⁻¹ : ℝ) : ℂ) := by
      conv_lhs => rw [htr_real]
      rw [Complex.ofReal_inv]
    dsimp only [cyclicObstructionState]
    rw [hinv_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr htr_pos) hTS
  exact ⟨hTR, hTY, hTrho, ConeDuality.not_isSeparable_of_witness (cyclicTanahashiWitness_bp hd) hTrho⟩

end OpenQuantumProblem15.Cyclic143
end
