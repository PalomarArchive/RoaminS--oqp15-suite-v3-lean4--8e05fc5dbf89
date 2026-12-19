module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Frobenius

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix

namespace OpenQuantumProblem15.Wick4

/-! # Exact Finite Degree-(4, 4) Complex Gaussian Wick Design (Zero MeasureTheory)

Each complex coordinate is sampled from a 15-point exact finite distribution `Fin 3 × Fin 5`:
- Radial factor on `Fin 3`: Radau–Laguerre 3-point rule matching `E[R^{2m}] = m!` for `m = 0..4`:
  weights `(1/3, (2 + √3)/6, (2 - √3)/6)` at radii `(0, √(3 - √3), √(3 + √3))`.
- Phase factor on `Fin 5`: uniform fifth roots of unity `ω_5^j`, annihilating `a ≠ b` for `a, b ≤ 4`.

Taking the product measure over any `[Fintype ι]` gives an exact positive probability measure on
`ι → Fin 3 × Fin 5` satisfying the full complex Gaussian Wick pairing theorem for all bidegrees
`(k, l)` with `k, l ≤ 4`, as well as arbitrary linear combinations across independent copies
(such as `u_0 g + u_1 h` for `u ∈ ℂ^2`). -/

/-- Primitive fifth root of unity `ω_5 = exp(2πi / 5)`. -/
noncomputable def omega5 : ℂ :=
  Complex.exp ((2 * Real.pi / 5 : ℝ) * Complex.I)

theorem omega5_pow_five : omega5 ^ 5 = 1 := by
  unfold omega5
  rw [← Complex.exp_nat_mul]
  have h : ((5 : ℕ) : ℂ) * (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) =
      2 * ↑Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

theorem omega5_ne_zero : omega5 ≠ 0 := Complex.exp_ne_zero _

theorem omega5_mul_star : omega5 * star omega5 = 1 := by
  unfold omega5
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h : ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I +
      (starRingEnd ℂ) (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) = 0 := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [h, Complex.exp_zero]

theorem star_omega5 : star omega5 = omega5 ^ 4 := by
  have h1 : omega5 * star omega5 = omega5 * omega5 ^ 4 := by
    rw [omega5_mul_star, show omega5 * omega5 ^ 4 = omega5 ^ 5 by ring, omega5_pow_five]
  exact mul_left_cancel₀ omega5_ne_zero h1

theorem omega5_pow_mod5 (n : ℕ) : omega5 ^ n = omega5 ^ (n % 5) := by
  conv_lhs => rw [← Nat.div_add_mod n 5]
  rw [pow_add, pow_mul, omega5_pow_five, one_pow, one_mul]

theorem star_omega5_pow (n : ℕ) : star (omega5 ^ n) = omega5 ^ (4 * n) := by
  rw [star_pow, star_omega5, ← pow_mul]

theorem omega5_pow_ne_one {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) : omega5 ^ m ≠ 1 := by
  intro heq
  unfold omega5 at heq
  rw [← Complex.exp_nat_mul] at heq
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp heq
  have him := congrArg Complex.im hk
  have hL : (((m : ℕ) : ℂ) * (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I)).im =
      (m : ℝ) * (2 * Real.pi / 5) := by
    have : ((m : ℕ) : ℂ) * (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) =
        (((m : ℝ) * (2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.mul_I_im, Complex.ofReal_re]
  have hR : ((k : ℂ) * (2 * ↑Real.pi * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
    have : (k : ℂ) * (2 * ↑Real.pi * Complex.I) =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.mul_I_im, Complex.ofReal_re]
  rw [hL, hR] at him
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_le : (m : ℝ) ≤ 4 := by exact_mod_cast hm4
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hk_gt : (0 : ℝ) < (k : ℝ) := by nlinarith
  have hk_lt : (k : ℝ) < 1 := by nlinarith
  have hk1 : (0 : ℤ) < k := by exact_mod_cast hk_gt
  have hk2 : k < 1 := by exact_mod_cast hk_lt
  omega

theorem omega5_sum_fin5 (m : ℕ) :
    ∑ j : Fin 5, omega5 ^ (m * j.val) = if m % 5 = 0 then (5 : ℂ) else 0 := by
  by_cases hm : m % 5 = 0
  · simp only [hm, ↓reduceIte]
    have hterm (j : Fin 5) : omega5 ^ (m * j.val) = 1 := by
      rw [omega5_pow_mod5, Nat.mul_mod, hm, zero_mul, Nat.zero_mod, pow_zero]
    simp [hterm]
  · simp only [hm, ↓reduceIte]
    have hne : omega5 ^ (m % 5) ≠ 1 :=
      omega5_pow_ne_one (by omega) (by omega)
    have hrew (j : Fin 5) : omega5 ^ (m * j.val) = (omega5 ^ (m % 5)) ^ j.val := by
      conv_lhs => rw [← Nat.div_add_mod m 5]
      rw [add_mul, pow_add, mul_assoc, pow_mul, omega5_pow_five, one_pow, one_mul, pow_mul]
    simp_rw [hrew]
    have hgeom : (omega5 ^ (m % 5) - 1) * ∑ j : Fin 5, (omega5 ^ (m % 5)) ^ j.val = 0 := by
      rw [Fin.sum_univ_five]
      have h5 : (omega5 ^ (m % 5)) ^ 5 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, omega5_pow_five, one_pow]
      have hv0 : (0 : Fin 5).val = 0 := rfl
      have hv1 : (1 : Fin 5).val = 1 := rfl
      have hv2 : (2 : Fin 5).val = 2 := rfl
      have hv3 : (3 : Fin 5).val = 3 := rfl
      have hv4 : (4 : Fin 5).val = 4 := rfl
      simp only [hv0, hv1, hv2, hv3, hv4]
      linear_combination h5
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne)

theorem phase_moment {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) :
    ((1 / 5 : ℝ) : ℂ) * ∑ j : Fin 5, (omega5 ^ j.val) ^ a * (star (omega5 ^ j.val)) ^ b =
      if a = b then 1 else 0 := by
  have hterm (j : Fin 5) :
      (omega5 ^ j.val) ^ a * (star (omega5 ^ j.val)) ^ b = omega5 ^ ((a + 4 * b) * j.val) := by
    rw [star_omega5_pow, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1; ring
  simp_rw [hterm, omega5_sum_fin5]
  have hmod : (a + 4 * b) % 5 = 0 ↔ a = b := by omega
  by_cases hab : a = b
  · subst hab
    have h0 : (a + 4 * a) % 5 = 0 := by omega
    simp [h0]
  · simp only [hmod.not.mpr hab, hab, ↓reduceIte]; simp

/-- 3-point Radau–Laguerre radial weights matching Gaussian moments `E[R^{2m}] = m!` for `m ≤ 4`. -/
noncomputable def radW (k : Fin 3) : ℝ :=
  match k with
  | 0 => 1 / 3
  | 1 => (2 + Real.sqrt 3) / 6
  | 2 => (2 - Real.sqrt 3) / 6

/-- 3-point Radau–Laguerre radial nodes `(0, √(3 - √3), √(3 + √3))`. -/
noncomputable def radV (k : Fin 3) : ℝ :=
  match k with
  | 0 => 0
  | 1 => Real.sqrt (3 - Real.sqrt 3)
  | 2 => Real.sqrt (3 + Real.sqrt 3)

theorem radW_pos (k : Fin 3) : 0 < radW k := by
  have h3lt : Real.sqrt 3 < 2 := by
    have h : Real.sqrt 3 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  fin_cases k
  · norm_num [radW]
  · change 0 < (2 + Real.sqrt 3) / 6; linarith [Real.sqrt_nonneg 3]
  · change 0 < (2 - Real.sqrt 3) / 6; linarith

theorem radV_sq_0 : radV 0 ^ 2 = 0 := by norm_num [radV]

theorem radV_sq_1 : radV 1 ^ 2 = 3 - Real.sqrt 3 := by
  change Real.sqrt (3 - Real.sqrt 3) ^ 2 = 3 - Real.sqrt 3
  refine Real.sq_sqrt ?_
  have h3lt : Real.sqrt 3 < 2 := by
    have h : Real.sqrt 3 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  linarith

theorem radV_sq_2 : radV 2 ^ 2 = 3 + Real.sqrt 3 := by
  change Real.sqrt (3 + Real.sqrt 3) ^ 2 = 3 + Real.sqrt 3
  exact Real.sq_sqrt (by linarith [Real.sqrt_nonneg 3])

theorem rad_moment {m : ℕ} (hm : m ≤ 4) :
    ∑ k : Fin 3, radW k * (radV k) ^ (2 * m) = (m.factorial : ℝ) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3cube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [h3]
  have h3fourth : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [h3]; norm_num
  have h3fifth : Real.sqrt 3 ^ 5 = 9 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 5 = Real.sqrt 3 ^ 4 * Real.sqrt 3 := by ring
      _ = 9 * Real.sqrt 3 := by rw [h3fourth]
  have hr1 := radV_sq_1
  have hr2 := radV_sq_2
  interval_cases m
  · simp only [Fin.sum_univ_three, radW, mul_zero, pow_zero, mul_one, Nat.factorial]
    ring
  · simp only [Fin.sum_univ_three, mul_one, radV_sq_0, hr1, hr2, radW, Nat.factorial]
    ring_nf; simp only [h3]; norm_num
  · simp only [Fin.sum_univ_three, pow_mul, radV_sq_0, hr1, hr2, radW, Nat.factorial]
    ring_nf; simp only [h3]; norm_num
  · simp only [Fin.sum_univ_three, pow_mul, radV_sq_0, hr1, hr2, radW, Nat.factorial]
    ring_nf; simp only [h3fourth]; norm_num
  · simp only [Fin.sum_univ_three, pow_mul, radV_sq_0, hr1, hr2, radW, Nat.factorial]
    ring_nf; simp only [h3fourth]; norm_num

/-- Single complex coordinate sample space (`15` points). -/
abbrev Coord := Fin 3 × Fin 5

noncomputable def coordW (c : Coord) : ℝ := radW c.1 / 5

noncomputable def coordX (c : Coord) : ℂ := (radV c.1 : ℂ) * omega5 ^ c.2.val

theorem coordW_pos (c : Coord) : 0 < coordW c :=
  div_pos (radW_pos c.1) (by norm_num)

theorem coord_moment {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) :
    ∑ c : Coord, (coordW c : ℂ) * (coordX c) ^ a * (star (coordX c)) ^ b =
      if a = b then (a.factorial : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  have hterm (k : Fin 3) (j : Fin 5) :
      (coordW (k, j) : ℂ) * (coordX (k, j)) ^ a * (star (coordX (k, j))) ^ b =
      ((radW k : ℂ) * (radV k : ℂ) ^ a * (radV k : ℂ) ^ b) *
        (((1 / 5 : ℝ) : ℂ) * ((omega5 ^ j.val) ^ a * (star (omega5 ^ j.val)) ^ b)) := by
    simp only [coordW, coordX, star_mul, Complex.star_def, Complex.conj_ofReal, mul_pow,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    push_cast
    ring
  simp_rw [hterm, ← Finset.mul_sum, phase_moment ha hb]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, mul_one]
    have hpow (k : Fin 3) :
        (radW k : ℂ) * (radV k : ℂ) ^ a * (radV k : ℂ) ^ a =
          ((radW k * radV k ^ (2 * a) : ℝ) : ℂ) := by
      push_cast; rw [two_mul, pow_add]; ring
    simp_rw [hpow, ← Complex.ofReal_sum, rad_moment ha]
    norm_cast
  · simp [hab]

theorem coordW_sum : ∑ c : Coord, coordW c = 1 := by
  have h := coord_moment (a := 0) (b := 0) (by omega) (by omega)
  simp only [pow_zero, mul_one, ↓reduceIte, Nat.factorial_zero, Nat.cast_one] at h
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum] using h)

/-- Product sample space on any finite index set `ι`. -/
abbrev Sample (ι : Type*) := ι → Coord

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def weight (s : Sample ι) : ℝ := ∏ i : ι, coordW (s i)

noncomputable def vec (s : Sample ι) (i : ι) : ℂ := coordX (s i)

/-- Exact finite degree-(4, 4) complex Gaussian expectation on `ℂ^ι`. -/
noncomputable def expect (f : Sample ι → ℂ) : ℂ :=
  ∑ s : Sample ι, (weight s : ℂ) * f s

omit [DecidableEq ι] in
theorem weight_pos (s : Sample ι) : 0 < weight s :=
  Finset.prod_pos fun i _ => coordW_pos (s i)

omit [DecidableEq ι] in
theorem weight_nonneg (s : Sample ι) : 0 ≤ weight s := (weight_pos s).le

theorem weight_sum : ∑ s : Sample ι, weight s = 1 := by
  unfold weight
  rw [← Fintype.prod_sum]
  simp [coordW_sum]

theorem expect_const (c : ℂ) : expect (fun _ : Sample ι => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, weight_sum, Complex.ofReal_one, one_mul]

theorem expect_add (f g : Sample ι → ℂ) :
    expect (fun s => f s + g s) = expect f + expect g := by
  unfold expect
  simp only [mul_add, Finset.sum_add_distrib]

theorem expect_sub (f g : Sample ι → ℂ) :
    expect (fun s => f s - g s) = expect f - expect g := by
  unfold expect
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem expect_mul_left (c : ℂ) (f : Sample ι → ℂ) :
    expect (fun s => c * f s) = c * expect f := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by ring

theorem expect_sum {α : Type*} (S : Finset α) (f : α → Sample ι → ℂ) :
    expect (fun s => ∑ a ∈ S, f a s) = ∑ a ∈ S, expect (f a) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem expect_re_nonneg {f : Sample ι → ℂ} (hf : ∀ s, 0 ≤ (f s).re) :
    0 ≤ (expect f).re := by
  unfold expect
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun s _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (weight_nonneg s) (hf s)

theorem expect_monomial_pow (a b : ι → ℕ) (ha : ∀ i, a i ≤ 4) (hb : ∀ i, b i ≤ 4) :
    expect (fun s => ∏ i : ι, (vec s i) ^ (a i) * (star (vec s i)) ^ (b i)) =
      ∏ i : ι, (if a i = b i then ((a i).factorial : ℂ) else 0) := by
  unfold expect weight vec
  simp_rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [(Fintype.prod_sum (fun (i : ι) (c : Coord) =>
    (coordW c : ℂ) * (coordX c ^ a i * star (coordX c) ^ b i))).symm]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hmul (c : Coord) :
      (coordW c : ℂ) * (coordX c ^ a i * star (coordX c) ^ b i) =
      (coordW c : ℂ) * coordX c ^ a i * star (coordX c) ^ b i := by ring
  simp_rw [hmul]
  exact coord_moment (ha i) (hb i)

private def mult {k : ℕ} (p : Fin k → ι) (i : ι) : ℕ :=
  (Finset.univ.filter (fun t : Fin k => p t = i)).card

omit [Fintype ι] in
private theorem mult_le_card {k : ℕ} (p : Fin k → ι) (i : ι) : mult p i ≤ k := by
  calc mult p i ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_filter_le _ _
    _ = k := by simp

private theorem sum_mult {k : ℕ} (p : Fin k → ι) : ∑ i : ι, mult p i = k := by
  unfold mult
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset ι)) (f := p) (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

private theorem prod_eq_prod_pow {k : ℕ} (p : Fin k → ι) (v : ι → ℂ) :
    ∏ t : Fin k, v (p t) = ∏ i : ι, (v i) ^ (mult p i) := by
  have h := Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset ι)) (g := p) (f := fun t => v (p t))
    (fun _ _ => Finset.mem_univ _)
  rw [← h]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hconst : ∏ t ∈ Finset.univ.filter (fun t : Fin k => p t = i), v (p t) =
      ∏ _t ∈ Finset.univ.filter (fun t : Fin k => p t = i), v i :=
    Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
  rw [hconst, Finset.prod_const, mult]

/-- Unmatched bidegrees `(k, l)` with `k ≠ l` and `k, l ≤ 4` have expectation `0`. -/
theorem expect_wick_ne {k l : ℕ} (hk : k ≤ 4) (hl : l ≤ 4) (hne : k ≠ l)
    (p : Fin k → ι) (q : Fin l → ι) :
    expect (fun s => (∏ t : Fin k, vec s (p t)) * (∏ u : Fin l, star (vec s (q u)))) = 0 := by
  have hrew (s : Sample ι) :
      (∏ t : Fin k, vec s (p t)) * (∏ u : Fin l, star (vec s (q u))) =
      ∏ i : ι, (vec s i) ^ (mult p i) * (star (vec s i)) ^ (mult q i) := by
    rw [prod_eq_prod_pow p (vec s), prod_eq_prod_pow q (fun i => star (vec s i)),
      Finset.prod_mul_distrib]
  simp_rw [hrew]
  rw [expect_monomial_pow (mult p) (mult q)
    (fun i => (mult_le_card p i).trans hk) (fun i => (mult_le_card q i).trans hl)]
  have hex : ∃ i : ι, mult p i ≠ mult q i := by
    by_contra hall
    push Not at hall
    apply hne
    calc k = ∑ i : ι, mult p i := (sum_mult p).symm
      _ = ∑ i : ι, mult q i := Finset.sum_congr rfl fun i _ => hall i
      _ = l := sum_mult q
  obtain ⟨i0, hi0⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp only [hi0, ↓reduceIte])

private theorem card_perm_eq_prod_factorial {k : ℕ} (p q : Fin k → ι) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => ∀ t, q (σ t) = p t)).card : ℂ) =
      ∏ i : ι, (if mult p i = mult q i then ((mult p i).factorial : ℂ) else 0) := by
  by_cases hmult : ∀ i : ι, mult p i = mult q i
  · have hpi : ∀ i : ι, (if mult p i = mult q i then ((mult p i).factorial : ℂ) else 0) =
        ((mult p i).factorial : ℂ) := fun i => by simp only [hmult i, ↓reduceIte]
    simp_rw [hpi]
    norm_cast
    -- Build one bijection `σ₀` with `q ∘ σ₀ = p` by patching fiber bijections.
    have heq_card (i : ι) :
        Fintype.card {t : Fin k // p t = i} = Fintype.card {u : Fin k // q u = i} := by
      simpa only [Fintype.card_subtype, mult] using hmult i
    let σ₀ : Equiv.Perm (Fin k) :=
      (Equiv.sigmaFiberEquiv p).symm.trans
        ((Equiv.sigmaCongrRight (fun i => Fintype.equivOfCardEq (heq_card i))).trans
          (Equiv.sigmaFiberEquiv q))
    have hσ₀ : ∀ t : Fin k, q (σ₀ t) = p t := fun t => by
      dsimp [σ₀, Equiv.sigmaFiberEquiv, Equiv.sigmaCongrRight]
      exact ((Fintype.equivOfCardEq (heq_card (p t))) ⟨t, rfl⟩).2
    -- Biject `{σ | q ∘ σ = p}` with `Π i, Perm {t // p t = i}` via `σ ↦ σ₀⁻¹ ∘ σ`.
    let S := {σ : Equiv.Perm (Fin k) // ∀ t, q (σ t) = p t}
    let G := {τ : Equiv.Perm (Fin k) // ∀ t, p (τ t) = p t}
    have eSG : S ≃ G :=
      { toFun := fun ⟨σ, hσ⟩ => ⟨σ.trans σ₀.symm, fun t => by
          change p (σ₀.symm (σ t)) = p t
          have h1 := hσ₀ (σ₀.symm (σ t))
          simp only [Equiv.apply_symm_apply] at h1
          rw [← h1, hσ t]⟩
        invFun := fun ⟨τ, hτ⟩ => ⟨τ.trans σ₀, fun t => by
          change q (σ₀ (τ t)) = p t
          rw [hσ₀, hτ]⟩
        left_inv := fun ⟨σ, _⟩ => by ext t; simp
        right_inv := fun ⟨τ, _⟩ => by ext t; simp }
    let P := ∀ i : ι, Equiv.Perm {t : Fin k // p t = i}
    have eGP : G ≃ P :=
      { toFun := fun ⟨τ, hτ⟩ i =>
          { toFun := fun ⟨t, ht⟩ => ⟨τ t, by rw [hτ, ht]⟩
            invFun := fun ⟨t, ht⟩ => ⟨τ.symm t, by
              have h := hτ (τ.symm t); simp only [Equiv.apply_symm_apply] at h; rw [← h, ht]⟩
            left_inv := fun ⟨t, _⟩ => by ext; simp
            right_inv := fun ⟨t, _⟩ => by ext; simp }
        invFun := fun f =>
          ⟨(Equiv.sigmaFiberEquiv p).symm.trans
            ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv p)),
           fun t => by
             dsimp [Equiv.sigmaFiberEquiv, Equiv.sigmaCongrRight]
             exact ((f (p t)) ⟨t, rfl⟩).2⟩
        left_inv := fun ⟨τ, hτ⟩ => by
          ext t
          dsimp [Equiv.sigmaFiberEquiv, Equiv.sigmaCongrRight]
        right_inv := fun f => by
          funext i
          ext ⟨t, ht⟩
          dsimp [Equiv.sigmaFiberEquiv, Equiv.sigmaCongrRight]
          subst ht
          rfl }
    have hcard : (Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => ∀ t, q (σ t) = p t)).card =
        Fintype.card P := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (eSG.trans eGP)
    rw [hcard, Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.card_perm, Fintype.card_subtype]
    rfl
  · push Not at hmult
    obtain ⟨i0, hi0⟩ := hmult
    rw [Finset.prod_eq_zero (Finset.mem_univ i0) (by simp only [hi0, ↓reduceIte])]
    have hempty : Finset.univ.filter (fun σ : Equiv.Perm (Fin k) => ∀ t, q (σ t) = p t) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ hσ
      apply hi0
      unfold mult
      refine Finset.card_bij (fun t _ => σ t) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        rw [hσ t, ht]
      · intro t1 _ t2 _ heq; exact σ.injective heq
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨σ.symm u, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hσ (σ.symm u), Equiv.apply_symm_apply, hu]
    simp [hempty]

/-- Full complex Gaussian Wick pairing theorem for any `k ≤ 4`. -/
theorem expect_wick {k : ℕ} (hk : k ≤ 4) (p q : Fin k → ι) :
    expect (fun s => (∏ t : Fin k, vec s (p t)) * (∏ t : Fin k, star (vec s (q t)))) =
      ∑ σ : Equiv.Perm (Fin k), ∏ t : Fin k, (if p t = q (σ t) then (1 : ℂ) else 0) := by
  have hrew (s : Sample ι) :
      (∏ t : Fin k, vec s (p t)) * (∏ t : Fin k, star (vec s (q t))) =
      ∏ i : ι, (vec s i) ^ (mult p i) * (star (vec s i)) ^ (mult q i) := by
    rw [prod_eq_prod_pow p (vec s), prod_eq_prod_pow q (fun i => star (vec s i)),
      Finset.prod_mul_distrib]
  simp_rw [hrew]
  rw [expect_monomial_pow (mult p) (mult q)
    (fun i => (mult_le_card p i).trans hk) (fun i => (mult_le_card q i).trans hk),
    ← card_perm_eq_prod_factorial]
  have hind (σ : Equiv.Perm (Fin k)) :
      (∏ t : Fin k, (if p t = q (σ t) then (1 : ℂ) else 0)) =
        if ∀ t, q (σ t) = p t then 1 else 0 := by
    by_cases h : ∀ t, q (σ t) = p t
    · simp [h]
    · simp only [h, ↓reduceIte]
      push Not at h
      obtain ⟨t0, ht0⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ t0) (by simp only [Ne.symm ht0, ↓reduceIte])
  simp_rw [hind, Finset.sum_boole]

/-- Degree-(1, 1) Wick pairing. -/
theorem wick1 (i j : ι) :
    expect (fun s => vec s i * star (vec s j)) = if i = j then 1 else 0 := by
  have h := expect_wick (k := 1) (by omega) ![i] ![j]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero] at h
  rw [h, Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))]
  · simp
  · intro σ _ hσ
    exact absurd (Subsingleton.elim σ 1) hσ
  · intro hmem; exact absurd (Finset.mem_univ 1) hmem

/-- Degree-(2, 2) Wick pairing. -/
theorem wick2 (i₁ i₂ j₁ j₂ : ι) :
    expect (fun s => vec s i₁ * vec s i₂ * star (vec s j₁) * star (vec s j₂)) =
      (if i₁ = j₁ ∧ i₂ = j₂ then 1 else 0) + (if i₁ = j₂ ∧ i₂ = j₁ then 1 else 0) := by
  have h := expect_wick (k := 2) (by omega) ![i₁, i₂] ![j₁, j₂]
  have hL : (fun s : Sample ι => vec s i₁ * vec s i₂ * star (vec s j₁) * star (vec s j₂)) =
      (fun s => (∏ t : Fin 2, vec s (![i₁, i₂] t)) * (∏ t : Fin 2, star (vec s (![j₁, j₂] t)))) := by
    funext s; simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hL, h]
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hset : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, sw} := by decide
  rw [hset, Finset.sum_pair (by intro heq; have := Equiv.congr_fun heq 0; simp [sw] at this)]
  simp only [Fin.prod_univ_two, Equiv.Perm.one_apply, sw, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  · by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]
  · by_cases h3 : i₁ = j₂ <;> by_cases h4 : i₂ = j₁ <;> simp [h3, h4]

/-- Generalized Wick pairing for arbitrary linear combinations of independent copies of `ℂ^ι`
indexed by a finite type `α` (e.g. `α = Fin 2` for `u_0 g + u_1 h`), for any `k ≤ 4`. -/
theorem expect_lincomb_wick {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (hk : k ≤ 4)
    (c d : Fin k → α → ℂ) (p q : Fin k → ι) :
    expect (ι := α × ι) (fun s =>
      (∏ t : Fin k, ∑ a : α, c t a * vec s (a, p t)) *
      (∏ t : Fin k, ∑ b : α, star (d t b) * star (vec s (b, q t)))) =
      ∑ σ : Equiv.Perm (Fin k),
        ∏ t : Fin k, ((∑ a : α, c t a * star (d (σ t) a)) *
          (if p t = q (σ t) then (1 : ℂ) else 0)) := by
  have hexpand (s : Sample (α × ι)) :
      (∏ t : Fin k, ∑ a : α, c t a * vec s (a, p t)) *
      (∏ t : Fin k, ∑ b : α, star (d t b) * star (vec s (b, q t))) =
      ∑ f : Fin k → α, ∑ g : Fin k → α,
        ((∏ t : Fin k, c t (f t)) * (∏ t : Fin k, star (d t (g t)))) *
          ((∏ t : Fin k, vec s (f t, p t)) * (∏ t : Fin k, star (vec s (g t, q t)))) := by
    rw [Fintype.prod_sum, Fintype.prod_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Finset.prod_mul_distrib]
    ring
  simp_rw [hexpand, expect_sum, expect_mul_left, expect_wick hk]
  have hswap :
      ∑ f : Fin k → α, ∑ g : Fin k → α,
        ((∏ t : Fin k, c t (f t)) * (∏ t : Fin k, star (d t (g t)))) *
          ∑ σ : Equiv.Perm (Fin k),
            ∏ t : Fin k, (if (f t, p t) = (g (σ t), q (σ t)) then (1 : ℂ) else 0) =
      ∑ σ : Equiv.Perm (Fin k),
        ∑ f : Fin k → α, ∑ g : Fin k → α,
          ∏ t : Fin k,
            (c t (f t) * star (d (σ t) (g (σ t))) *
              (if (f t, p t) = (g (σ t), q (σ t)) then (1 : ℂ) else 0)) := by
    simp_rw [Finset.mul_sum]
    have h1 : ∀ x : Fin k → α,
        (∑ g : Fin k → α, ∑ σ : Equiv.Perm (Fin k),
          ((∏ t, c t (x t)) * (∏ t, star (d t (g t)))) *
            ∏ t, (if (x t, p t) = (g (σ t), q (σ t)) then (1 : ℂ) else 0)) =
        ∑ σ : Equiv.Perm (Fin k), ∑ g : Fin k → α,
          ((∏ t, c t (x t)) * (∏ t, star (d t (g t)))) *
            ∏ t, (if (x t, p t) = (g (σ t), q (σ t)) then (1 : ℂ) else 0) :=
      fun x => Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun f _ =>
      Finset.sum_congr rfl fun g _ => ?_
    have hreidx : ∏ t : Fin k, star (d t (g t)) = ∏ t : Fin k, star (d (σ t) (g (σ t))) :=
      (Equiv.prod_comp σ (fun t => star (d t (g t)))).symm
    rw [hreidx, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [hswap]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hinner (f : Fin k → α) :
      ∑ g : Fin k → α,
        ∏ t : Fin k, (c t (f t) * star (d (σ t) (g (σ t))) *
          (if (f t, p t) = (g (σ t), q (σ t)) then (1 : ℂ) else 0)) =
      ∏ t : Fin k, (c t (f t) * star (d (σ t) (f t)) * (if p t = q (σ t) then (1 : ℂ) else 0)) := by
    let g0 : Fin k → α := fun u => f (σ.symm u)
    rw [Finset.sum_eq_single g0]
    · refine Finset.prod_congr rfl fun t _ => ?_
      simp only [g0, Equiv.symm_apply_apply, Prod.mk.injEq, true_and]
    · intro g _ hg
      have hex : ∃ t : Fin k, f t ≠ g (σ t) := by
        by_contra hall
        push Not at hall
        apply hg
        funext u
        have h := hall (σ.symm u)
        simp only [Equiv.apply_symm_apply] at h
        exact h.symm
      obtain ⟨t0, ht0⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ t0) ?_
      have hne : (f t0, p t0) ≠ (g (σ t0), q (σ t0)) := fun h => ht0 (Prod.mk.inj h).1
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ g0) h
  simp_rw [hinner]
  rw [(Fintype.prod_sum (fun (t : Fin k) (a : α) =>
    c t a * star (d (σ t) a) * (if p t = q (σ t) then (1 : ℂ) else 0))).symm]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Finset.sum_mul]

end OpenQuantumProblem15.Wick4
end
