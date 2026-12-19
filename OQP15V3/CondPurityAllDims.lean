module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Wick4
public import OQP15V3.CondPuritySquare

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix

namespace OpenQuantumProblem15.CondPurityAllDims

/-! # Theorem 6: Universal Conditional Purity Inequality in All Rectangular Dimensions

Implements `PROOF_v40.md §§1–3` via:
1. Exact 6-point Pauli `CP^1` (`S^2`) 2-design for the projective-line quadratic inequality
   (with explicit 3-point circle averaging proving `a ≥ ‖b‖ / √3`).
2. Exact finite degree-(4, 4) complex Gaussian Wick pairing (`OQP15V3.Wick4.expect_lincomb_wick`)
   establishing `Tr(Z G Z G) ≤ 12 (Tr(Z G))^2` for `G_± = 1 - Π ± J`.
3. Elementary 4-line square-root bound `2 √(1 - p^2) ≤ √((1+x)(1+y)) + √((1-x)(1-y))`
   on `[-p, p]^2` and discrete `L^2` Minkowski triangle inequality. -/

/-! ## Section 1: Exact 6-Point Pauli `S^2` Design and Quadratic Positivity Inequality -/

/-- Six octahedron unit vectors on `S^2 ⊂ ℝ^3`. -/
noncomputable def octPt (k : Fin 6) : Fin 3 → ℝ :=
  match k with
  | 0 => fun i => match i with | 0 => 0 | 1 => 0 | 2 => 1
  | 1 => fun i => match i with | 0 => 0 | 1 => 0 | 2 => -1
  | 2 => fun i => match i with | 0 => 1 | 1 => 0 | 2 => 0
  | 3 => fun i => match i with | 0 => -1 | 1 => 0 | 2 => 0
  | 4 => fun i => match i with | 0 => 0 | 1 => 1 | 2 => 0
  | 5 => fun i => match i with | 0 => 0 | 1 => -1 | 2 => 0

/-- Antipodal involution on `Fin 6`: `octPt (octOpp k) = -octPt k`. -/
def octOpp (k : Fin 6) : Fin 6 :=
  match k with
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4

/-- Corresponding six Pauli eigenstates in `ℂ^2`. -/
noncomputable def pauliU (k : Fin 6) : Fin 2 → ℂ :=
  let s : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  match k with
  | 0 => fun a => match a with | 0 => 1 | 1 => 0
  | 1 => fun a => match a with | 0 => 0 | 1 => 1
  | 2 => fun a => match a with | 0 => s | 1 => s
  | 3 => fun a => match a with | 0 => s | 1 => -s
  | 4 => fun a => match a with | 0 => s | 1 => -Complex.I * s
  | 5 => fun a => match a with | 0 => s | 1 => Complex.I * s

/-- Bloch vector `x ∈ S^2` of a unit vector `u ∈ ℂ^2`. -/
noncomputable def bloch (u : Fin 2 → ℂ) : Fin 3 → ℝ :=
  fun i =>
    match i with
    | 0 => (2 * (u 0 * star (u 1))).re
    | 1 => (2 * (u 0 * star (u 1))).im
    | 2 => Complex.normSq (u 0) - Complex.normSq (u 1)

theorem inv_sqrt2_sq_real : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem inv_sqrt2_mul_self_c :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← sq, inv_sqrt2_sq_real]
  push_cast; ring

theorem star_inv_sqrt2 : star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]

theorem inv_sqrt2_re : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)).re = (Real.sqrt 2)⁻¹ := by
  rw [← Complex.ofReal_inv, Complex.ofReal_re]

theorem inv_sqrt2_im : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ)).im = 0 := by
  rw [← Complex.ofReal_inv, Complex.ofReal_im]

theorem pauliU_norm (k : Fin 6) : ∑ a : Fin 2, pauliU k a * star (pauliU k a) = 1 := by
  have hs2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq]; exact inv_sqrt2_mul_self_c
  fin_cases k
  all_goals
    simp [Fin.sum_univ_two, pauliU]
  all_goals ring_nf
  all_goals simp only [hs2, Complex.I_sq]
  all_goals norm_num

theorem pauliU_orth_opp (k : Fin 6) :
    ∑ a : Fin 2, pauliU k a * star (pauliU (octOpp k) a) = 0 := by
  have hs2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq]; exact inv_sqrt2_mul_self_c
  fin_cases k
  all_goals
    simp [Fin.sum_univ_two, pauliU, octOpp]
  all_goals ring_nf
  all_goals simp only [hs2, Complex.I_sq]
  all_goals norm_num

theorem pauliU_bloch (k : Fin 6) : bloch (pauliU k) = octPt k := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  funext i
  fin_cases k <;> fin_cases i
  all_goals
    simp [bloch, pauliU, octPt, Complex.normSq_apply]
  all_goals nlinarith [h2]

/-- Every unit vector `x ∈ S^2 ⊂ ℝ^3` lifts to a unit vector `u ∈ ℂ^2` with `bloch u = x`. -/
theorem exists_unit_bloch (x : Fin 3 → ℝ) (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) :
    ∃ u : Fin 2 → ℂ, (∑ a : Fin 2, Complex.normSq (u a) = 1) ∧ bloch u = x := by
  by_cases hneg : x 2 = -1
  · refine ⟨fun a => match a with | 0 => 0 | 1 => 1, ?_, ?_⟩
    · simp [Fin.sum_univ_two]
    · have h0 : x 0 = 0 := by nlinarith
      have h1 : x 1 = 0 := by nlinarith
      funext i; fin_cases i <;> simp [bloch, h0, h1, hneg]
  · have hpos : 0 < 1 + x 2 := by
      have hle : -1 ≤ x 2 := by nlinarith
      exact lt_of_le_of_ne (by linarith) (by intro he; exact hneg (by linarith))
    let r : ℝ := Real.sqrt ((1 + x 2) / 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr_sq : r ^ 2 = (1 + x 2) / 2 := Real.sq_sqrt (by linarith)
    let u0 : ℂ := (r : ℂ)
    let u1 : ℂ := ⟨x 0 / (2 * r), -(x 1 / (2 * r))⟩
    refine ⟨fun a => match a with | 0 => u0 | 1 => u1, ?_, ?_⟩
    · simp only [Fin.sum_univ_two, u0, u1, Complex.normSq_ofReal, Complex.normSq_mk]
      have h1 : x 0 ^ 2 + x 1 ^ 2 = (1 - x 2) * (1 + x 2) := by nlinarith
      have hr2 : (2 * r) ^ 2 = 2 * (1 + x 2) := by linarith [hr_sq]
      field_simp [hr_pos.ne']
      nlinarith [hr_sq, h1]
    · funext i
      fin_cases i
      · change (2 * (u0 * star u1)).re = x 0
        simp only [u0, u1, Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
        field_simp [hr_pos.ne']; ring
      · change (2 * (u0 * star u1)).im = x 1
        simp only [u0, u1, Complex.star_def, Complex.conj_re, Complex.conj_im,
          Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
          Complex.im_ofNat]
        field_simp [hr_pos.ne']; ring
      · change Complex.normSq u0 - Complex.normSq u1 = x 2
        simp only [u0, u1, Complex.normSq_ofReal, Complex.normSq_mk]
        have h1 : x 0 ^ 2 + x 1 ^ 2 = (1 - x 2) * (1 + x 2) := by nlinarith
        have hr4 : 4 * r ^ 4 = (1 + x 2) ^ 2 := by nlinarith [hr_sq]
        have hr2 : 4 * r ^ 2 = 2 * (1 + x 2) := by linarith [hr_sq]
        field_simp [hr_pos.ne']
        nlinarith [hr4, hr2, h1]

private theorem exists_onb_r3 (e3 : Fin 3 → ℝ) (he3_norm : e3 0 ^ 2 + e3 1 ^ 2 + e3 2 ^ 2 = 1) :
    ∃ e1 e2 : Fin 3 → ℝ,
      (e1 0 ^ 2 + e1 1 ^ 2 + e1 2 ^ 2 = 1) ∧
      (e2 0 ^ 2 + e2 1 ^ 2 + e2 2 ^ 2 = 1) ∧
      (e1 0 * e3 0 + e1 1 * e3 1 + e1 2 * e3 2 = 0) ∧
      (e2 0 * e3 0 + e2 1 * e3 1 + e2 2 * e3 2 = 0) ∧
      (e1 0 * e2 0 + e1 1 * e2 1 + e1 2 * e2 2 = 0) ∧
      (∀ i j : Fin 3, e1 i * e1 j + e2 i * e2 j + e3 i * e3 j = if i = j then 1 else 0) := by
  by_cases hxy : e3 0 ^ 2 + e3 1 ^ 2 = 0
  · have h0 : e3 0 = 0 := by nlinarith
    have h1 : e3 1 = 0 := by nlinarith
    have h2sq : e3 2 * e3 2 = 1 := by nlinarith
    refine ⟨fun i => match i with | 0 => 1 | 1 => 0 | 2 => 0,
            fun i => match i with | 0 => 0 | 1 => 1 | 2 => 0,
            by norm_num, by norm_num, by simp [h0], by simp [h1], by norm_num, ?_⟩
    intro i j; fin_cases i <;> fin_cases j <;> simp [h0, h1, h2sq]
  · have hr_pos : 0 < e3 0 ^ 2 + e3 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hxy)
    let r : ℝ := Real.sqrt (e3 0 ^ 2 + e3 1 ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr hr_pos
    have hrsq : r ^ 2 = e3 0 ^ 2 + e3 1 ^ 2 := Real.sq_sqrt hr_pos.le
    let e1 : Fin 3 → ℝ := fun i => match i with
      | 0 => -e3 1 / r | 1 => e3 0 / r | 2 => 0
    let e2 : Fin 3 → ℝ := fun i => match i with
      | 0 => -(e3 0 * e3 2) / r | 1 => -(e3 1 * e3 2) / r | 2 => r
    refine ⟨e1, e2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [e1]; field_simp [hr.ne']; linarith [hrsq]
    · dsimp [e2]; field_simp [hr.ne']; nlinarith [hrsq, he3_norm]
    · dsimp [e1]; field_simp [hr.ne']; ring
    · dsimp [e2]; field_simp [hr.ne']; linear_combination e3 2 * hrsq
    · dsimp [e1, e2]; field_simp [hr.ne']; ring
    · intro i j
      have hr2_e2 : r ^ 2 + e3 2 ^ 2 = 1 := by linarith only [hrsq, he3_norm]
      fin_cases i <;> fin_cases j
      all_goals
        simp [e1, e2]
      all_goals
        field_simp [hr.ne']
      all_goals first
        | nlinarith [hrsq, he3_norm]
        | linear_combination (e3 0 * e3 1) * hr2_e2

/-- Elementary 3-point circle bound on `S^2`: if `q(x) = a + b · x + xᵀ H x ≥ 0` on `S^2`
with `H` symmetric traceless (`H 0 0 + H 1 1 + H 2 2 = 0`), then `b 0^2 + b 1^2 + b 2^2 ≤ 3 * a^2`. -/
theorem s2_linear_bound (a : ℝ) (b : Fin 3 → ℝ) (H : Fin 3 → Fin 3 → ℝ)
    (hHtr : H 0 0 + H 1 1 + H 2 2 = 0)
    (hq : ∀ x : Fin 3 → ℝ, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 →
      0 ≤ a + (∑ i : Fin 3, b i * x i) + ∑ i : Fin 3, ∑ j : Fin 3, x i * H i j * x j) :
    b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 ≤ 3 * a ^ 2 := by
  by_cases hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 0
  · rw [hb]; nlinarith
  have hbnorm_pos : 0 < b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hb)
  let nb : ℝ := Real.sqrt (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2)
  have hnb_pos : 0 < nb := Real.sqrt_pos.mpr hbnorm_pos
  have hnb_sq : nb ^ 2 = b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 := Real.sq_sqrt hbnorm_pos.le
  let e3 : Fin 3 → ℝ := fun i => b i / nb
  have he3_norm : e3 0 ^ 2 + e3 1 ^ 2 + e3 2 ^ 2 = 1 := by
    dsimp [e3]; field_simp [hnb_pos.ne']; linarith [hnb_sq]
  obtain ⟨e1, e2, he1, he2, h13, h23, h12, hcomp⟩ := exists_onb_r3 e3 he3_norm
  let c : Fin 3 → ℝ := fun m => match m with | 0 => 1 | 1 => -(1 / 2) | 2 => -(1 / 2)
  let s : Fin 3 → ℝ := fun m => match m with | 0 => 0 | 1 => Real.sqrt 3 / 2 | 2 => -(Real.sqrt 3 / 2)
  let t1 : ℝ := Real.sqrt (2 / 3)
  let t3 : ℝ := Real.sqrt (1 / 3)
  have ht1_sq : t1 ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have ht3_sq : t3 ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let p : Fin 3 → Fin 3 → ℝ := fun m i =>
    -t3 * e3 i + t1 * (c m * e1 i + s m * e2 i)
  have hp_unit (m : Fin 3) : p m 0 ^ 2 + p m 1 ^ 2 + p m 2 ^ 2 = 1 := by
    have hcs : c m ^ 2 + s m ^ 2 = 1 := by
      fin_cases m <;> simp [c, s] <;> linear_combination (1 / 4 : ℝ) * h3_sq
    dsimp only [p]
    linear_combination
      t3 ^ 2 * he3_norm + (t1 * c m) ^ 2 * he1 + (t1 * s m) ^ 2 * he2 -
      2 * t3 * t1 * c m * h13 - 2 * t3 * t1 * s m * h23 +
      2 * t1 ^ 2 * c m * s m * h12 + t1 ^ 2 * hcs + ht3_sq + ht1_sq
  have hsum_ge : 0 ≤ ∑ m : Fin 3,
      (a + (∑ i : Fin 3, b i * p m i) + ∑ i : Fin 3, ∑ j : Fin 3, p m i * H i j * p m j) :=
    Finset.sum_nonneg fun m _ => hq (p m) (hp_unit m)
  have hsum_lin : ∑ m : Fin 3, ∑ i : Fin 3, b i * p m i = -3 * t3 * nb := by
    have hb_eq (i : Fin 3) : b i = nb * e3 i := by dsimp [e3]; field_simp [hnb_pos.ne']
    have hm (m : Fin 3) : ∑ i : Fin 3, b i * p m i =
        -t3 * nb + t1 * nb * (c m * (e1 0 * e3 0 + e1 1 * e3 1 + e1 2 * e3 2) +
          s m * (e2 0 * e3 0 + e2 1 * e3 1 + e2 2 * e3 2)) := by
      simp only [Fin.sum_univ_three, hb_eq, p]
      linear_combination -t3 * nb * he3_norm
    simp_rw [hm, h13, h23]
    simp; ring
  have hsum_quad : ∑ m : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, p m i * H i j * p m j = 0 := by
    have hswap :
        (∑ m : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, p m i * H i j * p m j) =
        ∑ i : Fin 3, ∑ j : Fin 3, H i j * (∑ m : Fin 3, p m i * p m j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hswap]
    have hpm (i j : Fin 3) : ∑ m : Fin 3, p m i * p m j = if i = j then 1 else 0 := by
      rw [← hcomp i j, Fin.sum_univ_three]
      dsimp [p, c, s]
      have h1 : t1 ^ 2 * (1 + (-(1 / 2 : ℝ)) ^ 2 + (-(1 / 2 : ℝ)) ^ 2) = 1 := by
        rw [ht1_sq]; norm_num
      have h2 : t1 ^ 2 * (0 ^ 2 + (Real.sqrt 3 / 2) ^ 2 + (-(Real.sqrt 3 / 2)) ^ 2) = 1 := by
        rw [ht1_sq]; linear_combination (1 / 3 : ℝ) * h3_sq
      have h3 : 3 * t3 ^ 2 = 1 := by rw [ht3_sq]; norm_num
      linear_combination (e1 i * e1 j) * h1 + (e2 i * e2 j) * h2 + (e3 i * e3 j) * h3
    simp_rw [hpm]
    simp only [Fin.sum_univ_three, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
      show ¬((0 : Fin 3) = 1) by decide, show ¬((0 : Fin 3) = 2) by decide,
      show ¬((1 : Fin 3) = 0) by decide, show ¬((1 : Fin 3) = 2) by decide,
      show ¬((2 : Fin 3) = 0) by decide, show ¬((2 : Fin 3) = 1) by decide]
    exact hHtr
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, hsum_lin, hsum_quad, add_zero] at hsum_ge
  have ha_ge : t3 * nb ≤ a := by linarith only [hsum_ge]
  have hnn : 0 ≤ t3 * nb := mul_nonneg (Real.sqrt_nonneg _) hnb_pos.le
  have hsq : (t3 * nb) ^ 2 ≤ a ^ 2 := by nlinarith only [ha_ge, hnn]
  have hlhs : 3 * (t3 * nb) ^ 2 = b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 := by
    rw [mul_pow, ht3_sq, hnb_sq]; ring
  linarith only [hsq, hlhs]

/-- On the 6 octahedron points, for any nonnegative quadratic `q(x) = a + b · x + xᵀ H x` (`Tr H = 0`),
`∑_k ((q(x_k) + q(-x_k))/2 - a)^2 ≤ ∑_k q(x_k) q(-x_k)`. -/
theorem oct_p2_le_antipodal (a : ℝ) (b : Fin 3 → ℝ) (H : Fin 3 → Fin 3 → ℝ)
    (hHtr : H 0 0 + H 1 1 + H 2 2 = 0)
    (hq : ∀ x : Fin 3 → ℝ, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 →
      0 ≤ a + (∑ i : Fin 3, b i * x i) + ∑ i : Fin 3, ∑ j : Fin 3, x i * H i j * x j) :
    let q (x : Fin 3 → ℝ) : ℝ :=
      a + (∑ i : Fin 3, b i * x i) + ∑ i : Fin 3, ∑ j : Fin 3, x i * H i j * x j
    ∑ k : Fin 6, ((q (octPt k) + q (octPt (octOpp k))) / 2 - (∑ j : Fin 6, q (octPt j)) / 6) ^ 2 ≤
      ∑ k : Fin 6, q (octPt k) * q (octPt (octOpp k)) := by
  intro q
  have hmean : (∑ j : Fin 6, q (octPt j)) / 6 = a := by
    simp only [q, Fin.sum_univ_six, Fin.sum_univ_three, octPt]
    linarith [hHtr]
  rw [hmean]
  have hdiff :
      (∑ k : Fin 6, q (octPt k) * q (octPt (octOpp k))) -
      (∑ k : Fin 6, ((q (octPt k) + q (octPt (octOpp k))) / 2 - a) ^ 2) =
      6 * a ^ 2 - 2 * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) := by
    simp only [q, Fin.sum_univ_six, Fin.sum_univ_three, octPt, octOpp]
    linear_combination (4 * a) * hHtr
  have hlin := s2_linear_bound a b H hHtr hq
  linarith

/-- Any real-valued homogeneous degree-(2,2) polynomial in `(u, star u)` on `ℂ^2` restricts on the
unit sphere `‖u‖^2 = 1` to a quadratic `a + b · x + xᵀ H x` in `x = bloch u` with `Tr H = 0`. -/
theorem bideg22_is_bloch_quad (C : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ)
    (_hreal : ∀ u : Fin 2 → ℂ, (∑ a : Fin 2, Complex.normSq (u a) = 1) →
      (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ j1 : Fin 2, ∑ j2 : Fin 2,
        C i1 i2 j1 j2 * u i1 * u i2 * star (u j1) * star (u j2)).im = 0)
    (hnn : ∀ u : Fin 2 → ℂ, (∑ a : Fin 2, Complex.normSq (u a) = 1) →
      0 ≤ (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ j1 : Fin 2, ∑ j2 : Fin 2,
        C i1 i2 j1 j2 * u i1 * u i2 * star (u j1) * star (u j2)).re) :
    let val (u : Fin 2 → ℂ) : ℝ :=
      (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ j1 : Fin 2, ∑ j2 : Fin 2,
        C i1 i2 j1 j2 * u i1 * u i2 * star (u j1) * star (u j2)).re
    ∑ k : Fin 6, ((val (pauliU k) + val (pauliU (octOpp k))) / 2 -
        (∑ j : Fin 6, val (pauliU j)) / 6) ^ 2 ≤
      ∑ k : Fin 6, val (pauliU k) * val (pauliU (octOpp k)) := by
  intro val
  -- Express each `u i * star (u j)` as an affine function of `x = bloch u`:
  -- `u 0 * star (u 0) = (1 + x 2) / 2`, `u 1 * star (u 1) = (1 - x 2) / 2`,
  -- `u 0 * star (u 1) = (x 0 + I * x 1) / 2`, `u 1 * star (u 0) = (x 0 - I * x 1) / 2`.
  let aff (i j : Fin 2) (x : Fin 3 → ℝ) : ℂ :=
    match i, j with
    | 0, 0 => ((1 + x 2) / 2 : ℝ)
    | 1, 1 => ((1 - x 2) / 2 : ℝ)
    | 0, 1 => ⟨x 0 / 2, x 1 / 2⟩
    | 1, 0 => ⟨x 0 / 2, -(x 1 / 2)⟩
  have haff_eq (u : Fin 2 → ℂ) (hu : ∑ a : Fin 2, Complex.normSq (u a) = 1) (i j : Fin 2) :
      u i * star (u j) = aff i j (bloch u) := by
    simp only [Fin.sum_univ_two] at hu
    fin_cases i <;> fin_cases j
    · apply Complex.ext
      · simp only [aff, bloch, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        change Complex.normSq (u 0) = (1 + (Complex.normSq (u 0) - Complex.normSq (u 1))) / 2
        linarith only [hu]
      · simp [aff, Complex.mul_conj]
    · apply Complex.ext
      · simp [aff, bloch]
      · simp [aff, bloch]
    · apply Complex.ext
      · simp [aff, bloch]; ring
      · simp [aff, bloch]; ring
    · apply Complex.ext
      · simp only [aff, bloch, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        change Complex.normSq (u 1) = (1 - (Complex.normSq (u 0) - Complex.normSq (u 1))) / 2
        linarith only [hu]
      · simp [aff, Complex.mul_conj]
  -- Coefficient extraction: `aff i j x = c0 i j + ∑ r, c1 i j r * x r`.
  let c0 (i j : Fin 2) : ℂ := match i, j with | 0, 0 => 1 / 2 | 1, 1 => 1 / 2 | _, _ => 0
  let c1 (i j : Fin 2) (r : Fin 3) : ℂ :=
    match i, j, r with
    | 0, 0, 2 => 1 / 2
    | 1, 1, 2 => -(1 / 2)
    | 0, 1, 0 => 1 / 2
    | 0, 1, 1 => Complex.I / 2
    | 1, 0, 0 => 1 / 2
    | 1, 0, 1 => -(Complex.I / 2)
    | _, _, _ => 0
  have haff_lin (i j : Fin 2) (x : Fin 3 → ℝ) :
      aff i j x = c0 i j + ∑ r : Fin 3, c1 i j r * (x r : ℂ) := by
    fin_cases i <;> fin_cases j
    all_goals
      apply Complex.ext <;> simp [aff, c0, c1, Fin.sum_univ_three] <;> ring
  let q0 : ℝ :=
    (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ j1 : Fin 2, ∑ j2 : Fin 2,
      C i1 i2 j1 j2 * c0 i1 j1 * c0 i2 j2).re
  let b : Fin 3 → ℝ := fun r =>
    (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ j1 : Fin 2, ∑ j2 : Fin 2,
      C i1 i2 j1 j2 * (c0 i1 j1 * c1 i2 j2 r + c1 i1 j1 r * c0 i2 j2)).re
  let Q (r s : Fin 3) : ℝ :=
    (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ j1 : Fin 2, ∑ j2 : Fin 2,
      C i1 i2 j1 j2 * c1 i1 j1 r * c1 i2 j2 s).re
  let trQ : ℝ := (Q 0 0 + Q 1 1 + Q 2 2) / 3
  let a : ℝ := q0 + trQ
  let H (r s : Fin 3) : ℝ := Q r s - if r = s then trQ else 0
  have hHtr : H 0 0 + H 1 1 + H 2 2 = 0 := by dsimp [H, trQ]; ring
  have hval_eq (u : Fin 2 → ℂ) (hu : ∑ a : Fin 2, Complex.normSq (u a) = 1) :
      val u = a + (∑ r : Fin 3, b r * bloch u r) +
        ∑ r : Fin 3, ∑ s : Fin 3, bloch u r * H r s * bloch u s := by
    have hbnorm : bloch u 0 ^ 2 + bloch u 1 ^ 2 + bloch u 2 ^ 2 = 1 := by
      simp only [Fin.sum_univ_two] at hu
      simp only [bloch, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
        Complex.conj_im, Complex.normSq_apply, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        sub_zero, add_zero] at hu ⊢
      have hid :
          (2 * ((u 0).re * (u 1).re - (u 0).im * -(u 1).im)) ^ 2 +
          (2 * ((u 0).re * -(u 1).im + (u 0).im * (u 1).re)) ^ 2 +
          ((u 0).re * (u 0).re + (u 0).im * (u 0).im -
            ((u 1).re * (u 1).re + (u 1).im * (u 1).im)) ^ 2 =
          ((u 0).re * (u 0).re + (u 0).im * (u 0).im +
            ((u 1).re * (u 1).re + (u 1).im * (u 1).im)) ^ 2 := by ring
      rw [hid, hu, one_pow]
    have hpoly :
        (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ j1 : Fin 2, ∑ j2 : Fin 2,
          C i1 i2 j1 j2 * u i1 * u i2 * star (u j1) * star (u j2)) =
        (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ j1 : Fin 2, ∑ j2 : Fin 2,
          C i1 i2 j1 j2 * c0 i1 j1 * c0 i2 j2) +
        (∑ r : Fin 3, (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ j1 : Fin 2, ∑ j2 : Fin 2,
          C i1 i2 j1 j2 * (c0 i1 j1 * c1 i2 j2 r + c1 i1 j1 r * c0 i2 j2)) * (bloch u r : ℂ)) +
        ∑ r : Fin 3, ∑ s : Fin 3,
          (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ j1 : Fin 2, ∑ j2 : Fin 2,
            C i1 i2 j1 j2 * c1 i1 j1 r * c1 i2 j2 s) * ((bloch u r : ℂ) * (bloch u s : ℂ)) := by
      have hterm (i1 i2 j1 j2 : Fin 2) :
          C i1 i2 j1 j2 * u i1 * u i2 * star (u j1) * star (u j2) =
          C i1 i2 j1 j2 * c0 i1 j1 * c0 i2 j2 +
          (∑ r : Fin 3, C i1 i2 j1 j2 * (c0 i1 j1 * c1 i2 j2 r + c1 i1 j1 r * c0 i2 j2) *
            (bloch u r : ℂ)) +
          ∑ r : Fin 3, ∑ s : Fin 3,
            C i1 i2 j1 j2 * c1 i1 j1 r * c1 i2 j2 s * ((bloch u r : ℂ) * (bloch u s : ℂ)) := by
        calc C i1 i2 j1 j2 * u i1 * u i2 * star (u j1) * star (u j2)
            = C i1 i2 j1 j2 * (u i1 * star (u j1)) * (u i2 * star (u j2)) := by ring
          _ = C i1 i2 j1 j2 * aff i1 j1 (bloch u) * aff i2 j2 (bloch u) := by
              rw [haff_eq u hu i1 j1, haff_eq u hu i2 j2]
          _ = C i1 i2 j1 j2 * (c0 i1 j1 + ∑ r : Fin 3, c1 i1 j1 r * (bloch u r : ℂ)) *
                (c0 i2 j2 + ∑ s : Fin 3, c1 i2 j2 s * (bloch u s : ℂ)) := by
              rw [haff_lin, haff_lin]
          _ = _ := by
              simp only [Fin.sum_univ_three]
              ring
      have hcomm_sum4 : ∀ (F : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 3 → ℂ),
          (∑ i1, ∑ i2, ∑ j1, ∑ j2, ∑ r : Fin 3, F i1 i2 j1 j2 r) =
          ∑ r : Fin 3, ∑ i1, ∑ i2, ∑ j1, ∑ j2, F i1 i2 j1 j2 r := fun F => by
        simp_rw [Fin.sum_univ_three, Finset.sum_add_distrib]
      have hcomm_sum42 : ∀ (F : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 3 → Fin 3 → ℂ),
          (∑ i1, ∑ i2, ∑ j1, ∑ j2, ∑ r : Fin 3, ∑ s : Fin 3, F i1 i2 j1 j2 r s) =
          ∑ r : Fin 3, ∑ s : Fin 3, ∑ i1, ∑ i2, ∑ j1, ∑ j2, F i1 i2 j1 j2 r s := fun F => by
        simp_rw [Fin.sum_univ_three, Finset.sum_add_distrib]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [hcomm_sum4, hcomm_sum42]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        simp_rw [← Finset.sum_mul]
      · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        simp_rw [← Finset.sum_mul]
    have hre := congrArg Complex.re hpoly
    have hmul_ofReal (z : ℂ) (r : ℝ) : (z * (r : ℂ)).re = z.re * r := by simp
    conv_rhs at hre =>
      simp only [Complex.add_re, Complex.re_sum, ← Complex.ofReal_mul, hmul_ofReal]
    change val u = _
    dsimp only [val]
    rw [hre]
    have hq0_eq : ∑ x, ∑ x_1, ∑ x_2, ∑ i, (C x x_1 x_2 i * c0 x x_2 * c0 x_1 i).re = q0 := by
      dsimp only [q0]; simp only [Complex.re_sum]
    have hb_eq (x : Fin 3) : ∑ x_1, ∑ x_2, ∑ x_3, ∑ i,
        (C x_1 x_2 x_3 i * (c0 x_1 x_3 * c1 x_2 i x + c1 x_1 x_3 x * c0 x_2 i)).re = b x := by
      dsimp only [b]; simp only [Complex.re_sum]
    have hQ_eq (x y : Fin 3) : ∑ x_2, ∑ x_3, ∑ x_4, ∑ i,
        (C x_2 x_3 x_4 i * c1 x_2 x_4 x * c1 x_3 i y).re = Q x y := by
      dsimp only [Q]; simp only [Complex.re_sum]
    simp_rw [hq0_eq, hb_eq, hQ_eq]
    dsimp only [a, H, trQ]
    simp only [Fin.sum_univ_three, ↓reduceIte, Fin.reduceEq]
    linear_combination ((Q 0 0 + Q 1 1 + Q 2 2) / 3) * hbnorm
  have hq_nn : ∀ x : Fin 3 → ℝ, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 →
      0 ≤ a + (∑ r : Fin 3, b r * x r) + ∑ r : Fin 3, ∑ s : Fin 3, x r * H r s * x s := by
    intro x hx
    obtain ⟨u, hu, hbx⟩ := exists_unit_bloch x hx
    rw [← hbx, ← hval_eq u hu]
    exact hnn u hu
  have hpauli_norm (k : Fin 6) : ∑ a : Fin 2, Complex.normSq (pauliU k a) = 1 := by
    have h := congrArg Complex.re (pauliU_norm k)
    simpa only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.one_re] using h
  have hval_oct (k : Fin 6) :
      val (pauliU k) = a + (∑ r : Fin 3, b r * octPt k r) +
        ∑ r : Fin 3, ∑ s : Fin 3, octPt k r * H r s * octPt k s := by
    rw [hval_eq (pauliU k) (hpauli_norm k), pauliU_bloch k]
  simp_rw [hval_oct]
  exact oct_p2_le_antipodal a b H hHtr hq_nn

/-! ## Section 2: Exterior Product Operator `F(g)` and Bidegree-(2,2) Matrix Bound -/

/-- Exterior product operator `F(g) : ℂ^{N × M} → ℂ^{M × M}` sending `φ ↦ (v_ψ(g) ∧ v_φ(g)) / √2`,
where `v_φ(g)_j = ∑_i star(g_i) φ_{(i, j)}`. -/
noncomputable def extF {N M : ℕ} (psi : Fin N × Fin M → ℂ) (g : Fin N → ℂ) :
    Matrix (Fin M × Fin M) (Fin N × Fin M) ℂ :=
  fun r q =>
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
      ((∑ i : Fin N, star (g i) * psi (i, r.1)) * (if q.2 = r.2 then star (g q.1) else 0) -
       (∑ i : Fin N, star (g i) * psi (i, r.2)) * (if q.2 = r.1 then star (g q.1) else 0))

/-- Range of `F(g)ᴴ` consists of product vectors `g ⊗ b` orthogonal to `ψ`. -/
theorem extF_conjTranspose_mulVec_prod_orth {N M : ℕ}
    (psi : Fin N × Fin M → ℂ) (g : Fin N → ℂ) (w : Fin M × Fin M → ℂ) :
    ∃ b : Fin M → ℂ,
      (extF psi g)ᴴ.mulVec w = (fun q => g q.1 * b q.2) ∧
      (star (fun q : Fin N × Fin M => g q.1 * b q.2) ⬝ᵥ psi) = 0 := by
  let vpsi (j : Fin M) : ℂ := ∑ i : Fin N, star (g i) * psi (i, j)
  let b (j : Fin M) : ℂ :=
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ∑ j1 : Fin M, (w (j1, j) - w (j, j1)) * star (vpsi j1)
  refine ⟨b, ?_, ?_⟩
  · funext ⟨i, j⟩
    simp only [mulVec, dotProduct, conjTranspose_apply, extF, Fintype.sum_prod_type, b, vpsi]
    simp only [star_mul, star_sub, star_inv_sqrt2, mul_sub, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum]
    have h1 :
        ∑ r1 : Fin M, ∑ r2 : Fin M,
          star (if j = r2 then star (g i) else 0) * star (∑ k : Fin N, star (g k) * psi (k, r1)) *
            ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * w (r1, r2) =
        ∑ r1 : Fin M,
          g i * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (w (r1, j) * star (∑ k : Fin N, star (g k) * psi (k, r1)))) := by
      refine Finset.sum_congr rfl fun r1 _ => ?_
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, star_star]; ring
      · intro r2 _ hr2; simp [Ne.symm hr2]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h2 :
        ∑ r1 : Fin M, ∑ r2 : Fin M,
          star (if j = r1 then star (g i) else 0) * star (∑ k : Fin N, star (g k) * psi (k, r2)) *
            ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * w (r1, r2) =
        ∑ r2 : Fin M,
          g i * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (w (j, r2) * star (∑ k : Fin N, star (g k) * psi (k, r2)))) := by
      rw [Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun r2 _ => by simp only [↓reduceIte, star_star]; ring
      · intro r1 _ hr1; refine Finset.sum_eq_zero fun r2 _ => by simp [Ne.symm hr1]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [h1, h2]
  · simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_mul]
    have hpull :
        ∑ i : Fin N, ∑ j : Fin M, star (b j) * star (g i) * psi (i, j) =
        ∑ j : Fin M, star (b j) * vpsi j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [vpsi]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpull]
    simp only [b, star_mul, star_inv_sqrt2, star_sum, star_sub, star_star, Finset.sum_mul,
      Finset.mul_sum]
    have hanti :
        ∑ j : Fin M, ∑ j1 : Fin M,
          (vpsi j1 * (star (w (j1, j)) - star (w (j, j1)))) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * vpsi j =
        -(∑ j : Fin M, ∑ j1 : Fin M,
          (vpsi j1 * (star (w (j1, j)) - star (w (j, j1)))) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * vpsi j) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j1 _ => by ring
    have h2 : (2 : ℂ) * ∑ j : Fin M, ∑ j1 : Fin M,
        (vpsi j1 * (star (w (j1, j)) - star (w (j, j1)))) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * vpsi j = 0 := by
      linear_combination hanti
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Positivity of `L(g) = F(g) Z F(g)ᴴ`. -/
private lemma conj_mul_eq_normSq (z : ℂ) :
    (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]

theorem extL_posSemidef {N M : ℕ} (psi : Fin N × Fin M → ℂ)
    {Z : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ}
    (hZh : Z.IsHermitian)
    (hZcond : ∀ (a : Fin N → ℂ) (b : Fin M → ℂ),
      (star (fun q : Fin N × Fin M => a q.1 * b q.2) ⬝ᵥ psi) = 0 →
      0 ≤ (star (fun q : Fin N × Fin M => a q.1 * b q.2) ⬝ᵥ
            Z.mulVec (fun q => a q.1 * b q.2)).re)
    (g : Fin N → ℂ) :
    (extF psi g * Z * (extF psi g)ᴴ).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      conjTranspose_conjTranspose, hZh.eq, ← Matrix.mul_assoc]
  · intro w
    obtain ⟨b, hb_eq, hb_orth⟩ := extF_conjTranspose_mulVec_prod_orth psi g w
    have hquad : star w ⬝ᵥ (extF psi g * Z * (extF psi g)ᴴ).mulVec w =
        star (fun q => g q.1 * b q.2) ⬝ᵥ Z.mulVec (fun q => g q.1 * b q.2) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hb_eq]
      congr 1
      rw [← hb_eq, star_mulVec, conjTranspose_conjTranspose]
    rw [hquad]
    have hreal : (star (fun q => g q.1 * b q.2) ⬝ᵥ Z.mulVec (fun q => g q.1 * b q.2)).im = 0 := by
      set u : Fin N × Fin M → ℂ := fun q => g q.1 * b q.2
      have hconj : (starRingEnd ℂ) (star u ⬝ᵥ Z.mulVec u) = star u ⬝ᵥ Z.mulVec u := by
        simp only [dotProduct, mulVec, map_sum, map_mul, Pi.star_apply, Complex.star_def,
          starRingEnd_self_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have h := congrFun (congrFun hZh.eq p) q
        simp only [conjTranspose_apply, Complex.star_def] at h
        rw [← h]; ring
      have him := congrArg Complex.im hconj
      simp only [Complex.conj_im] at him
      linarith
    exact Complex.nonneg_iff.mpr ⟨hZcond g b hb_orth, hreal.symm⟩

/-- Exact Gram expectation `G_+ = E_g[ F(g)ᴴ F(g) ] = 1 - Π + Π_A ⊗ 1 - 1 ⊗ Π_B`. -/
noncomputable def Gplus {N M : ℕ} (psi : Fin N × Fin M → ℂ) :
    Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ :=
  let Pi : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ := vecMulVec psi (star psi)
  let PiA : Matrix (Fin N) (Fin N) ℂ := fun i k => ∑ j : Fin M, psi (i, j) * star (psi (k, j))
  let PiB : Matrix (Fin M) (Fin M) ℂ := fun j l => ∑ i : Fin N, psi (i, j) * star (psi (i, l))
  (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) - Pi +
    PiA ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ) - (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ PiB

theorem expect_extF_conj_mul {N M : ℕ} (psi : Fin N × Fin M → ℂ)
    (hpsi : (star psi ⬝ᵥ psi).re = 1) (p q : Fin N × Fin M) :
    Wick4.expect (fun s : Wick4.Sample (Fin N) =>
      ((extF psi (Wick4.vec s))ᴴ * extF psi (Wick4.vec s)) p q) =
      Gplus psi p q := by
  have hnorm_psi : ∑ i : Fin N, ∑ j : Fin M, psi (i, j) * star (psi (i, j)) = 1 := by
    have h1 : star psi ⬝ᵥ psi = 1 := by
      apply Complex.ext
      · simpa using hpsi
      · simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def,
          conj_mul_eq_normSq, Complex.ofReal_im, Complex.one_im, Finset.sum_const_zero]
    rw [← h1]
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  -- Expand `((F g)ᴴ F g) p q` as a degree-(2,2) polynomial in `g`.
  have hexp (g : Fin N → ℂ) :
      ((extF psi g)ᴴ * extF psi g) p q =
      ∑ i1 : Fin N, ∑ i2 : Fin N, ∑ j : Fin M,
        (g p.1 * g i1 * star (g q.1) * star (g i2)) *
          ((if p.2 = q.2 then psi (i2, j) * star (psi (i1, j)) else 0) -
           (if q.2 = j then psi (i2, p.2) * star (psi (i1, j)) else 0)) := by
    have h2 := inv_sqrt2_mul_self_c
    have hs := star_inv_sqrt2
    simp only [Matrix.mul_apply, conjTranspose_apply, extF, Fintype.sum_prod_type, star_mul,
      star_sub, hs, star_sum, star_star]
    -- Compute `∑ r1 r2, (1/2) * (A r1 r2 - B r1 r2) * (C r1 r2 - D r1 r2)` via symmetry in `r1 ↔ r2`.
    have hsym_step :
        ∑ r1 : Fin M, ∑ r2 : Fin M,
          ((star (if p.2 = r2 then star (g p.1) else 0) *
              (∑ i1 : Fin N, star (psi (i1, r1)) * g i1) -
            star (if p.2 = r1 then star (g p.1) else 0) *
              (∑ i1 : Fin N, star (psi (i1, r2)) * g i1)) *
            ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
          (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
            ((∑ i2 : Fin N, star (g i2) * psi (i2, r1)) *
                (if q.2 = r2 then star (g q.1) else 0) -
              (∑ i2 : Fin N, star (g i2) * psi (i2, r2)) *
                (if q.2 = r1 then star (g q.1) else 0))) =
        ∑ r1 : Fin M, ∑ r2 : Fin M,
          (2 : ℂ)⁻¹ *
            ((if p.2 = r2 then g p.1 else 0) * (if q.2 = r2 then star (g q.1) else 0) *
                (∑ i1 : Fin N, g i1 * star (psi (i1, r1))) *
                (∑ i2 : Fin N, star (g i2) * psi (i2, r1)) +
             (if p.2 = r1 then g p.1 else 0) * (if q.2 = r1 then star (g q.1) else 0) *
                (∑ i1 : Fin N, g i1 * star (psi (i1, r2))) *
                (∑ i2 : Fin N, star (g i2) * psi (i2, r2)) -
             (if p.2 = r2 then g p.1 else 0) * (if q.2 = r1 then star (g q.1) else 0) *
                (∑ i1 : Fin N, g i1 * star (psi (i1, r1))) *
                (∑ i2 : Fin N, star (g i2) * psi (i2, r2)) -
             (if p.2 = r1 then g p.1 else 0) * (if q.2 = r2 then star (g q.1) else 0) *
                (∑ i1 : Fin N, g i1 * star (psi (i1, r2))) *
                (∑ i2 : Fin N, star (g i2) * psi (i2, r1))) := by
      refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
      have hite (a b : Fin M) : star (if a = b then star (g p.1) else 0) = if a = b then g p.1 else 0 := by
        split_ifs <;> simp
      have hflip (r : Fin M) :
          ∑ i1 : Fin N, star (psi (i1, r)) * g i1 = ∑ i1 : Fin N, g i1 * star (psi (i1, r)) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hite, hite, hflip, hflip]
      linear_combination
        ((if p.2 = r2 then g p.1 else 0) * (∑ i1, g i1 * star (psi (i1, r1))) -
         (if p.2 = r1 then g p.1 else 0) * (∑ i1, g i1 * star (psi (i1, r2)))) *
        ((∑ i2, star (g i2) * psi (i2, r1)) * (if q.2 = r2 then star (g q.1) else 0) -
         (∑ i2, star (g i2) * psi (i2, r2)) * (if q.2 = r1 then star (g q.1) else 0)) * h2
    rw [hsym_step]
    simp_rw [← Finset.mul_sum]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hA :
        (∑ r1 : Fin M, ∑ r2 : Fin M,
          (if p.2 = r2 then g p.1 else 0) * (if q.2 = r2 then star (g q.1) else 0) *
            (∑ i1 : Fin N, g i1 * star (psi (i1, r1))) *
            (∑ i2 : Fin N, star (g i2) * psi (i2, r1))) =
        ∑ r1 : Fin M, ∑ r2 : Fin M,
          (if p.2 = r1 then g p.1 else 0) * (if q.2 = r1 then star (g q.1) else 0) *
            (∑ i1 : Fin N, g i1 * star (psi (i1, r2))) *
            (∑ i2 : Fin N, star (g i2) * psi (i2, r2)) := Finset.sum_comm
    have hB :
        (∑ r1 : Fin M, ∑ r2 : Fin M,
          (if p.2 = r2 then g p.1 else 0) * (if q.2 = r1 then star (g q.1) else 0) *
            (∑ i1 : Fin N, g i1 * star (psi (i1, r1))) *
            (∑ i2 : Fin N, star (g i2) * psi (i2, r2))) =
        ∑ r1 : Fin M, ∑ r2 : Fin M,
          (if p.2 = r1 then g p.1 else 0) * (if q.2 = r2 then star (g q.1) else 0) *
            (∑ i1 : Fin N, g i1 * star (psi (i1, r2))) *
            (∑ i2 : Fin N, star (g i2) * psi (i2, r1)) := Finset.sum_comm
    rw [← hA, ← hB]
    have h2inv : ∀ x y : ℂ, (2 : ℂ)⁻¹ * (x + x - y - y) = x - y := fun x y => by ring
    rw [h2inv]
    have hX :
        ∑ r1 : Fin M, ∑ r2 : Fin M,
          (if p.2 = r2 then g p.1 else 0) * (if q.2 = r2 then star (g q.1) else 0) *
            (∑ i1 : Fin N, g i1 * star (psi (i1, r1))) *
            (∑ i2 : Fin N, star (g i2) * psi (i2, r1)) =
        ∑ i1 : Fin N, ∑ i2 : Fin N, ∑ j : Fin M,
          (g p.1 * g i1 * star (g q.1) * star (g i2)) *
            (if p.2 = q.2 then psi (i2, j) * star (psi (i1, j)) else 0) := by
      have h1 (r1 : Fin M) :
          ∑ r2 : Fin M,
            (if p.2 = r2 then g p.1 else 0) * (if q.2 = r2 then star (g q.1) else 0) *
              (∑ i1 : Fin N, g i1 * star (psi (i1, r1))) *
              (∑ i2 : Fin N, star (g i2) * psi (i2, r1)) =
          ∑ i1 : Fin N, ∑ i2 : Fin N,
            (g p.1 * g i1 * star (g q.1) * star (g i2)) *
              (if p.2 = q.2 then psi (i2, r1) * star (psi (i1, r1)) else 0) := by
        rw [Finset.sum_eq_single p.2]
        · by_cases hpq : p.2 = q.2
          · simp only [hpq, ↓reduceIte]
            conv_lhs => arg 1; rw [Finset.mul_sum]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i2 _ => by ring
          · simp [hpq, Ne.symm hpq]
        · intro r2 _ hr2; simp [Ne.symm hr2]
        · intro h; exact absurd (Finset.mem_univ p.2) h
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i1 _ => Finset.sum_comm
    have hY :
        ∑ r1 : Fin M, ∑ r2 : Fin M,
          (if p.2 = r2 then g p.1 else 0) * (if q.2 = r1 then star (g q.1) else 0) *
            (∑ i1 : Fin N, g i1 * star (psi (i1, r1))) *
            (∑ i2 : Fin N, star (g i2) * psi (i2, r2)) =
        ∑ i1 : Fin N, ∑ i2 : Fin N, ∑ j : Fin M,
          (g p.1 * g i1 * star (g q.1) * star (g i2)) *
            (if q.2 = j then psi (i2, p.2) * star (psi (i1, j)) else 0) := by
      have h1 (r1 : Fin M) :
          ∑ r2 : Fin M,
            (if p.2 = r2 then g p.1 else 0) * (if q.2 = r1 then star (g q.1) else 0) *
              (∑ i1 : Fin N, g i1 * star (psi (i1, r1))) *
              (∑ i2 : Fin N, star (g i2) * psi (i2, r2)) =
          ∑ i1 : Fin N, ∑ i2 : Fin N,
            (g p.1 * g i1 * star (g q.1) * star (g i2)) *
              (if q.2 = r1 then psi (i2, p.2) * star (psi (i1, r1)) else 0) := by
        rw [Finset.sum_eq_single p.2]
        · by_cases hqr : q.2 = r1
          · simp only [hqr, ↓reduceIte]
            conv_lhs => arg 1; rw [Finset.mul_sum]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i2 _ => by ring
          · simp [hqr]
        · intro r2 _ hr2; simp [Ne.symm hr2]
        · intro h; exact absurd (Finset.mem_univ p.2) h
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i1 _ => Finset.sum_comm
    rw [hX, hY, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i1 _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i2 _ => ?_
    rw [← Finset.sum_sub_distrib]
    conv_rhs => rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hcomm (s : Wick4.Sample (Fin N)) :
      ((extF psi (Wick4.vec s))ᴴ * extF psi (Wick4.vec s)) p q =
      ∑ i1 : Fin N, ∑ i2 : Fin N, ∑ j : Fin M,
        ((if p.2 = q.2 then psi (i2, j) * star (psi (i1, j)) else 0) -
         (if q.2 = j then psi (i2, p.2) * star (psi (i1, j)) else 0)) *
        (Wick4.vec s p.1 * Wick4.vec s i1 * star (Wick4.vec s q.1) * star (Wick4.vec s i2)) := by
    rw [hexp]
    refine Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ =>
      Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp_rw [hcomm, Wick4.expect_sum, Wick4.expect_mul_left, Wick4.wick2]
  simp_rw [mul_add, Finset.sum_add_distrib]
  -- Pairing 1: `p.1 = q.1 ∧ i1 = i2`.
  have hP1 :
      ∑ i1 : Fin N, ∑ i2 : Fin N, ∑ j : Fin M,
        ((if p.2 = q.2 then psi (i2, j) * star (psi (i1, j)) else 0) -
         (if q.2 = j then psi (i2, p.2) * star (psi (i1, j)) else 0)) *
        (if p.1 = q.1 ∧ i1 = i2 then 1 else 0) =
      (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) p q -
        ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ
          (fun j l : Fin M => ∑ i : Fin N, psi (i, j) * star (psi (i, l)))) p q := by
    by_cases hpq1 : p.1 = q.1
    · have h1 (i1 : Fin N) :
          ∑ i2 : Fin N, ∑ j : Fin M,
            ((if p.2 = q.2 then psi (i2, j) * star (psi (i1, j)) else 0) -
             (if q.2 = j then psi (i2, p.2) * star (psi (i1, j)) else 0)) *
            (if p.1 = q.1 ∧ i1 = i2 then 1 else 0) =
          (if p.2 = q.2 then ∑ j : Fin M, psi (i1, j) * star (psi (i1, j)) else 0) -
            psi (i1, p.2) * star (psi (i1, q.2)) := by
        rw [Finset.sum_eq_single i1]
        · simp only [hpq1, true_and, ↓reduceIte, mul_one, Finset.sum_sub_distrib]
          congr 1
          · by_cases hpq2 : p.2 = q.2 <;> simp [hpq2]
          · rw [Finset.sum_eq_single q.2]
            · simp
            · intro j _ hj; simp [Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ q.2) h
        · intro i2 _ hi2; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi2]
        · intro h; exact absurd (Finset.mem_univ i1) h
      simp_rw [h1, Finset.sum_sub_distrib]
      have hfirst : (∑ i1 : Fin N, if p.2 = q.2 then ∑ j : Fin M, psi (i1, j) * star (psi (i1, j)) else 0) =
          (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) p q := by
        by_cases hpq2 : p.2 = q.2
        · have hpq : p = q := Prod.ext hpq1 hpq2
          simp only [hpq2, ↓reduceIte, hnorm_psi]
          rw [hpq, Matrix.one_apply_eq]
        · have hpq : p ≠ q := fun h => hpq2 (congrArg Prod.snd h)
          simp only [hpq2, ↓reduceIte, Finset.sum_const_zero, Matrix.one_apply_ne hpq]
      rw [hfirst]
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      dsimp only at hpq1
      congr 1
      dsimp only [Matrix.kroneckerMap, Matrix.of_apply]
      rw [hpq1, Matrix.one_apply_eq, one_mul]
    · have hpq : p ≠ q := fun h => hpq1 (congrArg Prod.fst h)
      have hzero :
          ∑ i1 : Fin N, ∑ i2 : Fin N, ∑ j : Fin M,
            ((if p.2 = q.2 then psi (i2, j) * star (psi (i1, j)) else 0) -
             (if q.2 = j then psi (i2, p.2) * star (psi (i1, j)) else 0)) *
            (if p.1 = q.1 ∧ i1 = i2 then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [hpq1]
      rw [hzero]
      rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
      dsimp only [Matrix.kroneckerMap, Matrix.of_apply]
      simp only [Matrix.one_apply_ne hpq, Matrix.one_apply_ne hpq1, zero_mul, sub_zero]
  -- Pairing 2: `p.1 = i2 ∧ i1 = q.1`.
  have hP2 :
      ∑ i1 : Fin N, ∑ i2 : Fin N, ∑ j : Fin M,
        ((if p.2 = q.2 then psi (i2, j) * star (psi (i1, j)) else 0) -
         (if q.2 = j then psi (i2, p.2) * star (psi (i1, j)) else 0)) *
        (if p.1 = i2 ∧ i1 = q.1 then 1 else 0) =
      ((fun i k : Fin N => ∑ j : Fin M, psi (i, j) * star (psi (k, j))) ⊗ₖ
        (1 : Matrix (Fin M) (Fin M) ℂ)) p q -
      (vecMulVec psi (star psi)) p q := by
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    rw [Finset.sum_eq_single q1]
    · rw [Finset.sum_eq_single p1]
      · dsimp only [Matrix.kroneckerMap, Matrix.of_apply]
        simp only [and_self, ↓reduceIte, mul_one, Finset.sum_sub_distrib,
          vecMulVec_apply, Pi.star_apply]
        congr 1
        · by_cases hpq2 : p2 = q2
          · rw [hpq2]; simp only [↓reduceIte, Matrix.one_apply_eq, mul_one]
          · simp only [hpq2, ↓reduceIte, Finset.sum_const_zero, Matrix.one_apply_ne hpq2, mul_zero]
        · rw [Finset.sum_eq_single q2]
          · simp
          · intro j _ hj; simp [Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ q2) h
      · intro i2 _ hi2; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hi2]
      · intro h; exact absurd (Finset.mem_univ p1) h
    · intro i1 _ hi1
      refine Finset.sum_eq_zero fun i2 _ => Finset.sum_eq_zero fun j _ => by simp [hi1]
    · intro h; exact absurd (Finset.mem_univ q1) h
  rw [hP1, hP2]
  simp only [Gplus, Matrix.sub_apply, Matrix.add_apply]
  ring

private noncomputable def extL {N M : ℕ} (psi : Fin N × Fin M → ℂ)
    (Z : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) (g : Fin N → ℂ) :
    Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ :=
  extF psi g * Z * (extF psi g)ᴴ

private noncomputable def extMmat {N M : ℕ} (psi : Fin N × Fin M → ℂ)
    (Z : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) :
    Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ :=
  fun r1 r2 => Wick4.expect (fun s : Wick4.Sample (Fin N) => extL psi Z (Wick4.vec s) r1 r2)

private noncomputable def linG {N : ℕ} (st : Wick4.Sample (Fin 2 × Fin N)) (u : Fin 2 → ℂ) (i : Fin N) : ℂ :=
  u 0 * Wick4.vec st (0, i) + u 1 * Wick4.vec st (1, i)

private noncomputable def extK {N M : ℕ} (psi : Fin N × Fin M → ℂ)
    (r : Fin M × Fin M) (q : Fin N × Fin M) (i1 i2 : Fin N) : ℂ :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
    (psi (i1, r.1) * (if q.2 = r.2 ∧ q.1 = i2 then 1 else 0) -
     psi (i1, r.2) * (if q.2 = r.1 ∧ q.1 = i2 then 1 else 0))

private def crossCard (σ : Equiv.Perm (Fin 4)) : ℕ :=
  (if (σ 0).val ≥ 2 then 1 else 0) + (if (σ 1).val ≥ 2 then 1 else 0)

private noncomputable def extCoeff {N M : ℕ} (psi : Fin N × Fin M → ℂ)
    (Z : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (m : ℕ) (r1 s1 r2 s2 : Fin M × Fin M) : ℂ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => crossCard σ = m),
    ∑ p1 : Fin N × Fin M, ∑ q1 : Fin N × Fin M, ∑ p2 : Fin N × Fin M, ∑ q2 : Fin N × Fin M,
      ∑ i0 : Fin N, ∑ i1 : Fin N, ∑ i2 : Fin N, ∑ i3 : Fin N,
      ∑ j0 : Fin N, ∑ j1 : Fin N, ∑ j2 : Fin N, ∑ j3 : Fin N,
        (extK psi r1 p1 j0 j1 * Z p1 q1 * star (extK psi s1 q1 i0 i1) *
         (extK psi r2 p2 j2 j3 * Z p2 q2 * star (extK psi s2 q2 i2 i3))) *
        ∏ t : Fin 4,
          (if (![i0, i1, i2, i3] t) = (![j0, j1, j2, j3] (σ t)) then (1 : ℂ) else 0)

private theorem sum6_mul_sum6 {α1 α2 α3 α4 α5 α6 β1 β2 β3 β4 β5 β6 : Type*}
    [Fintype α1] [Fintype α2] [Fintype α3] [Fintype α4] [Fintype α5] [Fintype α6]
    [Fintype β1] [Fintype β2] [Fintype β3] [Fintype β4] [Fintype β5] [Fintype β6]
    (f : α1 → α2 → α3 → α4 → α5 → α6 → ℂ)
    (g : β1 → β2 → β3 → β4 → β5 → β6 → ℂ) :
    (∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5, ∑ a6, f a1 a2 a3 a4 a5 a6) *
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6, g b1 b2 b3 b4 b5 b6) =
    ∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5, ∑ a6,
    ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, ∑ b6,
      f a1 a2 a3 a4 a5 a6 * g b1 b2 b3 b4 b5 b6 := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.mul_sum _ _ _

private theorem sum5_mul_sum5 {α1 α2 α3 α4 α5 β1 β2 β3 β4 β5 : Type*}
    [Fintype α1] [Fintype α2] [Fintype α3] [Fintype α4] [Fintype α5]
    [Fintype β1] [Fintype β2] [Fintype β3] [Fintype β4] [Fintype β5]
    (f : α1 → α2 → α3 → α4 → α5 → ℂ)
    (g : β1 → β2 → β3 → β4 → β5 → ℂ) :
    (∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5, f a1 a2 a3 a4 a5) *
    (∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5, g b1 b2 b3 b4 b5) =
    ∑ a1, ∑ a2, ∑ a3, ∑ a4, ∑ a5,
    ∑ b1, ∑ b2, ∑ b3, ∑ b4, ∑ b5,
      f a1 a2 a3 a4 a5 * g b1 b2 b3 b4 b5 := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.mul_sum _ _ _

private theorem wick_quad_expect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    Wick4.expect (fun y : Wick4.Sample ι =>
      (star (Wick4.vec y) ⬝ᵥ A.mulVec (Wick4.vec y)) *
      (star (Wick4.vec y) ⬝ᵥ B.mulVec (Wick4.vec y))) =
    A.trace * B.trace + (A * B).trace := by
  have hrew (y : Wick4.Sample ι) :
      (star (Wick4.vec y) ⬝ᵥ A.mulVec (Wick4.vec y)) *
      (star (Wick4.vec y) ⬝ᵥ B.mulVec (Wick4.vec y)) =
      ∑ r1 : ι, ∑ s1 : ι, ∑ r2 : ι, ∑ s2 : ι,
        (A r1 s1 * B r2 s2) *
        (Wick4.vec y s1 * Wick4.vec y s2 * star (Wick4.vec y r1) * star (Wick4.vec y r2)) := by
    simp only [dotProduct, mulVec, Pi.star_apply]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r1 _ => ?_
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s1 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r2 _ => ?_
    conv_lhs => arg 2; rw [Finset.mul_sum]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s2 _ => by ring
  simp_rw [hrew, Wick4.expect_sum, Wick4.expect_mul_left, Wick4.wick2, mul_add,
    Finset.sum_add_distrib]
  congr 1
  · rw [Matrix.trace, Matrix.trace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r1 _ => ?_
    rw [Finset.sum_eq_single r1]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r2 _ => ?_
      rw [Finset.sum_eq_single r2]
      · simp
      · intro s2 _ hs2; simp [hs2]
      · intro h; exact absurd (Finset.mem_univ r2) h
    · intro s1 _ hs1; refine Finset.sum_eq_zero fun r2 _ => Finset.sum_eq_zero fun s2 _ => by simp [hs1]
    · intro h; exact absurd (Finset.mem_univ r1) h
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r2 _ => ?_
    rw [Finset.sum_eq_single r2]
    · rw [Finset.sum_eq_single r1]
      · simp
      · intro s2 _ hs2; simp [hs2]
      · intro h; exact absurd (Finset.mem_univ r1) h
    · intro s1 _ hs1; refine Finset.sum_eq_zero fun s2 _ => by simp [hs1]
    · intro h; exact absurd (Finset.mem_univ r2) h

private theorem extF_eq_sum_extK {N M : ℕ} (psi : Fin N × Fin M → ℂ)
    (g : Fin N → ℂ) (r : Fin M × Fin M) (q : Fin N × Fin M) :
    extF psi g r q = ∑ i1 : Fin N, ∑ i2 : Fin N, extK psi r q i1 i2 * (star (g i1) * star (g i2)) := by
  simp only [extF, extK]
  have h1 (a b : Fin M) :
      ∑ i1 : Fin N, ∑ i2 : Fin N,
        (psi (i1, a) * (if q.2 = b ∧ q.1 = i2 then (1 : ℂ) else 0)) *
          (star (g i1) * star (g i2)) =
      (∑ i1 : Fin N, star (g i1) * psi (i1, a)) * (if q.2 = b then star (g q.1) else 0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i1 _ => ?_
    rw [Finset.sum_eq_single q.1]
    · by_cases hqb : q.2 = b
      · simp only [hqb, true_and, ↓reduceIte, mul_one]; ring
      · simp [hqb]
    · intro i2 _ hi2; simp [Ne.symm hi2]
    · intro h; exact absurd (Finset.mem_univ q.1) h
  have hsplit :
      ∑ i1 : Fin N, ∑ i2 : Fin N,
        (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
          (psi (i1, r.1) * (if q.2 = r.2 ∧ q.1 = i2 then 1 else 0) -
           psi (i1, r.2) * (if q.2 = r.1 ∧ q.1 = i2 then 1 else 0))) *
          (star (g i1) * star (g i2)) =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
        ((∑ i1 : Fin N, ∑ i2 : Fin N,
            (psi (i1, r.1) * (if q.2 = r.2 ∧ q.1 = i2 then 1 else 0)) * (star (g i1) * star (g i2))) -
         (∑ i1 : Fin N, ∑ i2 : Fin N,
            (psi (i1, r.2) * (if q.2 = r.1 ∧ q.1 = i2 then 1 else 0)) * (star (g i1) * star (g i2)))) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i1 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i2 _ => by ring
  rw [hsplit, h1 r.1 r.2, h1 r.2 r.1]

private theorem gplus_eq_extK {N M : ℕ} (psi : Fin N × Fin M → ℂ)
    (hpsi : (star psi ⬝ᵥ psi).re = 1) (p q : Fin N × Fin M) :
    Gplus psi p q =
    ∑ r : Fin M × Fin M, ∑ i1 : Fin N, ∑ i2 : Fin N, ∑ j1 : Fin N, ∑ j2 : Fin N,
      (star (extK psi r p i1 i2) * extK psi r q j1 j2) *
        ((if i1 = j1 ∧ i2 = j2 then 1 else 0) + (if i1 = j2 ∧ i2 = j1 then 1 else 0)) := by
  rw [← expect_extF_conj_mul psi hpsi p q]
  have hrew (s : Wick4.Sample (Fin N)) :
      ((extF psi (Wick4.vec s))ᴴ * extF psi (Wick4.vec s)) p q =
      ∑ r : Fin M × Fin M, ∑ i1 : Fin N, ∑ i2 : Fin N, ∑ j1 : Fin N, ∑ j2 : Fin N,
        (star (extK psi r p i1 i2) * extK psi r q j1 j2) *
        (Wick4.vec s i1 * Wick4.vec s i2 * star (Wick4.vec s j1) * star (Wick4.vec s j2)) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, extF_eq_sum_extK, star_sum, star_mul,
      star_star]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i1 _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i2 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j2 _ => by ring
  simp_rw [hrew, Wick4.expect_sum, Wick4.expect_mul_left, Wick4.wick2]

private theorem extMmat_eq_extK {N M : ℕ} (psi : Fin N × Fin M → ℂ)
    (Z : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) (r1 r2 : Fin M × Fin M) :
    extMmat psi Z r1 r2 =
    ∑ p : Fin N × Fin M, ∑ q : Fin N × Fin M,
      ∑ i1 : Fin N, ∑ i2 : Fin N, ∑ j1 : Fin N, ∑ j2 : Fin N,
      (extK psi r1 p j1 j2 * Z p q * star (extK psi r2 q i1 i2)) *
        ((if i1 = j1 ∧ i2 = j2 then 1 else 0) + (if i1 = j2 ∧ i2 = j1 then 1 else 0)) := by
  dsimp only [extMmat, extL]
  have hrew (s : Wick4.Sample (Fin N)) :
      (extF psi (Wick4.vec s) * Z * (extF psi (Wick4.vec s))ᴴ) r1 r2 =
      ∑ p : Fin N × Fin M, ∑ q : Fin N × Fin M,
        ∑ i1 : Fin N, ∑ i2 : Fin N, ∑ j1 : Fin N, ∑ j2 : Fin N,
        (extK psi r1 p j1 j2 * Z p q * star (extK psi r2 q i1 i2)) *
        (Wick4.vec s i1 * Wick4.vec s i2 * star (Wick4.vec s j1) * star (Wick4.vec s j2)) := by
    simp only [Matrix.mul_apply, conjTranspose_apply, extF_eq_sum_extK, star_sum, star_mul,
      star_star]
    have hq_exp :
        (∑ q : Fin N × Fin M,
          (∑ p : Fin N × Fin M,
            (∑ j1 : Fin N, ∑ j2 : Fin N,
              extK psi r1 p j1 j2 * (star (Wick4.vec s j1) * star (Wick4.vec s j2))) * Z p q) *
          (∑ i1 : Fin N, ∑ i2 : Fin N,
            Wick4.vec s i2 * Wick4.vec s i1 * star (extK psi r2 q i1 i2))) =
        ∑ q : Fin N × Fin M, ∑ p : Fin N × Fin M,
          ∑ i1 : Fin N, ∑ i2 : Fin N, ∑ j1 : Fin N, ∑ j2 : Fin N,
          (extK psi r1 p j1 j2 * Z p q * star (extK psi r2 q i1 i2)) *
          (Wick4.vec s i1 * Wick4.vec s i2 * star (Wick4.vec s j1) * star (Wick4.vec s j2)) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i1 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i2 _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun j1 _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun j2 _ => by ring
    rw [hq_exp, Finset.sum_comm]
  simp_rw [hrew, Wick4.expect_sum, Wick4.expect_mul_left, Wick4.wick2]

private theorem bideg22_ptwise_ineq {N M : ℕ} (psi : Fin N × Fin M → ℂ)
    {Z : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ}
    (hZh : Z.IsHermitian)
    (hZcond : ∀ (a : Fin N → ℂ) (b : Fin M → ℂ),
      (star (fun q : Fin N × Fin M => a q.1 * b q.2) ⬝ᵥ psi) = 0 →
      0 ≤ (star (fun q : Fin N × Fin M => a q.1 * b q.2) ⬝ᵥ
            Z.mulVec (fun q => a q.1 * b q.2)).re)
    (st : Wick4.Sample (Fin 2 × Fin N)) :
    let Lk (k : Fin 6) := extL psi Z (linG st (pauliU k))
    let Lavg := (6 : ℂ)⁻¹ • ∑ j : Fin 6, Lk j
    let P2k (k : Fin 6) := (2 : ℂ)⁻¹ • (Lk k + Lk (octOpp k)) - Lavg
    0 ≤ (∑ k : Fin 6, (Lk k).trace * (Lk (octOpp k)).trace +
        ∑ k : Fin 6, (Lk k * Lk (octOpp k)).trace -
        ∑ k : Fin 6, (P2k k * P2k k).trace).re := by
  intro Lk Lavg P2k
  have hP2_tr_nn : ∀ k : Fin 6, 0 ≤ (((P2k k).trace) ^ 2).re := fun k => by
    have hH : (P2k k).IsHermitian := by
      have hLk (j : Fin 6) : (Lk j).IsHermitian :=
        (extL_posSemidef psi hZh hZcond _).isHermitian
      dsimp only [P2k, Lavg]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_sum,
        Complex.star_def, map_inv₀, map_ofNat, map_inv₀, map_ofNat, (hLk k).eq, (hLk (octOpp k)).eq]
      congr 2; exact Finset.sum_congr rfl fun j _ => (hLk j).eq
    have hreal : (P2k k).trace = ((P2k k).trace.re : ℂ) := by
      apply Complex.ext
      · simp
      · simp only [Complex.ofReal_im, Matrix.trace, Matrix.diag_apply, Complex.im_sum]
        exact Finset.sum_eq_zero fun r _ => by
          have h := congrArg Complex.im (congrFun (congrFun hH.eq r) r)
          simp only [conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith
    rw [hreal, ← Complex.ofReal_pow, Complex.ofReal_re]
    positivity
  have hy_ineq : ∀ y : Wick4.Sample (Fin M × Fin M),
      0 ≤ ((∑ k : Fin 6,
          (star (Wick4.vec y) ⬝ᵥ (Lk k).mulVec (Wick4.vec y)) *
            (star (Wick4.vec y) ⬝ᵥ (Lk (octOpp k)).mulVec (Wick4.vec y))) -
        (∑ k : Fin 6,
          (star (Wick4.vec y) ⬝ᵥ (P2k k).mulVec (Wick4.vec y)) *
            (star (Wick4.vec y) ⬝ᵥ (P2k k).mulVec (Wick4.vec y)))).re := by
    intro y
    let F2 (a1 a2 : Fin 2) : Matrix (Fin M × Fin M) (Fin N × Fin M) ℂ :=
      fun r q =>
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
          ((∑ i : Fin N, star (Wick4.vec st (a1, i)) * psi (i, r.1)) *
              (if q.2 = r.2 then star (Wick4.vec st (a2, q.1)) else 0) -
           (∑ i : Fin N, star (Wick4.vec st (a1, i)) * psi (i, r.2)) *
              (if q.2 = r.1 then star (Wick4.vec st (a2, q.1)) else 0))
    have hF_exp (u : Fin 2 → ℂ) :
        extF psi (linG st u) =
        ∑ a1 : Fin 2, ∑ a2 : Fin 2, (star (u a1) * star (u a2)) • F2 a1 a2 := by
      ext r q
      have hlin1 (m : Fin M) :
          ∑ i : Fin N, star (linG st u i) * psi (i, m) =
          star (u 0) * (∑ i : Fin N, star (Wick4.vec st (0, i)) * psi (i, m)) +
          star (u 1) * (∑ i : Fin N, star (Wick4.vec st (1, i)) * psi (i, m)) := by
        simp only [linG, star_add, star_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
      simp only [Matrix.sum_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]
      simp only [extF, F2, hlin1]
      simp only [linG, star_add, star_mul]
      split_ifs <;> ring
    let C (i1 i2 j1 j2 : Fin 2) : ℂ :=
      star (Wick4.vec y) ⬝ᵥ (F2 j1 j2 * Z * (F2 i1 i2)ᴴ).mulVec (Wick4.vec y)
    have hquad_u (u : Fin 2 → ℂ) :
        star (Wick4.vec y) ⬝ᵥ (extL psi Z (linG st u)).mulVec (Wick4.vec y) =
        ∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ j1 : Fin 2, ∑ j2 : Fin 2,
          C i1 i2 j1 j2 * u i1 * u i2 * star (u j1) * star (u j2) := by
      dsimp only [extL]
      rw [hF_exp u]
      simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_mul, star_star,
        Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mulVec,
        Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul, C]
      simp only [Fin.sum_univ_two]
      ring
    have hC_real (u : Fin 2 → ℂ) (_ : ∑ a : Fin 2, Complex.normSq (u a) = 1) :
        (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ j1 : Fin 2, ∑ j2 : Fin 2,
          C i1 i2 j1 j2 * u i1 * u i2 * star (u j1) * star (u j2)).im = 0 := by
      rw [← hquad_u u]
      exact (Complex.nonneg_iff.mp
        ((extL_posSemidef psi hZh hZcond (linG st u)).dotProduct_mulVec_nonneg (Wick4.vec y))).2.symm
    have hC_nn (u : Fin 2 → ℂ) (_ : ∑ a : Fin 2, Complex.normSq (u a) = 1) :
        0 ≤ (∑ i1 : Fin 2, ∑ i2 : Fin 2, ∑ j1 : Fin 2, ∑ j2 : Fin 2,
          C i1 i2 j1 j2 * u i1 * u i2 * star (u j1) * star (u j2)).re := by
      rw [← hquad_u u]
      exact (Complex.nonneg_iff.mp
        ((extL_posSemidef psi hZh hZcond (linG st u)).dotProduct_mulVec_nonneg (Wick4.vec y))).1
    have hbloch := bideg22_is_bloch_quad C hC_real hC_nn
    dsimp only at hbloch
    simp_rw [← hquad_u] at hbloch
    have hre_q (k : Fin 6) :
        star (Wick4.vec y) ⬝ᵥ (Lk k).mulVec (Wick4.vec y) =
          ((star (Wick4.vec y) ⬝ᵥ (Lk k).mulVec (Wick4.vec y)).re : ℂ) := by
      apply Complex.ext
      · simp
      · exact (Complex.nonneg_iff.mp
          ((extL_posSemidef psi hZh hZcond _).dotProduct_mulVec_nonneg (Wick4.vec y))).2.symm
    have hP2_val (k : Fin 6) :
        star (Wick4.vec y) ⬝ᵥ (P2k k).mulVec (Wick4.vec y) =
        ((((star (Wick4.vec y) ⬝ᵥ (Lk k).mulVec (Wick4.vec y)).re +
           (star (Wick4.vec y) ⬝ᵥ (Lk (octOpp k)).mulVec (Wick4.vec y)).re) / 2 -
          (∑ j : Fin 6, (star (Wick4.vec y) ⬝ᵥ (Lk j).mulVec (Wick4.vec y)).re) / 6 : ℝ) : ℂ) := by
      dsimp only [P2k, Lavg]
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_add, dotProduct_sum, smul_eq_mul]
      conv_lhs =>
        arg 1; arg 2
        rw [hre_q k, hre_q (octOpp k)]
      have hsum_re : ∑ j : Fin 6, star (Wick4.vec y) ⬝ᵥ (Lk j).mulVec (Wick4.vec y) =
          ((∑ j : Fin 6, (star (Wick4.vec y) ⬝ᵥ (Lk j).mulVec (Wick4.vec y)).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun j _ => hre_q j
      rw [hsum_re]
      push_cast; ring
    have hprod_re :
        ((∑ k : Fin 6,
            (star (Wick4.vec y) ⬝ᵥ (Lk k).mulVec (Wick4.vec y)) *
              (star (Wick4.vec y) ⬝ᵥ (Lk (octOpp k)).mulVec (Wick4.vec y))) -
          (∑ k : Fin 6,
            (star (Wick4.vec y) ⬝ᵥ (P2k k).mulVec (Wick4.vec y)) *
              (star (Wick4.vec y) ⬝ᵥ (P2k k).mulVec (Wick4.vec y)))).re =
        (∑ k : Fin 6,
            (star (Wick4.vec y) ⬝ᵥ (Lk k).mulVec (Wick4.vec y)).re *
              (star (Wick4.vec y) ⬝ᵥ (Lk (octOpp k)).mulVec (Wick4.vec y)).re) -
        (∑ k : Fin 6,
            (((star (Wick4.vec y) ⬝ᵥ (Lk k).mulVec (Wick4.vec y)).re +
              (star (Wick4.vec y) ⬝ᵥ (Lk (octOpp k)).mulVec (Wick4.vec y)).re) / 2 -
             (∑ j : Fin 6, (star (Wick4.vec y) ⬝ᵥ (Lk j).mulVec (Wick4.vec y)).re) / 6) ^ 2) := by
      rw [Complex.sub_re, Complex.re_sum, Complex.re_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        conv_lhs => rw [hre_q k, hre_q (octOpp k)]
        rw [← Complex.ofReal_mul, Complex.ofReal_re]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [hP2_val k, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
    rw [hprod_re]
    linarith
  have hy_exp := Wick4.expect_re_nonneg hy_ineq
  rw [Wick4.expect_sub, Wick4.expect_sum, Wick4.expect_sum] at hy_exp
  simp_rw [wick_quad_expect, Finset.sum_add_distrib] at hy_exp
  have hdrop :
      ((∑ k : Fin 6, (Lk k).trace * (Lk (octOpp k)).trace +
        ∑ k : Fin 6, (Lk k * Lk (octOpp k)).trace) -
       (∑ k : Fin 6, (P2k k).trace * (P2k k).trace +
        ∑ k : Fin 6, (P2k k * P2k k).trace)).re =
      (∑ k : Fin 6, (Lk k).trace * (Lk (octOpp k)).trace +
       ∑ k : Fin 6, (Lk k * Lk (octOpp k)).trace -
       ∑ k : Fin 6, (P2k k * P2k k).trace).re -
      ∑ k : Fin 6, (((P2k k).trace) ^ 2).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.re_sum, sq]; ring
  rw [hdrop] at hy_exp
  have hsum_nn : 0 ≤ ∑ k : Fin 6, (((P2k k).trace) ^ 2).re :=
    Finset.sum_nonneg fun k _ => hP2_tr_nn k
  linarith

private theorem bideg22_exp_LL {N M : ℕ} (psi : Fin N × Fin M → ℂ)
    (Z : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (u v : Fin 2 → ℂ)
    (hu : ∑ a : Fin 2, u a * star (u a) = 1)
    (hv : ∑ a : Fin 2, v a * star (v a) = 1)
    (r1 s1 r2 s2 : Fin M × Fin M) :
    let ruv : ℂ := (∑ a : Fin 2, u a * star (v a)) * (∑ a : Fin 2, v a * star (u a))
    Wick4.expect (fun st : Wick4.Sample (Fin 2 × Fin N) =>
      extL psi Z (linG st u) r1 s1 * extL psi Z (linG st v) r2 s2) =
    extCoeff psi Z 0 r1 s1 r2 s2 + extCoeff psi Z 1 r1 s1 r2 s2 * ruv +
      extCoeff psi Z 2 r1 s1 r2 s2 * ruv ^ 2 := by
  intro ruv
  let cd : Fin 4 → Fin 2 → ℂ := fun t => if t.val < 2 then u else v
  have hprod_uv (σ : Equiv.Perm (Fin 4)) :
      (∏ t : Fin 4, ∑ a : Fin 2, cd t a * star (cd (σ t) a)) = ruv ^ (crossCard σ) := by
    let uv : ℂ := ∑ a : Fin 2, u a * star (v a)
    let vu : ℂ := ∑ a : Fin 2, v a * star (u a)
    have hstep (t : Fin 4) :
        ∑ a : Fin 2, cd t a * star (cd (σ t) a) =
          if t.val < 2 then (if (σ t).val < 2 then 1 else uv)
          else (if (σ t).val < 2 then vu else 1) := by
      dsimp only [cd, uv, vu]
      split_ifs
      · exact hu
      · rfl
      · rfl
      · exact hv
    simp_rw [hstep]
    have hbal :
        (if (σ 2).val < 2 then 1 else 0) + (if (σ 3).val < 2 then 1 else 0) =
        (if (σ 0).val ≥ 2 then 1 else 0) + (if (σ 1).val ≥ 2 then 1 else 0) := by
      have hall : ∀ τ : Equiv.Perm (Fin 4),
          (if (τ 2).val < 2 then 1 else 0) + (if (τ 3).val < 2 then 1 else 0) =
          (if (τ 0).val ≥ 2 then 1 else 0) + (if (τ 1).val ≥ 2 then 1 else 0) := by decide
      exact hall σ
    rw [Fin.prod_univ_four]
    dsimp only [crossCard, ruv, uv, vu]
    change (if (σ 0).val < 2 then 1 else uv) * (if (σ 1).val < 2 then 1 else uv) *
        (if (σ 2).val < 2 then vu else 1) * (if (σ 3).val < 2 then vu else 1) = _
    by_cases a0 : (σ 0).val < 2 <;> by_cases a1 : (σ 1).val < 2 <;>
      by_cases a2 : (σ 2).val < 2 <;> by_cases a3 : (σ 3).val < 2
    all_goals
      have ha0 : (σ 0).val ≥ 2 ↔ ¬((σ 0).val < 2) := by omega
      have ha1 : (σ 1).val ≥ 2 ↔ ¬((σ 1).val < 2) := by omega
      simp only [a0, a1, a2, a3, ha0, ha1, ↓reduceIte, not_true_eq_false, not_false_eq_true] at hbal ⊢
    all_goals first | omega | ring
  have hrew (st : Wick4.Sample (Fin 2 × Fin N)) :
      extL psi Z (linG st u) r1 s1 * extL psi Z (linG st v) r2 s2 =
      ∑ p1 : Fin N × Fin M, ∑ q1 : Fin N × Fin M, ∑ p2 : Fin N × Fin M, ∑ q2 : Fin N × Fin M,
      ∑ i0 : Fin N, ∑ i1 : Fin N, ∑ i2 : Fin N, ∑ i3 : Fin N,
      ∑ j0 : Fin N, ∑ j1 : Fin N, ∑ j2 : Fin N, ∑ j3 : Fin N,
        (extK psi r1 p1 j0 j1 * Z p1 q1 * star (extK psi s1 q1 i0 i1) *
         (extK psi r2 p2 j2 j3 * Z p2 q2 * star (extK psi s2 q2 i2 i3))) *
        ((∏ t : Fin 4, ∑ a : Fin 2, cd t a * Wick4.vec st (a, ![i0, i1, i2, i3] t)) *
         (∏ t : Fin 4, ∑ b : Fin 2, star (cd t b) * star (Wick4.vec st (b, ![j0, j1, j2, j3] t)))) := by
    have hL1 (w : Fin 2 → ℂ) (ra sa : Fin M × Fin M) :
        extL psi Z (linG st w) ra sa =
        ∑ p : Fin N × Fin M, ∑ q : Fin N × Fin M,
          ∑ ia : Fin N, ∑ ib : Fin N, ∑ ja : Fin N, ∑ jb : Fin N,
          (extK psi ra p ja jb * Z p q * star (extK psi sa q ia ib)) *
          ((∑ a : Fin 2, w a * Wick4.vec st (a, ia)) *
           (∑ a : Fin 2, w a * Wick4.vec st (a, ib)) *
           (∑ b : Fin 2, star (w b) * star (Wick4.vec st (b, ja))) *
           (∑ b : Fin 2, star (w b) * star (Wick4.vec st (b, jb)))) := by
      dsimp only [extL]
      simp only [Matrix.mul_apply, conjTranspose_apply, extF_eq_sum_extK, star_sum, star_mul,
        star_star]
      have hq_exp :
          (∑ q : Fin N × Fin M,
            (∑ p : Fin N × Fin M,
              (∑ ja : Fin N, ∑ jb : Fin N,
                extK psi ra p ja jb * (star (linG st w ja) * star (linG st w jb))) * Z p q) *
            (∑ ia : Fin N, ∑ ib : Fin N,
              linG st w ib * linG st w ia * star (extK psi sa q ia ib))) =
          ∑ q : Fin N × Fin M, ∑ p : Fin N × Fin M,
            ∑ ia : Fin N, ∑ ib : Fin N, ∑ ja : Fin N, ∑ jb : Fin N,
            (extK psi ra p ja jb * Z p q * star (extK psi sa q ia ib)) *
            ((∑ a : Fin 2, w a * Wick4.vec st (a, ia)) *
             (∑ a : Fin 2, w a * Wick4.vec st (a, ib)) *
             (∑ b : Fin 2, star (w b) * star (Wick4.vec st (b, ja))) *
             (∑ b : Fin 2, star (w b) * star (Wick4.vec st (b, jb)))) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ia _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ib _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun ja _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun jb _ => ?_
        simp only [linG, Fin.sum_univ_two, star_add, star_mul]; ring
      rw [hq_exp, Finset.sum_comm]
    rw [hL1 u r1 s1, hL1 v r2 s2, sum6_mul_sum6]
    have hreord : ∀ (p1 q1 : Fin N × Fin M),
        (∑ i0 : Fin N, ∑ i1 : Fin N, ∑ j0 : Fin N, ∑ j1 : Fin N,
          ∑ p2 : Fin N × Fin M, ∑ q2 : Fin N × Fin M,
          ∑ i2 : Fin N, ∑ i3 : Fin N, ∑ j2 : Fin N, ∑ j3 : Fin N,
          ((extK psi r1 p1 j0 j1 * Z p1 q1 * star (extK psi s1 q1 i0 i1)) *
            ((∑ a : Fin 2, u a * Wick4.vec st (a, i0)) *
             (∑ a : Fin 2, u a * Wick4.vec st (a, i1)) *
             (∑ b : Fin 2, star (u b) * star (Wick4.vec st (b, j0))) *
             (∑ b : Fin 2, star (u b) * star (Wick4.vec st (b, j1))))) *
          ((extK psi r2 p2 j2 j3 * Z p2 q2 * star (extK psi s2 q2 i2 i3)) *
            ((∑ a : Fin 2, v a * Wick4.vec st (a, i2)) *
             (∑ a : Fin 2, v a * Wick4.vec st (a, i3)) *
             (∑ b : Fin 2, star (v b) * star (Wick4.vec st (b, j2))) *
             (∑ b : Fin 2, star (v b) * star (Wick4.vec st (b, j3)))))) =
        ∑ p2 : Fin N × Fin M, ∑ q2 : Fin N × Fin M,
        ∑ i0 : Fin N, ∑ i1 : Fin N, ∑ i2 : Fin N, ∑ i3 : Fin N,
        ∑ j0 : Fin N, ∑ j1 : Fin N, ∑ j2 : Fin N, ∑ j3 : Fin N,
          (extK psi r1 p1 j0 j1 * Z p1 q1 * star (extK psi s1 q1 i0 i1) *
           (extK psi r2 p2 j2 j3 * Z p2 q2 * star (extK psi s2 q2 i2 i3))) *
          ((∏ t : Fin 4, ∑ a : Fin 2, cd t a * Wick4.vec st (a, ![i0, i1, i2, i3] t)) *
           (∏ t : Fin 4, ∑ b : Fin 2, star (cd t b) * star (Wick4.vec st (b, ![j0, j1, j2, j3] t)))) := by
      intro p1 q1
      have hstep1 : ∀ (F : Fin N → Fin N → Fin N → Fin N → Fin N × Fin M → Fin N × Fin M →
          Fin N → Fin N → Fin N → Fin N → ℂ),
          (∑ i0, ∑ i1, ∑ j0, ∑ j1, ∑ p2, ∑ q2, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
            F i0 i1 j0 j1 p2 q2 i2 i3 j2 j3) =
          ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
            F i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 := fun F => by
        calc ∑ i0, ∑ i1, ∑ j0, ∑ j1, ∑ p2, ∑ q2, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
                F i0 i1 j0 j1 p2 q2 i2 i3 j2 j3
            = ∑ i0, ∑ i1, ∑ j0, ∑ p2, ∑ j1, ∑ q2, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
                F i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i0, ∑ i1, ∑ p2, ∑ j0, ∑ j1, ∑ q2, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
                F i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i0, ∑ p2, ∑ i1, ∑ j0, ∑ j1, ∑ q2, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
                F i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p2, ∑ i0, ∑ i1, ∑ j0, ∑ j1, ∑ q2, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
                F i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 := Finset.sum_comm
          _ = ∑ p2, ∑ i0, ∑ i1, ∑ j0, ∑ q2, ∑ j1, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
                F i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p2, ∑ i0, ∑ i1, ∑ q2, ∑ j0, ∑ j1, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
                F i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p2, ∑ i0, ∑ q2, ∑ i1, ∑ j0, ∑ j1, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
                F i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ j0, ∑ j1, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
                F i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ j0, ∑ i2, ∑ j1, ∑ i3, ∑ j2, ∑ j3,
                F i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ j0, ∑ j1, ∑ i3, ∑ j2, ∑ j3,
                F i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ j0, ∑ i3, ∑ j1, ∑ j2, ∑ j3,
                F i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
                F i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hstep1]
      refine Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun q2 _ =>
        Finset.sum_congr rfl fun i0 _ => Finset.sum_congr rfl fun i1 _ =>
        Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i3 _ =>
        Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun j1 _ =>
        Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ => ?_
      have hv0 : ![i0, i1, i2, i3] 0 = i0 := rfl
      have hv1 : ![i0, i1, i2, i3] 1 = i1 := rfl
      have hv2 : ![i0, i1, i2, i3] 2 = i2 := rfl
      have hv3 : ![i0, i1, i2, i3] 3 = i3 := rfl
      have hw0 : ![j0, j1, j2, j3] 0 = j0 := rfl
      have hw1 : ![j0, j1, j2, j3] 1 = j1 := rfl
      have hw2 : ![j0, j1, j2, j3] 2 = j2 := rfl
      have hw3 : ![j0, j1, j2, j3] 3 = j3 := rfl
      simp only [Fin.prod_univ_four, cd, show (0 : Fin 4).val < 2 by decide,
        show (1 : Fin 4).val < 2 by decide, show ¬((2 : Fin 4).val < 2) by decide,
        show ¬((3 : Fin 4).val < 2) by decide, ↓reduceIte, hv0, hv1, hv2, hv3, hw0, hw1, hw2, hw3]
      ring
    exact Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun q1 _ => hreord p1 q1
  have hexp12 : ∀ (F : Fin N × Fin M → Fin N × Fin M → Fin N × Fin M → Fin N × Fin M →
      Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Fin N →
      Wick4.Sample (Fin 2 × Fin N) → ℂ),
      Wick4.expect (fun st =>
        ∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
          F p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3 st) =
      ∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        Wick4.expect (fun st => F p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3 st) := fun F => by
    rw [Wick4.expect_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Wick4.expect_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Wick4.expect_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Wick4.expect_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Wick4.expect_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Wick4.expect_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Wick4.expect_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Wick4.expect_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Wick4.expect_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Wick4.expect_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Wick4.expect_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
    exact Wick4.expect_sum _ _
  have hcongr12 : ∀ (F G : Fin N × Fin M → Fin N × Fin M → Fin N × Fin M → Fin N × Fin M →
      Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → ℂ),
      (∀ p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3,
        F p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3 = G p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3) →
      (∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        F p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3) =
      ∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        G p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3 := fun _ _ h =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => h _ _ _ _ _ _ _ _ _ _ _ _
  trans Wick4.expect (fun st : Wick4.Sample (Fin 2 × Fin N) =>
    ∑ p1 : Fin N × Fin M, ∑ q1 : Fin N × Fin M, ∑ p2 : Fin N × Fin M, ∑ q2 : Fin N × Fin M,
    ∑ i0 : Fin N, ∑ i1 : Fin N, ∑ i2 : Fin N, ∑ i3 : Fin N,
    ∑ j0 : Fin N, ∑ j1 : Fin N, ∑ j2 : Fin N, ∑ j3 : Fin N,
      (extK psi r1 p1 j0 j1 * Z p1 q1 * star (extK psi s1 q1 i0 i1) *
       (extK psi r2 p2 j2 j3 * Z p2 q2 * star (extK psi s2 q2 i2 i3))) *
      ((∏ t : Fin 4, ∑ a : Fin 2, cd t a * Wick4.vec st (a, ![i0, i1, i2, i3] t)) *
       (∏ t : Fin 4, ∑ b : Fin 2, star (cd t b) * star (Wick4.vec st (b, ![j0, j1, j2, j3] t)))))
  · exact congrArg Wick4.expect (funext hrew)
  rw [hexp12]
  have hfactor (i0 i1 i2 i3 j0 j1 j2 j3 : Fin N) :
      ∑ σ : Equiv.Perm (Fin 4),
        ∏ t : Fin 4, ((∑ a : Fin 2, cd t a * star (cd (σ t) a)) *
          (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (σ t) then (1 : ℂ) else 0)) =
      ∑ σ : Equiv.Perm (Fin 4),
        ruv ^ (crossCard σ) *
          ∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (σ t) then (1 : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib, hprod_uv σ]
  have hwick_term (p1 q1 p2 q2 : Fin N × Fin M) (i0 i1 i2 i3 j0 j1 j2 j3 : Fin N) :
      Wick4.expect (fun st : Wick4.Sample (Fin 2 × Fin N) =>
        (extK psi r1 p1 j0 j1 * Z p1 q1 * star (extK psi s1 q1 i0 i1) *
         (extK psi r2 p2 j2 j3 * Z p2 q2 * star (extK psi s2 q2 i2 i3))) *
        ((∏ t : Fin 4, ∑ a : Fin 2, cd t a * Wick4.vec st (a, ![i0, i1, i2, i3] t)) *
         (∏ t : Fin 4, ∑ b : Fin 2, star (cd t b) * star (Wick4.vec st (b, ![j0, j1, j2, j3] t))))) =
      (extK psi r1 p1 j0 j1 * Z p1 q1 * star (extK psi s1 q1 i0 i1) *
       (extK psi r2 p2 j2 j3 * Z p2 q2 * star (extK psi s2 q2 i2 i3))) *
      ∑ σ : Equiv.Perm (Fin 4),
        ruv ^ (crossCard σ) *
          ∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (σ t) then (1 : ℂ) else 0) := by
    rw [Wick4.expect_mul_left, Wick4.expect_lincomb_wick (by omega), hfactor]
  rw [hcongr12 _ _ hwick_term]
  have hpart (F : Equiv.Perm (Fin 4) → ℂ) :
      ∑ σ : Equiv.Perm (Fin 4), F σ =
      (∑ σ ∈ Finset.univ.filter (fun σ => crossCard σ = 0), F σ) +
      (∑ σ ∈ Finset.univ.filter (fun σ => crossCard σ = 1), F σ) +
      (∑ σ ∈ Finset.univ.filter (fun σ => crossCard σ = 2), F σ) := by
    have hdisj01 : Disjoint
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => crossCard σ = 0))
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => crossCard σ = 1)) := by
      rw [Finset.disjoint_filter]; intro _ _ h0 h1; omega
    have hdisj012 : Disjoint
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => crossCard σ = 0) ∪
         Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => crossCard σ = 1))
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => crossCard σ = 2)) := by
      rw [Finset.disjoint_left]
      intro σ h01 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h01 h2
      omega
    have hunion :
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => crossCard σ = 0) ∪
         Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => crossCard σ = 1)) ∪
         Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => crossCard σ = 2) = Finset.univ := by
      ext σ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      dsimp only [crossCard]
      split_ifs <;> omega
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj012, Finset.sum_union hdisj01]
  have hsum12_add : ∀ (F G : Fin N × Fin M → Fin N × Fin M → Fin N × Fin M → Fin N × Fin M →
      Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → ℂ),
      (∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        (F p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3 + G p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3)) =
      (∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        F p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3) +
      (∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        G p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3) := fun F G => by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    exact Finset.sum_add_distrib
  have hsum12_mul_right : ∀ (F : Fin N × Fin M → Fin N × Fin M → Fin N × Fin M → Fin N × Fin M →
      Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → ℂ) (c_val : ℂ),
      (∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        F p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3 * c_val) =
      (∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        F p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3) * c_val := fun F c_val => by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => ?_
    exact (Finset.sum_mul _ _ _).symm
  have hsum12_comm_S : ∀ (S : Finset (Equiv.Perm (Fin 4)))
      (F : Fin N × Fin M → Fin N × Fin M → Fin N × Fin M → Fin N × Fin M →
      Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Equiv.Perm (Fin 4) → ℂ),
      (∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3, ∑ σ ∈ S,
        F p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3 σ) =
      ∑ σ ∈ S, ∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        F p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3 σ := fun S F => by
    symm
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
    exact Finset.sum_comm
  have hpull_sig : ∀ (S : Finset (Equiv.Perm (Fin 4))) (c_val : ℂ),
      (∀ σ ∈ S, ruv ^ crossCard σ = c_val) →
      (∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        (extK psi r1 p1 j0 j1 * Z p1 q1 * star (extK psi s1 q1 i0 i1) *
         (extK psi r2 p2 j2 j3 * Z p2 q2 * star (extK psi s2 q2 i2 i3))) *
        ∑ σ ∈ S, ruv ^ crossCard σ *
          ∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (σ t) then (1 : ℂ) else 0)) =
      (∑ σ ∈ S, ∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        (extK psi r1 p1 j0 j1 * Z p1 q1 * star (extK psi s1 q1 i0 i1) *
         (extK psi r2 p2 j2 j3 * Z p2 q2 * star (extK psi s2 q2 i2 i3))) *
        ∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (σ t) then (1 : ℂ) else 0)) * c_val := by
    intro S c_val hc
    have hinner (p1 q1 p2 q2 : Fin N × Fin M) (i0 i1 i2 i3 j0 j1 j2 j3 : Fin N) :
        (extK psi r1 p1 j0 j1 * Z p1 q1 * star (extK psi s1 q1 i0 i1) *
         (extK psi r2 p2 j2 j3 * Z p2 q2 * star (extK psi s2 q2 i2 i3))) *
        ∑ σ ∈ S, ruv ^ crossCard σ *
          ∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (σ t) then (1 : ℂ) else 0) =
        (∑ σ ∈ S,
          (extK psi r1 p1 j0 j1 * Z p1 q1 * star (extK psi s1 q1 i0 i1) *
            (extK psi r2 p2 j2 j3 * Z p2 q2 * star (extK psi s2 q2 i2 i3))) *
            ∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (σ t) then (1 : ℂ) else 0)) *
          c_val := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ hσ => by rw [hc σ hσ]; ring
    rw [hcongr12 _ _ hinner, hsum12_mul_right, hsum12_comm_S]
  have hsplit_term (p1 q1 p2 q2 : Fin N × Fin M) (i0 i1 i2 i3 j0 j1 j2 j3 : Fin N) :
      (extK psi r1 p1 j0 j1 * Z p1 q1 * star (extK psi s1 q1 i0 i1) *
       (extK psi r2 p2 j2 j3 * Z p2 q2 * star (extK psi s2 q2 i2 i3))) *
      ∑ σ : Equiv.Perm (Fin 4), ruv ^ crossCard σ *
        ∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (σ t) then (1 : ℂ) else 0) =
      ((extK psi r1 p1 j0 j1 * Z p1 q1 * star (extK psi s1 q1 i0 i1) *
        (extK psi r2 p2 j2 j3 * Z p2 q2 * star (extK psi s2 q2 i2 i3))) *
        ∑ σ ∈ Finset.univ.filter (fun σ => crossCard σ = 0), ruv ^ crossCard σ *
          ∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (σ t) then (1 : ℂ) else 0) +
       (extK psi r1 p1 j0 j1 * Z p1 q1 * star (extK psi s1 q1 i0 i1) *
        (extK psi r2 p2 j2 j3 * Z p2 q2 * star (extK psi s2 q2 i2 i3))) *
        ∑ σ ∈ Finset.univ.filter (fun σ => crossCard σ = 1), ruv ^ crossCard σ *
          ∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (σ t) then (1 : ℂ) else 0)) +
      (extK psi r1 p1 j0 j1 * Z p1 q1 * star (extK psi s1 q1 i0 i1) *
       (extK psi r2 p2 j2 j3 * Z p2 q2 * star (extK psi s2 q2 i2 i3))) *
        ∑ σ ∈ Finset.univ.filter (fun σ => crossCard σ = 2), ruv ^ crossCard σ *
          ∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (σ t) then (1 : ℂ) else 0) := by
    rw [hpart, mul_add, mul_add]
  rw [hcongr12 _ _ hsplit_term, hsum12_add, hsum12_add,
      hpull_sig _ 1 (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2, pow_zero]),
      hpull_sig _ ruv (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2, pow_one]),
      hpull_sig _ (ruv ^ 2) (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2])]
  dsimp only [extCoeff]; ring

private theorem bideg22_coeff0 {N M : ℕ} (psi : Fin N × Fin M → ℂ)
    (Z : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) (r1 s1 r2 s2 : Fin M × Fin M) :
    extCoeff psi Z 0 r1 s1 r2 s2 = extMmat psi Z r1 s1 * extMmat psi Z r2 s2 := by
  let S0 := Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => crossCard σ = 0)
  let σ00 : Equiv.Perm (Fin 4) := 1
  let σ01 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let σ10 : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let σ11 : Equiv.Perm (Fin 4) := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
  have hS0 : S0 = {σ00, σ01, σ10, σ11} := by decide
  dsimp only [extCoeff]
  change ∑ σ ∈ S0, _ = _
  rw [hS0]
  have h0 : σ00 ∉ ({σ01, σ10, σ11} : Finset (Equiv.Perm (Fin 4))) := by decide
  have h1 : σ01 ∉ ({σ10, σ11} : Finset (Equiv.Perm (Fin 4))) := by decide
  have h2 : σ10 ∉ ({σ11} : Finset (Equiv.Perm (Fin 4))) := by decide
  have hsum12_add : ∀ (F G : Fin N × Fin M → Fin N × Fin M → Fin N × Fin M → Fin N × Fin M →
      Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → ℂ),
      (∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        F p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3) +
      (∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        G p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3) =
      ∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        (F p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3 + G p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3) := fun F G => by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    exact (Finset.sum_add_distrib).symm
  rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
    hsum12_add, hsum12_add, hsum12_add]
  have hprod4 (i0 i1 i2 i3 j0 j1 j2 j3 : Fin N) :
      (∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (σ00 t) then (1 : ℂ) else 0)) +
      (∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (σ01 t) then (1 : ℂ) else 0)) +
      (∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (σ10 t) then (1 : ℂ) else 0)) +
      (∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (σ11 t) then (1 : ℂ) else 0)) =
      ((if i0 = j0 ∧ i1 = j1 then (1 : ℂ) else 0) + (if i0 = j1 ∧ i1 = j0 then 1 else 0)) *
      ((if i2 = j2 ∧ i3 = j3 then 1 else 0) + (if i2 = j3 ∧ i3 = j2 then 1 else 0)) := by
    have hσ : ∀ (a b c d : Fin 4) (σ : Equiv.Perm (Fin 4)),
        σ 0 = a → σ 1 = b → σ 2 = c → σ 3 = d →
        (∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (σ t) then (1 : ℂ) else 0)) =
        (if ![i0, i1, i2, i3] 0 = ![j0, j1, j2, j3] a ∧ ![i0, i1, i2, i3] 1 = ![j0, j1, j2, j3] b then 1 else 0) *
        (if ![i0, i1, i2, i3] 2 = ![j0, j1, j2, j3] c ∧ ![i0, i1, i2, i3] 3 = ![j0, j1, j2, j3] d then 1 else 0) := by
      intro a b c d σ ha hb hc hd
      rw [Fin.prod_univ_four, ha, hb, hc, hd]
      have hite (P Q : Prop) [Decidable P] [Decidable Q] :
          (if P then (1 : ℂ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
        by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
      calc _ = ((if ![i0, i1, i2, i3] 0 = ![j0, j1, j2, j3] a then (1 : ℂ) else 0) *
                (if ![i0, i1, i2, i3] 1 = ![j0, j1, j2, j3] b then 1 else 0)) *
               ((if ![i0, i1, i2, i3] 2 = ![j0, j1, j2, j3] c then 1 else 0) *
                (if ![i0, i1, i2, i3] 3 = ![j0, j1, j2, j3] d then 1 else 0)) := by ring
        _ = _ := by rw [hite, hite]
    rw [hσ 0 1 2 3 σ00 (by decide) (by decide) (by decide) (by decide),
        hσ 0 1 3 2 σ01 (by decide) (by decide) (by decide) (by decide),
        hσ 1 0 2 3 σ10 (by decide) (by decide) (by decide) (by decide),
        hσ 1 0 3 2 σ11 (by decide) (by decide) (by decide) (by decide)]
    have hv0 : ![i0, i1, i2, i3] 0 = i0 := rfl
    have hv1 : ![i0, i1, i2, i3] 1 = i1 := rfl
    have hv2 : ![i0, i1, i2, i3] 2 = i2 := rfl
    have hv3 : ![i0, i1, i2, i3] 3 = i3 := rfl
    have hw0 : ![j0, j1, j2, j3] 0 = j0 := rfl
    have hw1 : ![j0, j1, j2, j3] 1 = j1 := rfl
    have hw2 : ![j0, j1, j2, j3] 2 = j2 := rfl
    have hw3 : ![j0, j1, j2, j3] 3 = j3 := rfl
    simp only [hv0, hv1, hv2, hv3, hw0, hw1, hw2, hw3]
    ring
  trans ∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
      (extK psi r1 p1 j0 j1 * Z p1 q1 * star (extK psi s1 q1 i0 i1) *
       (extK psi r2 p2 j2 j3 * Z p2 q2 * star (extK psi s2 q2 i2 i3))) *
      (((if i0 = j0 ∧ i1 = j1 then (1 : ℂ) else 0) + (if i0 = j1 ∧ i1 = j0 then 1 else 0)) *
       ((if i2 = j2 ∧ i3 = j3 then 1 else 0) + (if i2 = j3 ∧ i3 = j2 then 1 else 0)))
  · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [← hprod4]; ring
  rw [extMmat_eq_extK psi Z r1 s1, extMmat_eq_extK psi Z r2 s2, sum6_mul_sum6]
  have hreord : ∀ (F : Fin N × Fin M → Fin N × Fin M → Fin N → Fin N → Fin N → Fin N →
      Fin N × Fin M → Fin N × Fin M → Fin N → Fin N → Fin N → Fin N → ℂ),
      (∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        F p1 q1 i0 i1 j0 j1 p2 q2 i2 i3 j2 j3) =
      ∑ p1, ∑ q1, ∑ i0, ∑ i1, ∑ j0, ∑ j1, ∑ p2, ∑ q2, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
        F p1 q1 i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 := fun F => by
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun q1 _ => ?_
    calc ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
            F p1 q1 i0 i1 j0 j1 p2 q2 i2 i3 j2 j3
        = ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ j0, ∑ i3, ∑ j1, ∑ j2, ∑ j3,
            F p1 q1 i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ j0, ∑ i2, ∑ i3, ∑ j1, ∑ j2, ∑ j3,
            F p1 q1 i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ j0, ∑ i2, ∑ j1, ∑ i3, ∑ j2, ∑ j3,
            F p1 q1 i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ j0, ∑ j1, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
            F p1 q1 i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p2, ∑ i0, ∑ q2, ∑ i1, ∑ j0, ∑ j1, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
            F p1 q1 i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i0, ∑ p2, ∑ q2, ∑ i1, ∑ j0, ∑ j1, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
            F p1 q1 i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 := Finset.sum_comm
      _ = ∑ i0, ∑ p2, ∑ i1, ∑ q2, ∑ j0, ∑ j1, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
            F p1 q1 i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i0, ∑ i1, ∑ p2, ∑ q2, ∑ j0, ∑ j1, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
            F p1 q1 i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i0, ∑ i1, ∑ p2, ∑ j0, ∑ q2, ∑ j1, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
            F p1 q1 i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i0, ∑ i1, ∑ j0, ∑ p2, ∑ q2, ∑ j1, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
            F p1 q1 i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i0, ∑ i1, ∑ j0, ∑ p2, ∑ j1, ∑ q2, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
            F p1 q1 i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i0, ∑ i1, ∑ j0, ∑ j1, ∑ p2, ∑ q2, ∑ i2, ∑ i3, ∑ j2, ∑ j3,
            F p1 q1 i0 i1 j0 j1 p2 q2 i2 i3 j2 j3 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hreord]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun q1 _ =>
    Finset.sum_congr rfl fun i0 _ => Finset.sum_congr rfl fun i1 _ =>
    Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun j1 _ =>
    Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun q2 _ =>
    Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i3 _ =>
    Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ => by ring

private theorem bideg22_coeff2_tr {N M : ℕ} (psi : Fin N × Fin M → ℂ)
    (hpsi : (star psi ⬝ᵥ psi).re = 1)
    (Z : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) :
    ∑ r1 : Fin M × Fin M, ∑ r2 : Fin M × Fin M, extCoeff psi Z 2 r1 r2 r2 r1 =
    (Z * Gplus psi * Z * Gplus psi).trace := by
  let S2 := Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => crossCard σ = 2)
  let τ00 : Equiv.Perm (Fin 4) := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  let τ01 : Equiv.Perm (Fin 4) := τ00.trans (Equiv.swap 0 1)
  let τ10 : Equiv.Perm (Fin 4) := τ00.trans (Equiv.swap 2 3)
  let τ11 : Equiv.Perm (Fin 4) := τ01.trans (Equiv.swap 2 3)
  have hS2 : S2 = {τ00, τ01, τ10, τ11} := by decide
  dsimp only [extCoeff]
  change ∑ r1, ∑ r2, ∑ σ ∈ S2, _ = _
  rw [hS2]
  have h0 : τ00 ∉ ({τ01, τ10, τ11} : Finset (Equiv.Perm (Fin 4))) := by decide
  have h1 : τ01 ∉ ({τ10, τ11} : Finset (Equiv.Perm (Fin 4))) := by decide
  have h2 : τ10 ∉ ({τ11} : Finset (Equiv.Perm (Fin 4))) := by decide
  have hsum12_add : ∀ (F G : Fin N × Fin M → Fin N × Fin M → Fin N × Fin M → Fin N × Fin M →
      Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → ℂ),
      (∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        F p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3) +
      (∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        G p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3) =
      ∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        (F p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3 + G p1 q1 p2 q2 i0 i1 i2 i3 j0 j1 j2 j3) := fun F G => by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => ?_
    exact (Finset.sum_add_distrib).symm
  have hprod4 (i0 i1 i2 i3 j0 j1 j2 j3 : Fin N) :
      (∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (τ00 t) then (1 : ℂ) else 0)) +
      (∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (τ01 t) then (1 : ℂ) else 0)) +
      (∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (τ10 t) then (1 : ℂ) else 0)) +
      (∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (τ11 t) then (1 : ℂ) else 0)) =
      ((if i0 = j2 ∧ i1 = j3 then (1 : ℂ) else 0) + (if i0 = j3 ∧ i1 = j2 then 1 else 0)) *
      ((if i2 = j0 ∧ i3 = j1 then 1 else 0) + (if i2 = j1 ∧ i3 = j0 then 1 else 0)) := by
    have hσ : ∀ (a b c d : Fin 4) (σ : Equiv.Perm (Fin 4)),
        σ 0 = a → σ 1 = b → σ 2 = c → σ 3 = d →
        (∏ t : Fin 4, (if ![i0, i1, i2, i3] t = ![j0, j1, j2, j3] (σ t) then (1 : ℂ) else 0)) =
        (if ![i0, i1, i2, i3] 0 = ![j0, j1, j2, j3] a ∧ ![i0, i1, i2, i3] 1 = ![j0, j1, j2, j3] b then 1 else 0) *
        (if ![i0, i1, i2, i3] 2 = ![j0, j1, j2, j3] c ∧ ![i0, i1, i2, i3] 3 = ![j0, j1, j2, j3] d then 1 else 0) := by
      intro a b c d σ ha hb hc hd
      rw [Fin.prod_univ_four, ha, hb, hc, hd]
      have hite (P Q : Prop) [Decidable P] [Decidable Q] :
          (if P then (1 : ℂ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
        by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
      calc _ = ((if ![i0, i1, i2, i3] 0 = ![j0, j1, j2, j3] a then (1 : ℂ) else 0) *
                (if ![i0, i1, i2, i3] 1 = ![j0, j1, j2, j3] b then 1 else 0)) *
               ((if ![i0, i1, i2, i3] 2 = ![j0, j1, j2, j3] c then 1 else 0) *
                (if ![i0, i1, i2, i3] 3 = ![j0, j1, j2, j3] d then 1 else 0)) := by ring
        _ = _ := by rw [hite, hite]
    rw [hσ 2 3 0 1 τ00 (by decide) (by decide) (by decide) (by decide),
        hσ 2 3 1 0 τ01 (by decide) (by decide) (by decide) (by decide),
        hσ 3 2 0 1 τ10 (by decide) (by decide) (by decide) (by decide),
        hσ 3 2 1 0 τ11 (by decide) (by decide) (by decide) (by decide)]
    have hv0 : ![i0, i1, i2, i3] 0 = i0 := rfl
    have hv1 : ![i0, i1, i2, i3] 1 = i1 := rfl
    have hv2 : ![i0, i1, i2, i3] 2 = i2 := rfl
    have hv3 : ![i0, i1, i2, i3] 3 = i3 := rfl
    have hw0 : ![j0, j1, j2, j3] 0 = j0 := rfl
    have hw1 : ![j0, j1, j2, j3] 1 = j1 := rfl
    have hw2 : ![j0, j1, j2, j3] 2 = j2 := rfl
    have hw3 : ![j0, j1, j2, j3] 3 = j3 := rfl
    simp only [hv0, hv1, hv2, hv3, hw0, hw1, hw2, hw3]
    ring
  trans ∑ r1 : Fin M × Fin M, ∑ r2 : Fin M × Fin M,
      ∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        (extK psi r1 p1 j0 j1 * Z p1 q1 * star (extK psi r2 q1 i0 i1) *
         (extK psi r2 p2 j2 j3 * Z p2 q2 * star (extK psi r1 q2 i2 i3))) *
        (((if i0 = j2 ∧ i1 = j3 then (1 : ℂ) else 0) + (if i0 = j3 ∧ i1 = j2 then 1 else 0)) *
         ((if i2 = j0 ∧ i3 = j1 then 1 else 0) + (if i2 = j1 ∧ i3 = j0 then 1 else 0)))
  · refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun r2 _ => ?_
    rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
      hsum12_add, hsum12_add, hsum12_add]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [← hprod4]; ring
  have hRHS : (Z * Gplus psi * Z * Gplus psi).trace =
      ∑ p1 : Fin N × Fin M, ∑ q1 : Fin N × Fin M, ∑ p2 : Fin N × Fin M, ∑ q2 : Fin N × Fin M,
        (Z p1 q1 * Z p2 q2) * (Gplus psi q1 p2 * Gplus psi q2 p1) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    have hinner :
        (∑ q2, (∑ p2, (∑ q1, Z p1 q1 * Gplus psi q1 p2) * Z p2 q2) * Gplus psi q2 p1) =
        ∑ q2, ∑ p2, ∑ q1, (Z p1 q1 * Z p2 q2) * (Gplus psi q1 p2 * Gplus psi q2 p1) := by
      refine Finset.sum_congr rfl fun q2 _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p2 _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun q1 _ => by ring
    rw [hinner]
    calc ∑ q2, ∑ p2, ∑ q1, (Z p1 q1 * Z p2 q2) * (Gplus psi q1 p2 * Gplus psi q2 p1)
        = ∑ q2, ∑ q1, ∑ p2, (Z p1 q1 * Z p2 q2) * (Gplus psi q1 p2 * Gplus psi q2 p1) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ q1, ∑ q2, ∑ p2, (Z p1 q1 * Z p2 q2) * (Gplus psi q1 p2 * Gplus psi q2 p1) :=
          Finset.sum_comm
      _ = ∑ q1, ∑ p2, ∑ q2, (Z p1 q1 * Z p2 q2) * (Gplus psi q1 p2 * Gplus psi q2 p1) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hRHS]
  have hpush : ∀ (F : Fin M × Fin M → Fin M × Fin M →
      Fin N × Fin M → Fin N × Fin M → Fin N × Fin M → Fin N × Fin M → ℂ),
      (∑ r1, ∑ r2, ∑ p1, ∑ q1, ∑ p2, ∑ q2, F r1 r2 p1 q1 p2 q2) =
      ∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ r2, ∑ r1, F r1 r2 p1 q1 p2 q2 := fun F => by
    calc ∑ r1, ∑ r2, ∑ p1, ∑ q1, ∑ p2, ∑ q2, F r1 r2 p1 q1 p2 q2
        = ∑ r1, ∑ p1, ∑ r2, ∑ q1, ∑ p2, ∑ q2, F r1 r2 p1 q1 p2 q2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p1, ∑ r1, ∑ r2, ∑ q1, ∑ p2, ∑ q2, F r1 r2 p1 q1 p2 q2 := Finset.sum_comm
      _ = ∑ p1, ∑ r1, ∑ q1, ∑ r2, ∑ p2, ∑ q2, F r1 r2 p1 q1 p2 q2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p1, ∑ q1, ∑ r1, ∑ r2, ∑ p2, ∑ q2, F r1 r2 p1 q1 p2 q2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p1, ∑ q1, ∑ r1, ∑ p2, ∑ r2, ∑ q2, F r1 r2 p1 q1 p2 q2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p1, ∑ q1, ∑ p2, ∑ r1, ∑ r2, ∑ q2, F r1 r2 p1 q1 p2 q2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p1, ∑ q1, ∑ p2, ∑ r1, ∑ q2, ∑ r2, F r1 r2 p1 q1 p2 q2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ r1, ∑ r2, F r1 r2 p1 q1 p2 q2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p1, ∑ q1, ∑ p2, ∑ q2, ∑ r2, ∑ r1, F r1 r2 p1 q1 p2 q2 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hpush]
  refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun q1 _ =>
    Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun q2 _ => ?_
  rw [gplus_eq_extK psi hpsi q1 p2, gplus_eq_extK psi hpsi q2 p1, sum5_mul_sum5]
  have hpull_Z :
      (Z p1 q1 * Z p2 q2) *
        (∑ r2, ∑ i0, ∑ i1, ∑ j2, ∑ j3, ∑ r1, ∑ i2, ∑ i3, ∑ j0, ∑ j1,
          (star (extK psi r2 q1 i0 i1) * extK psi r2 p2 j2 j3) *
            ((if i0 = j2 ∧ i1 = j3 then (1 : ℂ) else 0) + (if i0 = j3 ∧ i1 = j2 then 1 else 0)) *
          ((star (extK psi r1 q2 i2 i3) * extK psi r1 p1 j0 j1) *
            ((if i2 = j0 ∧ i3 = j1 then (1 : ℂ) else 0) + (if i2 = j1 ∧ i3 = j0 then 1 else 0)))) =
      ∑ r2, ∑ i0, ∑ i1, ∑ j2, ∑ j3, ∑ r1, ∑ i2, ∑ i3, ∑ j0, ∑ j1,
        (Z p1 q1 * Z p2 q2) *
        ((star (extK psi r2 q1 i0 i1) * extK psi r2 p2 j2 j3) *
          ((if i0 = j2 ∧ i1 = j3 then (1 : ℂ) else 0) + (if i0 = j3 ∧ i1 = j2 then 1 else 0)) *
        ((star (extK psi r1 q2 i2 i3) * extK psi r1 p1 j0 j1) *
          ((if i2 = j0 ∧ i3 = j1 then (1 : ℂ) else 0) + (if i2 = j1 ∧ i3 = j0 then 1 else 0)))) := by
    simp_rw [Finset.mul_sum]
  rw [hpull_Z]
  have hreord2 : ∀ (F : Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Fin N → Fin N →
      Fin M × Fin M → Fin M × Fin M → ℂ),
      (∑ r2, ∑ r1, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
        F i0 i1 j2 j3 i2 i3 j0 j1 r2 r1) =
      ∑ r2, ∑ i0, ∑ i1, ∑ j2, ∑ j3, ∑ r1, ∑ i2, ∑ i3, ∑ j0, ∑ j1,
        F i0 i1 j2 j3 i2 i3 j0 j1 r2 r1 := fun F => by
    refine Finset.sum_congr rfl fun r2 _ => ?_
    calc ∑ r1, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j2, ∑ j3,
            F i0 i1 j2 j3 i2 i3 j0 j1 r2 r1
        = ∑ r1, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j0, ∑ j2, ∑ j1, ∑ j3,
            F i0 i1 j2 j3 i2 i3 j0 j1 r2 r1 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r1, ∑ i0, ∑ i1, ∑ i2, ∑ i3, ∑ j2, ∑ j0, ∑ j1, ∑ j3,
            F i0 i1 j2 j3 i2 i3 j0 j1 r2 r1 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r1, ∑ i0, ∑ i1, ∑ i2, ∑ j2, ∑ i3, ∑ j0, ∑ j1, ∑ j3,
            F i0 i1 j2 j3 i2 i3 j0 j1 r2 r1 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r1, ∑ i0, ∑ i1, ∑ j2, ∑ i2, ∑ i3, ∑ j0, ∑ j1, ∑ j3,
            F i0 i1 j2 j3 i2 i3 j0 j1 r2 r1 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r1, ∑ i0, ∑ i1, ∑ j2, ∑ i2, ∑ i3, ∑ j0, ∑ j3, ∑ j1,
            F i0 i1 j2 j3 i2 i3 j0 j1 r2 r1 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r1, ∑ i0, ∑ i1, ∑ j2, ∑ i2, ∑ i3, ∑ j3, ∑ j0, ∑ j1,
            F i0 i1 j2 j3 i2 i3 j0 j1 r2 r1 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r1, ∑ i0, ∑ i1, ∑ j2, ∑ i2, ∑ j3, ∑ i3, ∑ j0, ∑ j1,
            F i0 i1 j2 j3 i2 i3 j0 j1 r2 r1 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r1, ∑ i0, ∑ i1, ∑ j2, ∑ j3, ∑ i2, ∑ i3, ∑ j0, ∑ j1,
            F i0 i1 j2 j3 i2 i3 j0 j1 r2 r1 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i0, ∑ r1, ∑ i1, ∑ j2, ∑ j3, ∑ i2, ∑ i3, ∑ j0, ∑ j1,
            F i0 i1 j2 j3 i2 i3 j0 j1 r2 r1 := Finset.sum_comm
      _ = ∑ i0, ∑ i1, ∑ r1, ∑ j2, ∑ j3, ∑ i2, ∑ i3, ∑ j0, ∑ j1,
            F i0 i1 j2 j3 i2 i3 j0 j1 r2 r1 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i0, ∑ i1, ∑ j2, ∑ r1, ∑ j3, ∑ i2, ∑ i3, ∑ j0, ∑ j1,
            F i0 i1 j2 j3 i2 i3 j0 j1 r2 r1 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i0, ∑ i1, ∑ j2, ∑ j3, ∑ r1, ∑ i2, ∑ i3, ∑ j0, ∑ j1,
            F i0 i1 j2 j3 i2 i3 j0 j1 r2 r1 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hreord2]
  refine Finset.sum_congr rfl fun r2 _ => Finset.sum_congr rfl fun i0 _ =>
    Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun j2 _ =>
    Finset.sum_congr rfl fun j3 _ => Finset.sum_congr rfl fun r1 _ =>
    Finset.sum_congr rfl fun i2 _ => Finset.sum_congr rfl fun i3 _ =>
    Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun j1 _ => by ring

/-- Core bidegree-(2,2) inequality (`PROOF_v40.md §2`):
`Re Tr(Z G_+ Z G_+) ≤ 12 (Re Tr(Z G_+))^2` and `0 ≤ Re Tr(Z G_+)`. -/
theorem bideg22_sideA_bound {N M : ℕ} (psi : Fin N × Fin M → ℂ)
    (hpsi : (star psi ⬝ᵥ psi).re = 1)
    {Z : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ}
    (hZh : Z.IsHermitian)
    (hZcond : ∀ (a : Fin N → ℂ) (b : Fin M → ℂ),
      (star (fun q : Fin N × Fin M => a q.1 * b q.2) ⬝ᵥ psi) = 0 →
      0 ≤ (star (fun q : Fin N × Fin M => a q.1 * b q.2) ⬝ᵥ
            Z.mulVec (fun q => a q.1 * b q.2)).re) :
    0 ≤ (Z * Gplus psi).trace.re ∧
    (Z * Gplus psi * Z * Gplus psi).trace.re ≤ 12 * ((Z * Gplus psi).trace.re) ^ 2 := by
  let L (g : Fin N → ℂ) := extL psi Z g
  let Mmat := extMmat psi Z
  have hM_psd : Mmat.PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext r1 r2
      simp only [Mmat, extMmat, conjTranspose_apply, Wick4.expect, star_sum, star_mul,
        Complex.star_def, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hLh := (extL_posSemidef psi hZh hZcond (Wick4.vec s)).isHermitian
      have h := congrFun (congrFun hLh.eq r1) r2
      simp only [conjTranspose_apply, Complex.star_def] at h
      change (starRingEnd ℂ) ((extF psi (Wick4.vec s) * Z * (extF psi (Wick4.vec s))ᴴ) r2 r1) *
          (Wick4.weight s : ℂ) =
        (Wick4.weight s : ℂ) * (extF psi (Wick4.vec s) * Z * (extF psi (Wick4.vec s))ᴴ) r1 r2
      rw [h]; ring
    · intro w
      have hquad : star w ⬝ᵥ Mmat.mulVec w =
          Wick4.expect (fun s : Wick4.Sample (Fin N) => star w ⬝ᵥ (L (Wick4.vec s)).mulVec w) := by
        simp only [Mmat, extMmat, L, dotProduct, mulVec, Wick4.expect]
        have h1 (r1 : Fin M × Fin M) :
            star w r1 * ∑ r2, (∑ s, (Wick4.weight s : ℂ) * extL psi Z (Wick4.vec s) r1 r2) * w r2 =
            ∑ s, (Wick4.weight s : ℂ) * (star w r1 * ∑ r2, extL psi Z (Wick4.vec s) r1 r2 * w r2) := by
          trans ∑ r2, ∑ s, star w r1 * ((Wick4.weight s : ℂ) * extL psi Z (Wick4.vec s) r1 r2 * w r2)
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r2 _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r2 _ => by ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
      rw [hquad, Complex.nonneg_iff]
      constructor
      · refine Wick4.expect_re_nonneg fun s => ?_
        exact (Complex.nonneg_iff.mp
          ((extL_posSemidef psi hZh hZcond (Wick4.vec s)).dotProduct_mulVec_nonneg w)).1
      · simp only [Wick4.expect, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
        refine (Finset.sum_eq_zero fun s _ => ?_).symm
        have him := (Complex.nonneg_iff.mp
          ((extL_posSemidef psi hZh hZcond (Wick4.vec s)).dotProduct_mulVec_nonneg w)).2.symm
        dsimp only [L, extL]
        rw [him, mul_zero]
  have htrM : Mmat.trace = (Z * Gplus psi).trace := by
    have h1 : Mmat.trace =
        Wick4.expect (fun s : Wick4.Sample (Fin N) => (L (Wick4.vec s)).trace) := by
      simp only [Mmat, extMmat, L, Matrix.trace, Matrix.diag_apply, Wick4.expect_sum]
    rw [h1]
    have hcyc (s : Wick4.Sample (Fin N)) :
        (L (Wick4.vec s)).trace = (Z * ((extF psi (Wick4.vec s))ᴴ * extF psi (Wick4.vec s))).trace := by
      dsimp only [L, extL]; rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hexp_s (s : Wick4.Sample (Fin N)) :
        (L (Wick4.vec s)).trace =
        ∑ p : Fin N × Fin M, ∑ q : Fin N × Fin M,
          Z p q * ((extF psi (Wick4.vec s))ᴴ * extF psi (Wick4.vec s)) q p := by
      rw [hcyc s]
      unfold Matrix.trace
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
    simp_rw [hexp_s, Wick4.expect_sum, Wick4.expect_mul_left]
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [expect_extF_conj_mul psi hpsi q p]
  have htrM_nn : 0 ≤ (Z * Gplus psi).trace.re := by
    rw [← htrM]
    exact (Complex.nonneg_iff.mp hM_psd.trace_nonneg).1
  refine ⟨htrM_nn, ?_⟩
  have hglobal := Wick4.expect_re_nonneg (bideg22_ptwise_ineq psi hZh hZcond)
  let C0 : ℂ := ∑ r1 : Fin M × Fin M, ∑ r2 : Fin M × Fin M, extCoeff psi Z 0 r1 r2 r2 r1
  let C1 : ℂ := ∑ r1 : Fin M × Fin M, ∑ r2 : Fin M × Fin M, extCoeff psi Z 1 r1 r2 r2 r1
  let C2 : ℂ := ∑ r1 : Fin M × Fin M, ∑ r2 : Fin M × Fin M, extCoeff psi Z 2 r1 r2 r2 r1
  have hcoeff0 := bideg22_coeff0 psi Z
  have hcoeff2_tr : C2 = (Z * Gplus psi * Z * Gplus psi).trace := bideg22_coeff2_tr psi hpsi Z
  have htrLL (j k : Fin 6) :
      Wick4.expect (fun st : Wick4.Sample (Fin 2 × Fin N) =>
        (L (linG st (pauliU j)) * L (linG st (pauliU k))).trace) =
      C0 +
      C1 * ((∑ a : Fin 2, pauliU j a * star (pauliU k a)) *
        (∑ a : Fin 2, pauliU k a * star (pauliU j a))) +
      C2 * ((∑ a : Fin 2, pauliU j a * star (pauliU k a)) *
        (∑ a : Fin 2, pauliU k a * star (pauliU j a))) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Wick4.expect_sum, L]
    simp_rw [bideg22_exp_LL psi Z (pauliU j) (pauliU k) (pauliU_norm j) (pauliU_norm k)]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
    rfl
  have htr_tr_opp (k : Fin 6) :
      Wick4.expect (fun st : Wick4.Sample (Fin 2 × Fin N) =>
        (L (linG st (pauliU k))).trace * (L (linG st (pauliU (octOpp k)))).trace) =
      Mmat.trace * Mmat.trace := by
    have hrew (st : Wick4.Sample (Fin 2 × Fin N)) :
        (L (linG st (pauliU k))).trace * (L (linG st (pauliU (octOpp k)))).trace =
        ∑ r1 : Fin M × Fin M, ∑ r2 : Fin M × Fin M,
          L (linG st (pauliU k)) r1 r1 * L (linG st (pauliU (octOpp k))) r2 r2 := by
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r1 _ => Finset.mul_sum _ _ _
    simp_rw [hrew, Wick4.expect_sum, L,
      bideg22_exp_LL psi Z (pauliU k) (pauliU (octOpp k)) (pauliU_norm k) (pauliU_norm (octOpp k)),
      pauliU_orth_opp k, zero_mul, mul_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero,
      hcoeff0]
    simp only [Matrix.trace, Matrix.diag_apply, Mmat]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r1 _ => (Finset.mul_sum _ _ _).symm
  have htr_prod_opp (k : Fin 6) :
      Wick4.expect (fun st : Wick4.Sample (Fin 2 × Fin N) =>
        (L (linG st (pauliU k)) * L (linG st (pauliU (octOpp k)))).trace) =
      (Mmat * Mmat).trace := by
    rw [htrLL k (octOpp k), pauliU_orth_opp k, zero_mul, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, add_zero, add_zero]
    simp only [C0, hcoeff0, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Mmat]
  have hpauli_pair (j k : Fin 6) :
      (∑ a : Fin 2, pauliU j a * star (pauliU k a)) *
      (∑ a : Fin 2, pauliU k a * star (pauliU j a)) =
      if j = k then 1 else if k = octOpp j then 0 else (2 : ℂ)⁻¹ := by
    have hs2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [sq]; exact inv_sqrt2_mul_self_c
    have hs4 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 4 = (4 : ℂ)⁻¹ := by
      calc ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 4 = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2) ^ 2 := by ring
        _ = (4 : ℂ)⁻¹ := by rw [hs2]; norm_num
    fin_cases j <;> fin_cases k
    all_goals
      simp [Fin.sum_univ_two, pauliU, octOpp]
    all_goals ring_nf
    all_goals simp only [hs2, hs4, Complex.I_sq]
    all_goals norm_num
  have hpauli_r_sum :
      ∑ j : Fin 6, ∑ k : Fin 6,
        (∑ a : Fin 2, pauliU j a * star (pauliU k a)) *
        (∑ a : Fin 2, pauliU k a * star (pauliU j a)) = 18 := by
    simp_rw [hpauli_pair]
    simp [Fin.sum_univ_six, octOpp]; norm_num
  have hpauli_r2_sum :
      ∑ j : Fin 6, ∑ k : Fin 6,
        ((∑ a : Fin 2, pauliU j a * star (pauliU k a)) *
         (∑ a : Fin 2, pauliU k a * star (pauliU j a))) ^ 2 = 12 := by
    simp_rw [hpauli_pair]
    simp [Fin.sum_univ_six, octOpp]; norm_num
  -- Expand `∑ k, tr((P2k k)^2)` for fixed `st`!
  have hP2_expand (st : Wick4.Sample (Fin 2 × Fin N)) :
      let Lk (k : Fin 6) := L (linG st (pauliU k))
      let Lavg := (6 : ℂ)⁻¹ • ∑ j : Fin 6, Lk j
      let P2k (k : Fin 6) := (2 : ℂ)⁻¹ • (Lk k + Lk (octOpp k)) - Lavg
      ∑ k : Fin 6, (P2k k * P2k k).trace =
      (2 : ℂ)⁻¹ * (∑ k : Fin 6, (Lk k * Lk k).trace +
        ∑ k : Fin 6, (Lk k * Lk (octOpp k)).trace) -
      (6 : ℂ)⁻¹ * ∑ j : Fin 6, ∑ k : Fin 6, (Lk j * Lk k).trace := by
    intro Lk Lavg P2k
    have hterm (k : Fin 6) :
        (P2k k * P2k k).trace =
        (4 : ℂ)⁻¹ * ((Lk k * Lk k).trace + 2 * (Lk k * Lk (octOpp k)).trace +
          (Lk (octOpp k) * Lk (octOpp k)).trace) -
        ((Lk k + Lk (octOpp k)) * Lavg).trace + (Lavg * Lavg).trace := by
      dsimp [P2k]
      have h1 : ((2 : ℂ)⁻¹ • (Lk k + Lk (octOpp k)) - Lavg) *
          ((2 : ℂ)⁻¹ • (Lk k + Lk (octOpp k)) - Lavg) =
          ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) •
            (Lk k * Lk k + Lk k * Lk (octOpp k) + Lk (octOpp k) * Lk k +
              Lk (octOpp k) * Lk (octOpp k)) -
          (2 : ℂ)⁻¹ • ((Lk k + Lk (octOpp k)) * Lavg) -
          (2 : ℂ)⁻¹ • (Lavg * (Lk k + Lk (octOpp k))) +
          Lavg * Lavg := by
        let A := Lk k + Lk (octOpp k)
        change ((2 : ℂ)⁻¹ • A - Lavg) * ((2 : ℂ)⁻¹ • A - Lavg) =
          ((2 : ℂ)⁻¹ * (2 : ℂ)⁻¹) •
            (Lk k * Lk k + Lk k * Lk (octOpp k) + Lk (octOpp k) * Lk k +
              Lk (octOpp k) * Lk (octOpp k)) -
          (2 : ℂ)⁻¹ • (A * Lavg) - (2 : ℂ)⁻¹ • (Lavg * A) + Lavg * Lavg
        have hadd : A * A = Lk k * Lk k + Lk k * Lk (octOpp k) + Lk (octOpp k) * Lk k +
            Lk (octOpp k) * Lk (octOpp k) := by
          dsimp [A]; rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          smul_sub, smul_add, smul_smul, hadd]
        abel
      rw [h1]
      simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      rw [Matrix.trace_mul_comm (Lk (octOpp k)) (Lk k), Matrix.trace_mul_comm Lavg]
      ring
    have hopp_sum : ∑ k : Fin 6, (Lk (octOpp k) * Lk (octOpp k)).trace =
        ∑ k : Fin 6, (Lk k * Lk k).trace := by
      simp [Fin.sum_univ_six, octOpp]; ring
    have hmid : ∑ k : Fin 6, ((Lk k + Lk (octOpp k)) * Lavg).trace =
        12 * (Lavg * Lavg).trace := by
      rw [← Matrix.trace_sum, ← Matrix.sum_mul]
      have hsum_add : ∑ k : Fin 6, (Lk k + Lk (octOpp k)) = (12 : ℂ) • Lavg := by
        rw [Finset.sum_add_distrib]
        have h1 : ∑ k : Fin 6, Lk (octOpp k) = ∑ k : Fin 6, Lk k := by
          simp [Fin.sum_univ_six, octOpp]; abel
        rw [h1]
        dsimp [Lavg]
        rw [smul_smul]; norm_num; rw [two_smul]
      rw [hsum_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have hLavg2 : (Lavg * Lavg).trace =
        (36 : ℂ)⁻¹ * ∑ j : Fin 6, ∑ k : Fin 6, (Lk j * Lk k).trace := by
      dsimp [Lavg]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
        Matrix.sum_mul, Matrix.trace_sum]
      simp_rw [Matrix.mul_sum, Matrix.trace_sum]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hopp_sum, hmid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, hLavg2]
    ring
  -- Take `Wick4.expect` of `hglobal`!
  have hglobal_eval :
      Wick4.expect (fun st : Wick4.Sample (Fin 2 × Fin N) =>
        let Lk (k : Fin 6) := L (linG st (pauliU k))
        let Lavg := (6 : ℂ)⁻¹ • ∑ j : Fin 6, Lk j
        let P2k (k : Fin 6) := (2 : ℂ)⁻¹ • (Lk k + Lk (octOpp k)) - Lavg
        ∑ k : Fin 6, (Lk k).trace * (Lk (octOpp k)).trace +
        ∑ k : Fin 6, (Lk k * Lk (octOpp k)).trace -
        ∑ k : Fin 6, (P2k k * P2k k).trace) =
      6 * (Mmat.trace * Mmat.trace + (Mmat * Mmat).trace) - C2 := by
    have hP2_eval (st : Wick4.Sample (Fin 2 × Fin N)) := hP2_expand st
    dsimp only at hP2_eval ⊢
    simp only [hP2_eval, Wick4.expect_sub, Wick4.expect_add, Wick4.expect_mul_left,
      Wick4.expect_sum, htr_tr_opp, htr_prod_opp, htrLL]
    have hself (k : Fin 6) :
        (∑ a : Fin 2, pauliU k a * star (pauliU k a)) *
        (∑ a : Fin 2, pauliU k a * star (pauliU k a)) = 1 := by
      rw [pauliU_norm k, mul_one]
    simp_rw [hself, one_pow, mul_one]
    have hdbl :
        ∑ j : Fin 6, ∑ k : Fin 6,
          (C0 + C1 * ((∑ a : Fin 2, pauliU j a * star (pauliU k a)) *
              (∑ a : Fin 2, pauliU k a * star (pauliU j a))) +
           C2 * ((∑ a : Fin 2, pauliU j a * star (pauliU k a)) *
              (∑ a : Fin 2, pauliU k a * star (pauliU j a))) ^ 2) =
        36 * C0 + 18 * C1 + 12 * C2 := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpauli_r_sum, hpauli_r2_sum]
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hdbl]
    have hC0_eq : C0 = (Mmat * Mmat).trace := by
      dsimp only [C0, Mmat]
      simp only [hcoeff0, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [hC0_eq]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hglobal_eval, hcoeff2_tr] at hglobal
  -- Use `Mmat.PosSemidef` (`tr(Mmat^2) ≤ (tr Mmat)^2`) to conclude `tr(Z G_+ Z G_+) ≤ 12 (tr(Z G_+))^2`!
  have hMtr_real : Mmat.trace = (Mmat.trace.re : ℂ) := by
    apply Complex.ext
    · simp
    · exact (Complex.nonneg_iff.mp hM_psd.trace_nonneg).2.symm
  have hM2_le : (Mmat * Mmat).trace.re ≤ (Mmat.trace.re) ^ 2 := by
    have he2 := CondPuritySquare.e2_nonneg_of_posSemidef hM_psd
    rw [hMtr_real, ← Complex.ofReal_pow, Complex.sub_re, Complex.ofReal_re] at he2
    linarith
  have hre : (6 * (Mmat.trace * Mmat.trace + (Mmat * Mmat).trace) -
      (Z * Gplus psi * Z * Gplus psi).trace).re =
      6 * ((Mmat.trace.re) ^ 2 + (Mmat * Mmat).trace.re) -
        (Z * Gplus psi * Z * Gplus psi).trace.re := by
    rw [hMtr_real, ← Complex.ofReal_mul, ← sq]
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  rw [hre, htrM] at hglobal
  rw [htrM] at hM2_le
  linarith

/-! ## Section 3: Combining Both Sides and Proving Theorem 6 -/

/-- Elementary 4-line square-root inequality on `[-p, p]^2`:
`2 √(1 - p^2) ≤ √((1 + x)(1 + y)) + √((1 - x)(1 - y))`. -/
theorem corner_sqrt_lb {p x y : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hx : -p ≤ x ∧ x ≤ p) (hy : -p ≤ y ∧ y ≤ p) :
    2 * Real.sqrt (1 - p ^ 2) ≤
      Real.sqrt ((1 + x) * (1 + y)) + Real.sqrt ((1 - x) * (1 - y)) := by
  have hp2 : 0 ≤ 1 - p ^ 2 := by nlinarith
  have h1px : 0 ≤ 1 + x := by linarith
  have h1mx : 0 ≤ 1 - x := by linarith
  have h1py : 0 ≤ 1 + y := by linarith
  have h1my : 0 ≤ 1 - y := by linarith
  have hx2 : 1 - p ^ 2 ≤ 1 - x ^ 2 := by nlinarith
  have hy2 : 1 - p ^ 2 ≤ 1 - y ^ 2 := by nlinarith
  have hxy : -p ^ 2 ≤ x * y := by nlinarith
  have hprod_lb : 1 - p ^ 2 ≤ Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)) := by
    rw [← Real.sqrt_sq hp2]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsq : (2 * Real.sqrt (1 - p ^ 2)) ^ 2 ≤
      (Real.sqrt ((1 + x) * (1 + y)) + Real.sqrt ((1 - x) * (1 - y))) ^ 2 := by
    have h1 : (2 * Real.sqrt (1 - p ^ 2)) ^ 2 = 4 * (1 - p ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hp2]; ring
    have h2 : (Real.sqrt ((1 + x) * (1 + y)) + Real.sqrt ((1 - x) * (1 - y))) ^ 2 =
        2 * (1 + x * y) + 2 * Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)) := by
      have ha : Real.sqrt ((1 + x) * (1 + y)) ^ 2 = (1 + x) * (1 + y) :=
        Real.sq_sqrt (mul_nonneg h1px h1py)
      have hb : Real.sqrt ((1 - x) * (1 - y)) ^ 2 = (1 - x) * (1 - y) :=
        Real.sq_sqrt (mul_nonneg h1mx h1my)
      have hab : Real.sqrt ((1 + x) * (1 + y)) * Real.sqrt ((1 - x) * (1 - y)) =
          Real.sqrt ((1 - x ^ 2) * (1 - y ^ 2)) := by
        rw [← Real.sqrt_mul (mul_nonneg h1px h1py)]
        congr 1; ring
      linear_combination ha + hb + 2 * hab
    rw [h1, h2]
    linarith
  nlinarith [Real.sqrt_nonneg (1 - p ^ 2), Real.sqrt_nonneg ((1 + x) * (1 + y)),
    Real.sqrt_nonneg ((1 - x) * (1 - y))]

/-- Discrete `L^2` Minkowski inequality: `√(∑ (a_i + b_i)^2) ≤ √(∑ a_i^2) + √(∑ b_i^2)`. -/
theorem sqrt_sum_sq_add_le {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    Real.sqrt (∑ i : ι, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i : ι, a i ^ 2) + Real.sqrt (∑ i : ι, b i ^ 2) := by
  have ha : 0 ≤ ∑ i : ι, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hb : 0 ≤ ∑ i : ι, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hab : 0 ≤ ∑ i : ι, (a i + b i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : (∑ i : ι, a i * b i) ^ 2 ≤ (∑ i : ι, a i ^ 2) * (∑ i : ι, b i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hdot : ∑ i : ι, a i * b i ≤ Real.sqrt (∑ i : ι, a i ^ 2) * Real.sqrt (∑ i : ι, b i ^ 2) := by
    rw [← Real.sqrt_mul ha]
    exact Real.le_sqrt_of_sq_le hcs
  have hsq : ∑ i : ι, (a i + b i) ^ 2 ≤
      (Real.sqrt (∑ i : ι, a i ^ 2) + Real.sqrt (∑ i : ι, b i ^ 2)) ^ 2 := by
    have hexp : ∑ i : ι, (a i + b i) ^ 2 =
        (∑ i : ι, a i ^ 2) + 2 * (∑ i : ι, a i * b i) + (∑ i : ι, b i ^ 2) := by
      simp_rw [add_sq, Finset.sum_add_distrib]
      have : ∀ i : ι, 2 * a i * b i = 2 * (a i * b i) := fun i => by ring
      simp_rw [this, ← Finset.mul_sum]
    have hrhs : (Real.sqrt (∑ i : ι, a i ^ 2) + Real.sqrt (∑ i : ι, b i ^ 2)) ^ 2 =
        (∑ i : ι, a i ^ 2) + 2 * (Real.sqrt (∑ i : ι, a i ^ 2) * Real.sqrt (∑ i : ι, b i ^ 2)) +
        (∑ i : ι, b i ^ 2) := by
      linear_combination Real.sq_sqrt ha + Real.sq_sqrt hb
    rw [hexp, hrhs]; linarith
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), hsq⟩

/-- Theorem 6 (`conditional_purity_all_dims`):
`(1 - p^2) Re Tr(Z^2) ≤ 12 (Re Tr Z)^2` in all rectangular dimensions `2 ≤ N, 2 ≤ M`. -/
theorem conditional_purity_all_dims_proof
    (N M : ℕ) (_hN : 2 ≤ N) (_hM : 2 ≤ M)
    (psi : Fin N × Fin M → ℂ) (hpsi : (star psi ⬝ᵥ psi).re = 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hschmidt : ∀ (a : Fin N → ℂ) (b : Fin M → ℂ),
      (star a ⬝ᵥ a).re = 1 → (star b ⬝ᵥ b).re = 1 →
      Complex.normSq (star (fun q : Fin N × Fin M => a q.1 * b q.2) ⬝ᵥ psi) ≤ p)
    (Z : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hZherm : Z.IsHermitian) (hZpsi : Z.mulVec psi = 0)
    (hZcond : ∀ (a : Fin N → ℂ) (b : Fin M → ℂ),
      (star (fun q : Fin N × Fin M => a q.1 * b q.2) ⬝ᵥ psi) = 0 →
      0 ≤ (star (fun q : Fin N × Fin M => a q.1 * b q.2) ⬝ᵥ
            Z.mulVec (fun q => a q.1 * b q.2)).re) :
    (1 - p ^ 2) * (Z * Z).trace.re ≤ 12 * (Z.trace.re) ^ 2 := by
  -- Side A bound from `bideg22_sideA_bound`.
  obtain ⟨hmuP_nn, hboundP⟩ := bideg22_sideA_bound psi hpsi hZherm hZcond
  -- Side B bound by swapping the two tensor factors `(i, j) ↔ (j, i)`.
  let psi' : Fin M × Fin N → ℂ := fun q => psi (q.2, q.1)
  let Z' : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ := fun r s => Z (r.2, r.1) (s.2, s.1)
  have hpsi' : (star psi' ⬝ᵥ psi').re = 1 := by
    rw [← hpsi]
    simp only [psi', dotProduct, Fintype.sum_prod_type, Pi.star_apply, Complex.re_sum]
    exact Finset.sum_comm
  have hZ'h : Z'.IsHermitian := by
    ext r s
    rw [conjTranspose_apply]
    have h := congrFun (congrFun hZherm.eq (r.2, r.1)) (s.2, s.1)
    simpa [Z', conjTranspose_apply] using h
  have hZ'cond : ∀ (a : Fin M → ℂ) (b : Fin N → ℂ),
      (star (fun q : Fin M × Fin N => a q.1 * b q.2) ⬝ᵥ psi') = 0 →
      0 ≤ (star (fun q : Fin M × Fin N => a q.1 * b q.2) ⬝ᵥ
            Z'.mulVec (fun q => a q.1 * b q.2)).re := by
    intro a b horth
    have horth' : star (fun q : Fin N × Fin M => b q.1 * a q.2) ⬝ᵥ psi = 0 := by
      rw [← horth]
      simp only [psi', dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hquad : star (fun q : Fin M × Fin N => a q.1 * b q.2) ⬝ᵥ
        Z'.mulVec (fun q => a q.1 * b q.2) =
        star (fun q : Fin N × Fin M => b q.1 * a q.2) ⬝ᵥ
          Z.mulVec (fun q => b q.1 * a q.2) := by
      simp only [Z', dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, star_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hquad]
    exact hZcond b a horth'
  obtain ⟨hmuM_nn', hboundM'⟩ := bideg22_sideA_bound psi' hpsi' hZ'h hZ'cond
  let Ppsi : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ := vecMulVec psi (star psi)
  let PiA : Matrix (Fin N) (Fin N) ℂ := fun i k => ∑ j : Fin M, psi (i, j) * star (psi (k, j))
  let PiB : Matrix (Fin M) (Fin M) ℂ := fun j l => ∑ i : Fin N, psi (i, j) * star (psi (i, l))
  let J : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ :=
    PiA ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ) - (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ PiB
  let Gminus : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ := 1 - Ppsi - J
  have hGminus_eq (r s : Fin M × Fin N) :
      Gplus psi' r s = Gminus (r.2, r.1) (s.2, s.1) := by
    rcases r with ⟨r1, r2⟩; rcases s with ⟨s1, s2⟩
    simp only [Gplus, Gminus, J, Ppsi, PiA, PiB, psi', Matrix.sub_apply, Matrix.add_apply,
      Matrix.one_apply, vecMulVec_apply, Pi.star_apply, Matrix.kroneckerMap, Prod.mk.injEq]
    by_cases h1 : r1 = s1 <;> by_cases h2 : r2 = s2 <;> simp [h1, h2]
    ring
  have htr_minus : (Z' * Gplus psi').trace = (Z * Gminus).trace := by
    simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hGminus_eq]
    simp only [Z', Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have htr2_minus : (Z' * Gplus psi' * Z' * Gplus psi').trace =
      (Z * Gminus * Z * Gminus).trace := by
    have hZG (r s : Fin M × Fin N) :
        (Z' * Gplus psi') r s = (Z * Gminus) (r.2, r.1) (s.2, s.1) := by
      simp_rw [Matrix.mul_apply, hGminus_eq]
      simp only [Z', Fintype.sum_prod_type]
      exact Finset.sum_comm
    have h1 : (Z' * Gplus psi' * Z' * Gplus psi') = (Z' * Gplus psi') * (Z' * Gplus psi') := by
      simp only [Matrix.mul_assoc]
    have h2 : (Z * Gminus * Z * Gminus) = (Z * Gminus) * (Z * Gminus) := by
      simp only [Matrix.mul_assoc]
    rw [h1, h2]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, hZG]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [htr_minus] at hmuM_nn' hboundM'
  rw [htr2_minus] at hboundM'
  have hZPi : Z * Ppsi = 0 := by
    ext r s
    have h0 := congrFun hZpsi r
    simp only [Matrix.mul_apply, Ppsi, vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
    simp only [mulVec, dotProduct, Pi.zero_apply] at h0
    have hfact : ∑ t : Fin N × Fin M, Z r t * (psi t * star (psi s)) =
        (∑ t : Fin N × Fin M, Z r t * psi t) * star (psi s) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun t _ => by ring
    rw [hfact, h0, zero_mul]
  have hZGp : Z * Gplus psi = Z * (1 + J) := by
    have hG : Gplus psi = 1 - Ppsi + J := by
      ext r s; simp only [Gplus, J, Ppsi, PiA, PiB, Matrix.sub_apply, Matrix.add_apply]; ring
    rw [hG, Matrix.mul_add, Matrix.mul_sub, hZPi, sub_zero, ← Matrix.mul_add]
  have hZGm : Z * Gminus = Z * (1 - J) := by
    dsimp only [Gminus]
    rw [Matrix.mul_sub, Matrix.mul_sub, hZPi, sub_zero, ← Matrix.mul_sub]
  have hmu_sum : (Z * Gplus psi).trace.re + (Z * Gminus).trace.re = 2 * Z.trace.re := by
    rw [hZGp, hZGm, ← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add]
    have h1 : (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) + J + (1 - J) = (2 : ℂ) • 1 := by
      ext r s; simp; ring
    rw [h1, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  have hPiA_h : PiA.IsHermitian := by
    ext i k
    rw [conjTranspose_apply]
    simp only [PiA, star_sum, star_mul, star_star]
  have hPiB_h : PiB.IsHermitian := by
    ext j l
    rw [conjTranspose_apply]
    simp only [PiB, star_sum, star_mul, star_star]
  have hPiA_ev (i : Fin N) : 0 ≤ hPiA_h.eigenvalues i ∧ hPiA_h.eigenvalues i ≤ p := by
    let UA0 : Matrix (Fin N) (Fin N) ℂ := hPiA_h.eigenvectorUnitary
    have hUA0' : UA0ᴴ * UA0 = 1 := by
      simpa [UA0, Matrix.star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hPiA_h.eigenvectorUnitary
    let v : Fin N → ℂ := fun k => UA0 k i
    have hv_unit : (star v ⬝ᵥ v).re = 1 := by
      have h := congrFun (congrFun hUA0' i) i
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at h
      have := congrArg Complex.re h
      simpa [dotProduct, v, Pi.star_apply] using this
    have hv_quad : (star v ⬝ᵥ PiA.mulVec v).re = hPiA_h.eigenvalues i := by
      have hspec : PiA = UA0 * diagonal (fun k => (hPiA_h.eigenvalues k : ℂ)) * UA0ᴴ := by
        simpa [UA0, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Function.comp_def] using hPiA_h.spectral_theorem
      have hPv : PiA.mulVec v = (hPiA_h.eigenvalues i : ℂ) • v := by
        have hcol : v = UA0.mulVec (fun k => if k = i then 1 else 0) := by
          funext k; simp [mulVec, dotProduct, v]
        conv_lhs => rw [hcol, hspec]
        rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUA0', Matrix.mul_one, ← mulVec_mulVec]
        have hd : (diagonal (fun k => (hPiA_h.eigenvalues k : ℂ))).mulVec
            (fun k => if k = i then 1 else 0) =
            (hPiA_h.eigenvalues i : ℂ) • (fun k => if k = i then 1 else 0) := by
          funext k; simp [mulVec, dotProduct, diagonal_apply]
          by_cases hk : k = i <;> simp [hk]
        rw [hd, mulVec_smul, ← hcol]
      rw [hPv, dotProduct_smul, smul_eq_mul]
      have hv_real : star v ⬝ᵥ v = 1 := by
        apply Complex.ext
        · exact hv_unit
        · simp [dotProduct, Complex.im_sum, Pi.star_apply, conj_mul_eq_normSq]
      rw [hv_real, mul_one, Complex.ofReal_re]
    let w : Fin M → ℂ := fun j => ∑ k : Fin N, star (v k) * psi (k, j)
    have hw_sq : (star v ⬝ᵥ PiA.mulVec v).re = ∑ j : Fin M, Complex.normSq (w j) := by
      have heq : star v ⬝ᵥ PiA.mulVec v = ∑ j : Fin M, star (w j) * w j := by
        have hL : star v ⬝ᵥ PiA.mulVec v =
            ∑ k : Fin N, ∑ l : Fin N, ∑ j : Fin M,
              star (v k) * (psi (k, j) * star (psi (l, j)) * v l) := by
          simp only [dotProduct, mulVec, PiA, Pi.star_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
        have hR : ∑ j : Fin M, star (w j) * w j =
            ∑ j : Fin M, ∑ l : Fin N, ∑ k : Fin N,
              (star (psi (l, j)) * v l) * (star (v k) * psi (k, j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [w, star_sum, star_mul, star_star]
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
        rw [hL, hR]
        calc ∑ k : Fin N, ∑ l : Fin N, ∑ j : Fin M,
                star (v k) * (psi (k, j) * star (psi (l, j)) * v l)
            = ∑ k : Fin N, ∑ j : Fin M, ∑ l : Fin N,
                star (v k) * (psi (k, j) * star (psi (l, j)) * v l) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j : Fin M, ∑ k : Fin N, ∑ l : Fin N,
                star (v k) * (psi (k, j) * star (psi (l, j)) * v l) := Finset.sum_comm
          _ = ∑ j : Fin M, ∑ l : Fin N, ∑ k : Fin N,
                (star (psi (l, j)) * v l) * (star (v k) * psi (k, j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
      rw [heq, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Complex.star_def, conj_mul_eq_normSq, Complex.ofReal_re]
    rw [← hv_quad, hw_sq]
    refine ⟨Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _, ?_⟩
    by_cases hw0 : ∑ j : Fin M, Complex.normSq (w j) = 0
    · linarith
    have hw_pos : 0 < ∑ j : Fin M, Complex.normSq (w j) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _) (Ne.symm hw0)
    let r : ℝ := Real.sqrt (∑ j : Fin M, Complex.normSq (w j))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_pos
    let b : Fin M → ℂ := fun j => ((r⁻¹ : ℝ) : ℂ) * w j
    have hb_unit : (star b ⬝ᵥ b).re = 1 := by
      simp only [dotProduct, b, Pi.star_apply, Complex.re_sum, star_mul, Complex.star_def,
        Complex.conj_ofReal]
      have h1 : ∀ j : Fin M,
          ((starRingEnd ℂ) (w j) * (r : ℂ)⁻¹ * ((r : ℂ)⁻¹ * w j)).re =
          r⁻¹ ^ 2 * Complex.normSq (w j) := fun j => by
        have : (starRingEnd ℂ) (w j) * (r : ℂ)⁻¹ * ((r : ℂ)⁻¹ * w j) =
            ((r⁻¹ ^ 2 * Complex.normSq (w j) : ℝ) : ℂ) := by
          push_cast; rw [← conj_mul_eq_normSq]; ring
        rw [this, Complex.ofReal_re]
      simp_rw [Complex.ofReal_inv, h1, ← Finset.mul_sum]
      rw [inv_pow, Real.sq_sqrt hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
    have hsch := hschmidt v b hv_unit hb_unit
    have hovl : star (fun q : Fin N × Fin M => v q.1 * b q.2) ⬝ᵥ psi = (r : ℂ) := by
      simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_mul, b, Complex.star_def,
        map_inv₀, Complex.conj_ofReal, Complex.ofReal_inv]
      calc ∑ k : Fin N, ∑ j : Fin M, (starRingEnd ℂ) (w j) * (r : ℂ)⁻¹ * (starRingEnd ℂ) (v k) * psi (k, j)
          = ∑ j : Fin M, (r : ℂ)⁻¹ * ((starRingEnd ℂ) (w j) * w j) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hwj : w j = ∑ k : Fin N, (starRingEnd ℂ) (v k) * psi (k, j) := by
              simp only [w, Complex.star_def]
            conv_rhs => arg 2; arg 2; rw [hwj]
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = (r : ℂ)⁻¹ * ∑ j : Fin M, ((Complex.normSq (w j) : ℝ) : ℂ) := by
            rw [← Finset.mul_sum]
            exact congrArg _ (Finset.sum_congr rfl fun j _ => conj_mul_eq_normSq (w j))
        _ = (r : ℂ) := by
            rw [← Complex.ofReal_sum, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
            congr 1
            have : ∑ j : Fin M, Complex.normSq (w j) = r * r := (Real.mul_self_sqrt hw_pos.le).symm
            rw [this, ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
    rw [hovl, Complex.normSq_ofReal, Real.mul_self_sqrt hw_pos.le] at hsch
    exact hsch
  have hPiB_ev (j : Fin M) : 0 ≤ hPiB_h.eigenvalues j ∧ hPiB_h.eigenvalues j ≤ p := by
    let UB0 : Matrix (Fin M) (Fin M) ℂ := hPiB_h.eigenvectorUnitary
    have hUB0' : UB0ᴴ * UB0 = 1 := by
      simpa [UB0, Matrix.star_eq_conjTranspose] using
        Unitary.coe_star_mul_self hPiB_h.eigenvectorUnitary
    let v : Fin M → ℂ := fun l => UB0 l j
    have hv_unit : (star v ⬝ᵥ v).re = 1 := by
      have h := congrFun (congrFun hUB0' j) j
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at h
      have := congrArg Complex.re h
      simpa [dotProduct, v, Pi.star_apply] using this
    have hv_quad : (star v ⬝ᵥ PiB.mulVec v).re = hPiB_h.eigenvalues j := by
      have hspec : PiB = UB0 * diagonal (fun l => (hPiB_h.eigenvalues l : ℂ)) * UB0ᴴ := by
        simpa [UB0, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Function.comp_def] using hPiB_h.spectral_theorem
      have hPv : PiB.mulVec v = (hPiB_h.eigenvalues j : ℂ) • v := by
        have hcol : v = UB0.mulVec (fun l => if l = j then 1 else 0) := by
          funext l; simp [mulVec, dotProduct, v]
        conv_lhs => rw [hcol, hspec]
        rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUB0', Matrix.mul_one, ← mulVec_mulVec]
        have hd : (diagonal (fun l => (hPiB_h.eigenvalues l : ℂ))).mulVec
            (fun l => if l = j then 1 else 0) =
            (hPiB_h.eigenvalues j : ℂ) • (fun l => if l = j then 1 else 0) := by
          funext l; simp [mulVec, dotProduct, diagonal_apply]
          by_cases hl : l = j <;> simp [hl]
        rw [hd, mulVec_smul, ← hcol]
      rw [hPv, dotProduct_smul, smul_eq_mul]
      have hv_real : star v ⬝ᵥ v = 1 := by
        apply Complex.ext
        · exact hv_unit
        · simp [dotProduct, Complex.im_sum, Pi.star_apply, conj_mul_eq_normSq]
      rw [hv_real, mul_one, Complex.ofReal_re]
    let w : Fin N → ℂ := fun i => ∑ l : Fin M, star (v l) * psi (i, l)
    have hw_sq : (star v ⬝ᵥ PiB.mulVec v).re = ∑ i : Fin N, Complex.normSq (w i) := by
      have heq : star v ⬝ᵥ PiB.mulVec v = ∑ i : Fin N, star (w i) * w i := by
        have hL : star v ⬝ᵥ PiB.mulVec v =
            ∑ k : Fin M, ∑ l : Fin M, ∑ i : Fin N,
              star (v k) * (psi (i, k) * star (psi (i, l)) * v l) := by
          simp only [dotProduct, mulVec, PiB, Pi.star_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
        have hR : ∑ i : Fin N, star (w i) * w i =
            ∑ i : Fin N, ∑ l : Fin M, ∑ k : Fin M,
              (star (psi (i, l)) * v l) * (star (v k) * psi (i, k)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [w, star_sum, star_mul, star_star]
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
        rw [hL, hR]
        calc ∑ k : Fin M, ∑ l : Fin M, ∑ i : Fin N,
                star (v k) * (psi (i, k) * star (psi (i, l)) * v l)
            = ∑ k : Fin M, ∑ i : Fin N, ∑ l : Fin M,
                star (v k) * (psi (i, k) * star (psi (i, l)) * v l) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ i : Fin N, ∑ k : Fin M, ∑ l : Fin M,
                star (v k) * (psi (i, k) * star (psi (i, l)) * v l) := Finset.sum_comm
          _ = ∑ i : Fin N, ∑ l : Fin M, ∑ k : Fin M,
                (star (psi (i, l)) * v l) * (star (v k) * psi (i, k)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
      rw [heq, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Complex.star_def, conj_mul_eq_normSq, Complex.ofReal_re]
    rw [← hv_quad, hw_sq]
    refine ⟨Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _, ?_⟩
    by_cases hw0 : ∑ i : Fin N, Complex.normSq (w i) = 0
    · linarith
    have hw_pos : 0 < ∑ i : Fin N, Complex.normSq (w i) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) (Ne.symm hw0)
    let r : ℝ := Real.sqrt (∑ i : Fin N, Complex.normSq (w i))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hw_pos
    let a : Fin N → ℂ := fun i => ((r⁻¹ : ℝ) : ℂ) * w i
    have ha_unit : (star a ⬝ᵥ a).re = 1 := by
      simp only [dotProduct, a, Pi.star_apply, Complex.re_sum, star_mul, Complex.star_def,
        Complex.conj_ofReal]
      have h1 : ∀ i : Fin N,
          ((starRingEnd ℂ) (w i) * (r : ℂ)⁻¹ * ((r : ℂ)⁻¹ * w i)).re =
          r⁻¹ ^ 2 * Complex.normSq (w i) := fun i => by
        have : (starRingEnd ℂ) (w i) * (r : ℂ)⁻¹ * ((r : ℂ)⁻¹ * w i) =
            ((r⁻¹ ^ 2 * Complex.normSq (w i) : ℝ) : ℂ) := by
          push_cast; rw [← conj_mul_eq_normSq]; ring
        rw [this, Complex.ofReal_re]
      simp_rw [Complex.ofReal_inv, h1, ← Finset.mul_sum]
      rw [inv_pow, Real.sq_sqrt hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
    have hsch := hschmidt a v ha_unit hv_unit
    have hovl : star (fun q : Fin N × Fin M => a q.1 * v q.2) ⬝ᵥ psi = (r : ℂ) := by
      simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_mul, a, Complex.star_def,
        map_inv₀, Complex.conj_ofReal, Complex.ofReal_inv]
      calc ∑ i : Fin N, ∑ l : Fin M, (starRingEnd ℂ) (v l) * ((starRingEnd ℂ) (w i) * (r : ℂ)⁻¹) * psi (i, l)
          = ∑ i : Fin N, (r : ℂ)⁻¹ * ((starRingEnd ℂ) (w i) * w i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hwi : w i = ∑ l : Fin M, (starRingEnd ℂ) (v l) * psi (i, l) := by
              simp only [w, Complex.star_def]
            conv_rhs => arg 2; arg 2; rw [hwi]
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => by ring
        _ = (r : ℂ)⁻¹ * ∑ i : Fin N, ((Complex.normSq (w i) : ℝ) : ℂ) := by
            rw [← Finset.mul_sum]
            exact congrArg _ (Finset.sum_congr rfl fun i _ => conj_mul_eq_normSq (w i))
        _ = (r : ℂ) := by
            rw [← Complex.ofReal_sum, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
            congr 1
            have : ∑ i : Fin N, Complex.normSq (w i) = r * r := (Real.mul_self_sqrt hw_pos.le).symm
            rw [this, ← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
    rw [hovl, Complex.normSq_ofReal, Real.mul_self_sqrt hw_pos.le] at hsch
    exact hsch
  -- Diagonalize `J` by `U = UA ⊗ UB`, yielding eigenvalues `γ (i, j) = α i - β j ∈ [-p, p]`.
  let UA : Matrix (Fin N) (Fin N) ℂ := hPiA_h.eigenvectorUnitary
  let UB : Matrix (Fin M) (Fin M) ℂ := hPiB_h.eigenvectorUnitary
  let U : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ := UA ⊗ₖ UB
  have hUA : UA * UAᴴ = 1 := by
    simpa [UA, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hPiA_h.eigenvectorUnitary
  have hUA' : UAᴴ * UA = 1 := by
    simpa [UA, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hPiA_h.eigenvectorUnitary
  have hUB : UB * UBᴴ = 1 := by
    simpa [UB, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hPiB_h.eigenvectorUnitary
  have hUB' : UBᴴ * UB = 1 := by
    simpa [UB, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hPiB_h.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := by
    dsimp [U]; rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUA, hUB, one_kronecker_one]
  have hUU' : Uᴴ * U = 1 := by
    dsimp [U]; rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUA', hUB', one_kronecker_one]
  let γ : Fin N × Fin M → ℝ := fun q => hPiA_h.eigenvalues q.1 - hPiB_h.eigenvalues q.2
  have hγ_bd (q : Fin N × Fin M) : -p ≤ γ q ∧ γ q ≤ p := by
    have hA := hPiA_ev q.1
    have hB := hPiB_ev q.2
    dsimp [γ]; constructor <;> linarith
  have hJ_diag : Uᴴ * J * U = diagonal (fun q => (γ q : ℂ)) := by
    have hspecA : UAᴴ * PiA * UA = diagonal (fun i => (hPiA_h.eigenvalues i : ℂ)) := by
      have hspec : PiA = UA * diagonal (fun i => (hPiA_h.eigenvalues i : ℂ)) * UAᴴ := by
        simpa [UA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Function.comp_def] using hPiA_h.spectral_theorem
      calc UAᴴ * PiA * UA = (UAᴴ * UA) * diagonal (fun i => (hPiA_h.eigenvalues i : ℂ)) * (UAᴴ * UA) := by
            conv_lhs => rw [hspec]
            simp only [Matrix.mul_assoc]
        _ = diagonal (fun i => (hPiA_h.eigenvalues i : ℂ)) := by rw [hUA', Matrix.one_mul, Matrix.mul_one]
    have hspecB : UBᴴ * PiB * UB = diagonal (fun j => (hPiB_h.eigenvalues j : ℂ)) := by
      have hspec : PiB = UB * diagonal (fun j => (hPiB_h.eigenvalues j : ℂ)) * UBᴴ := by
        simpa [UB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Function.comp_def] using hPiB_h.spectral_theorem
      calc UBᴴ * PiB * UB = (UBᴴ * UB) * diagonal (fun j => (hPiB_h.eigenvalues j : ℂ)) * (UBᴴ * UB) := by
            conv_lhs => rw [hspec]
            simp only [Matrix.mul_assoc]
        _ = diagonal (fun j => (hPiB_h.eigenvalues j : ℂ)) := by rw [hUB', Matrix.one_mul, Matrix.mul_one]
    dsimp [U, J]
    rw [conjTranspose_kronecker, Matrix.mul_sub, Matrix.sub_mul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.mul_one, hspecA, hspecB, hUA', hUB']
    ext ⟨i1, j1⟩ ⟨i2, j2⟩
    simp only [Matrix.sub_apply, kronecker_apply, diagonal_apply, Matrix.one_apply, γ, Prod.mk.injEq]
    by_cases h1 : i1 = i2 <;> by_cases h2 : j1 = j2 <;> simp [h1, h2]
  let Zhat : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ := Uᴴ * Z * U
  have hZhat_h : Zhat.IsHermitian := by
    dsimp [Zhat]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      conjTranspose_conjTranspose, hZherm.eq, ← Matrix.mul_assoc]
  have hZ2_eq : (Z * Z).trace.re = ∑ r : Fin N × Fin M, ∑ s : Fin N × Fin M, Complex.normSq (Zhat r s) := by
    have h1 : (Z * Z).trace = (Zhat * Zhat).trace := by
      have h2 : Zhat * Zhat = Uᴴ * (Z * Z) * U := by
        dsimp [Zhat]
        calc Uᴴ * Z * U * (Uᴴ * Z * U) = Uᴴ * Z * (U * Uᴴ) * Z * U := by simp only [Matrix.mul_assoc]
          _ = Uᴴ * (Z * Z) * U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [h2, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    rw [h1]
    have h3 : Zhat * Zhat = Zhatᴴ * Zhat := by rw [hZhat_h.eq]
    rw [h3, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
      Complex.star_def, conj_mul_eq_normSq, Complex.ofReal_re]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsym := congrFun (congrFun hZhat_h.eq r) s
    simp only [conjTranspose_apply, Complex.star_def] at hsym
    rw [← hsym, Complex.normSq_conj]
  have hZG_eval (sgn : ℝ) (D : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
      (hD : Uᴴ * D * U = diagonal (fun q => ((1 + sgn * γ q : ℝ) : ℂ))) :
      (Z * D * Z * D).trace.re =
      ∑ r : Fin N × Fin M, ∑ s : Fin N × Fin M,
        (1 + sgn * γ r) * (1 + sgn * γ s) * Complex.normSq (Zhat r s) := by
    have h1 : (Z * D * Z * D).trace =
        (Zhat * diagonal (fun q => ((1 + sgn * γ q : ℝ) : ℂ)) * Zhat *
          diagonal (fun q => ((1 + sgn * γ q : ℝ) : ℂ))).trace := by
      have h2 : Zhat * diagonal (fun q => ((1 + sgn * γ q : ℝ) : ℂ)) * Zhat *
          diagonal (fun q => ((1 + sgn * γ q : ℝ) : ℂ)) = Uᴴ * (Z * D * Z * D) * U := by
        rw [← hD]; dsimp [Zhat]
        calc Uᴴ * Z * U * (Uᴴ * D * U) * (Uᴴ * Z * U) * (Uᴴ * D * U)
            = Uᴴ * Z * (U * Uᴴ) * D * (U * Uᴴ) * Z * (U * Uᴴ) * D * U := by
              simp only [Matrix.mul_assoc]
          _ = Uᴴ * (Z * D * Z * D) * U := by
              simp only [hUU, Matrix.mul_one, Matrix.mul_assoc]
      rw [h2]
      conv_rhs => rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, diagonal_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte]
      rw [Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single s]
      · simp only [↓reduceIte]
        have hsym := congrFun (congrFun hZhat_h.eq r) s
        simp only [conjTranspose_apply, Complex.star_def] at hsym
        have hprod : Zhat r s * ((1 + sgn * γ s : ℝ) : ℂ) * Zhat s r * ((1 + sgn * γ r : ℝ) : ℂ) =
            (((1 + sgn * γ r) * (1 + sgn * γ s) * Complex.normSq (Zhat r s) : ℝ) : ℂ) := by
          have : Zhat r s * Zhat s r = ((Complex.normSq (Zhat r s) : ℝ) : ℂ) := by
            rw [← hsym, conj_mul_eq_normSq, Complex.normSq_conj]
          calc Zhat r s * ((1 + sgn * γ s : ℝ) : ℂ) * Zhat s r * ((1 + sgn * γ r : ℝ) : ℂ)
              = ((1 + sgn * γ r : ℝ) : ℂ) * ((1 + sgn * γ s : ℝ) : ℂ) * (Zhat r s * Zhat s r) := by ring
            _ = _ := by rw [this]; push_cast; ring
        rw [hprod, Complex.ofReal_re]
      · intro t _ ht; simp [ht]
      · intro h; exact absurd (Finset.mem_univ s) h
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ r) h
  have htrGp2 : (Z * Gplus psi * Z * Gplus psi).trace.re =
      ∑ r : Fin N × Fin M, ∑ s : Fin N × Fin M,
        (1 + γ r) * (1 + γ s) * Complex.normSq (Zhat r s) := by
    have h1 : Z * Gplus psi * Z * Gplus psi = Z * (1 + J) * Z * (1 + J) := by
      have : Z * Gplus psi * Z * Gplus psi = (Z * Gplus psi) * (Z * Gplus psi) := by
        simp only [Matrix.mul_assoc]
      rw [this, hZGp]; simp only [Matrix.mul_assoc]
    rw [h1]
    have hD : Uᴴ * (1 + J) * U = diagonal (fun q => ((1 + 1 * γ q : ℝ) : ℂ)) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUU', hJ_diag]
      ext r s
      simp only [Matrix.add_apply, Matrix.one_apply, diagonal_apply]
      by_cases hrs : r = s <;> simp [hrs]
    simpa only [one_mul] using hZG_eval 1 (1 + J) hD
  have htrGm2 : (Z * Gminus * Z * Gminus).trace.re =
      ∑ r : Fin N × Fin M, ∑ s : Fin N × Fin M,
        (1 - γ r) * (1 - γ s) * Complex.normSq (Zhat r s) := by
    have h1 : Z * Gminus * Z * Gminus = Z * (1 - J) * Z * (1 - J) := by
      have : Z * Gminus * Z * Gminus = (Z * Gminus) * (Z * Gminus) := by
        simp only [Matrix.mul_assoc]
      rw [this, hZGm]; simp only [Matrix.mul_assoc]
    rw [h1]
    have hD : Uᴴ * (1 - J) * U = diagonal (fun q => ((1 + (-1) * γ q : ℝ) : ℂ)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU', hJ_diag]
      ext r s
      simp only [Matrix.sub_apply, Matrix.one_apply, diagonal_apply]
      by_cases hrs : r = s <;> simp [hrs]; ring
    have h := hZG_eval (-1) (1 - J) hD
    simpa only [neg_one_mul, ← sub_eq_add_neg] using h
  -- Apply `corner_sqrt_lb` + `sqrt_sum_sq_add_le` to finish!
  let aP (rs : (Fin N × Fin M) × (Fin N × Fin M)) : ℝ :=
    Real.sqrt ((1 + γ rs.1) * (1 + γ rs.2)) * Real.sqrt (Complex.normSq (Zhat rs.1 rs.2))
  let aM (rs : (Fin N × Fin M) × (Fin N × Fin M)) : ℝ :=
    Real.sqrt ((1 - γ rs.1) * (1 - γ rs.2)) * Real.sqrt (Complex.normSq (Zhat rs.1 rs.2))
  have haP_sq : ∑ rs, aP rs ^ 2 = (Z * Gplus psi * Z * Gplus psi).trace.re := by
    rw [htrGp2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    dsimp [aP]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by linarith [(hγ_bd r).1]) (by linarith [(hγ_bd s).1])),
      Real.sq_sqrt (Complex.normSq_nonneg _)]
  have haM_sq : ∑ rs, aM rs ^ 2 = (Z * Gminus * Z * Gminus).trace.re := by
    rw [htrGm2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    dsimp [aM]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by linarith [(hγ_bd r).2]) (by linarith [(hγ_bd s).2])),
      Real.sq_sqrt (Complex.normSq_nonneg _)]
  have hsum_lb : 4 * (1 - p ^ 2) * (Z * Z).trace.re ≤ ∑ rs, (aP rs + aM rs) ^ 2 := by
    rw [hZ2_eq, Finset.mul_sum]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hc := corner_sqrt_lb hp0 hp1 (hγ_bd r) (hγ_bd s)
    have hnn_c : 0 ≤ 2 * Real.sqrt (1 - p ^ 2) := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hsq_c : 4 * (1 - p ^ 2) ≤
        (Real.sqrt ((1 + γ r) * (1 + γ s)) + Real.sqrt ((1 - γ r) * (1 - γ s))) ^ 2 := by
      have h1 : (2 * Real.sqrt (1 - p ^ 2)) ^ 2 = 4 * (1 - p ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith)]; ring
      nlinarith
    have hrhs : (aP (r, s) + aM (r, s)) ^ 2 =
        (Real.sqrt ((1 + γ r) * (1 + γ s)) + Real.sqrt ((1 - γ r) * (1 - γ s))) ^ 2 *
          Complex.normSq (Zhat r s) := by
      dsimp [aP, aM]
      rw [← add_mul, mul_pow, Real.sq_sqrt (Complex.normSq_nonneg _)]
    rw [hrhs]
    exact mul_le_mul_of_nonneg_right hsq_c (Complex.normSq_nonneg _)
  have hmink := sqrt_sum_sq_add_le aP aM
  rw [haP_sq, haM_sq] at hmink
  have hP_rt : Real.sqrt (Z * Gplus psi * Z * Gplus psi).trace.re ≤
      Real.sqrt 12 * (Z * Gplus psi).trace.re := by
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) hmuP_nn, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact hboundP
  have hM_rt : Real.sqrt (Z * Gminus * Z * Gminus).trace.re ≤
      Real.sqrt 12 * (Z * Gminus).trace.re := by
    rw [Real.sqrt_le_iff]
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) hmuM_nn', ?_⟩
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact hboundM'
  have hcomb : Real.sqrt (4 * (1 - p ^ 2) * (Z * Z).trace.re) ≤
      2 * Real.sqrt 12 * Z.trace.re := by
    calc Real.sqrt (4 * (1 - p ^ 2) * (Z * Z).trace.re)
        ≤ Real.sqrt (∑ rs, (aP rs + aM rs) ^ 2) := Real.sqrt_le_sqrt hsum_lb
      _ ≤ Real.sqrt (Z * Gplus psi * Z * Gplus psi).trace.re +
          Real.sqrt (Z * Gminus * Z * Gminus).trace.re := hmink
      _ ≤ Real.sqrt 12 * (Z * Gplus psi).trace.re +
          Real.sqrt 12 * (Z * Gminus).trace.re := add_le_add hP_rt hM_rt
      _ = 2 * Real.sqrt 12 * Z.trace.re := by linear_combination Real.sqrt 12 * hmu_sum
  have hZ2_nn : 0 ≤ (Z * Z).trace.re := by
    rw [hZ2_eq]; exact Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => Complex.normSq_nonneg _
  have hnn_lhs : 0 ≤ 4 * (1 - p ^ 2) * (Z * Z).trace.re :=
    mul_nonneg (mul_nonneg (by norm_num) (by nlinarith)) hZ2_nn
  have hZtr_nn : 0 ≤ Z.trace.re := by linarith
  have hsq_final : 4 * (1 - p ^ 2) * (Z * Z).trace.re ≤ (2 * Real.sqrt 12 * Z.trace.re) ^ 2 := by
    rw [← Real.sq_sqrt hnn_lhs]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hcomb 2
  have hrhs_eq : (2 * Real.sqrt 12 * Z.trace.re) ^ 2 = 48 * (Z.trace.re) ^ 2 := by
    have h12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
    linear_combination (4 * (Z.trace.re) ^ 2) * h12
  linarith

end OpenQuantumProblem15.CondPurityAllDims
end
