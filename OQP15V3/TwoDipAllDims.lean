module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.TwoEnds
public import OQP15V3.TwoLargestAllDims

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix Finset

namespace OpenQuantumProblem15
namespace TwoDipAllDims

open PurityContact Blocks NeutralLines TwoLargest2x3 Holes146Cert TwoLargestAllDims GurvitsBarnum.Contr

/-! ## Section 1: Fourth-Root Phase Averaging & Negative-Eigenvalue Schmidt Bounds (`PROOF_v13 §5`, `PROOF_v149 §3`) -/

private lemma dot_self_eq_re {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((star v ⬝ᵥ v).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp only [dotProduct, Complex.im_sum, Complex.star_def, Pi.star_apply, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    exact Finset.sum_eq_zero fun x _ => by ring

private lemma norm_sq_eq_dot_re {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : ι, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma norm_sq_re_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    0 ≤ (star v ⬝ᵥ v).re := by
  rw [norm_sq_eq_dot_re]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma dot_conj_symm_gen {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]

/-- Unit-trace block-positive Rayleigh quotient bound: `Re ⟨u, W u⟩ ≤ 1`. -/
lemma bp_rayleigh_le_one {n m : ℕ} {W : State n m} (hW : IsProductPositive W)
    (hWtr : W.trace.re = 1) {u : Fin n × Fin m → ℂ} (hu : (star u ⬝ᵥ u).re = 1) :
    (star u ⬝ᵥ W *ᵥ u).re ≤ 1 := by
  have hF2 : (W * W).trace.re ≤ 1 := by
    have h := bp_frobenius_sq_le_trace_sq W hW
    rw [hWtr, one_pow] at h; exact h
  have hcs : ((star u ⬝ᵥ W *ᵥ u).re) ^ 2 ≤ (W * W).trace.re := by
    have hnorm_le : ‖star u ⬝ᵥ W *ᵥ u‖ ^ 2 ≤ (star (W *ᵥ u) ⬝ᵥ (W *ᵥ u)).re := by
      have htri : ‖star u ⬝ᵥ W *ᵥ u‖ ≤ ∑ p, ‖u p‖ * ‖(W *ᵥ u) p‖ := by
        simpa [dotProduct, norm_mul, norm_star] using
          norm_sum_le Finset.univ (fun p => star (u p) * (W *ᵥ u) p)
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖u p‖) (fun p => ‖(W *ᵥ u) p‖)
      have h2 := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans h1
      rw [← norm_sq_eq_dot_re u, ← norm_sq_eq_dot_re (W *ᵥ u), hu, one_mul] at h2
      exact h2
    have hWu_le : (star (W *ᵥ u) ⬝ᵥ (W *ᵥ u)).re ≤ (W * W).trace.re := by
      have h1 : (star (W *ᵥ u) ⬝ᵥ (W *ᵥ u)).re = ((W * W) * vecMulVec u (star u)).trace.re := by
        rw [star_mulVec, hW.1.eq, ← dotProduct_mulVec, mulVec_mulVec,
          mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
      have h2 : (W * W).trace.re - ((W * W) * vecMulVec u (star u)).trace.re =
          ((W * W) * (1 - vecMulVec u (star u))).trace.re := by
        rw [mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re]
      have hWW_psd : (W * W).PosSemidef := by
        simpa only [hW.1.eq] using Matrix.posSemidef_self_mul_conjTranspose W
      have hPu_h : (vecMulVec u (star u)).IsHermitian := (posSemidef_vecMulVec_self_star u).isHermitian
      have hPu_id : vecMulVec u (star u) * vecMulVec u (star u) = vecMulVec u (star u) := by
        ext p q
        simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
        have hsum : ∑ r, u p * star (u r) * (u r * star (u q)) = (u p * star (u q)) * (star u ⬝ᵥ u) := by
          rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by simp only [Pi.star_apply]; ring
        rw [hsum, dot_self_eq_re u, hu, Complex.ofReal_one, mul_one]
      have h1mP_psd : (1 - vecMulVec u (star u)).PosSemidef :=
        Budget.projection_pos (isHermitian_one.sub hPu_h)
          (by simp [sub_mul, mul_sub, hPu_id])
      have hnn : 0 ≤ ((W * W) * (1 - vecMulVec u (star u))).trace.re := by
        obtain ⟨r, w, hw⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp h1mP_psd
        rw [hw, Matrix.mul_sum, trace_sum, Complex.re_sum]
        refine Finset.sum_nonneg fun k _ => ?_
        rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
        exact (Complex.nonneg_iff.mp (hWW_psd.dotProduct_mulVec_nonneg (w k))).1
      linarith
    have hre : ((star u ⬝ᵥ W *ᵥ u).re) ^ 2 ≤ ‖star u ⬝ᵥ W *ᵥ u‖ ^ 2 := by
      have := Complex.abs_re_le_norm (star u ⬝ᵥ W *ᵥ u)
      nlinarith [sq_abs (star u ⬝ᵥ W *ᵥ u).re, abs_nonneg (star u ⬝ᵥ W *ᵥ u).re]
    linarith
  nlinarith

/-- Fourth roots of unity `ζ : Fin 4 → ℂ = ![1, -1, I, -I]`. -/
def zeta4 : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

private lemma zeta4_mul_star (k : Fin 4) : zeta4 k * star (zeta4 k) = 1 := by
  fin_cases k <;> simp [zeta4]

private lemma zeta4_star_mul (k : Fin 4) : star (zeta4 k) * zeta4 k = 1 := by
  rw [mul_comm]; exact zeta4_mul_star k

private lemma zeta4_sum1 : ∑ k : Fin 4, zeta4 k = 0 := by
  rw [Fin.sum_univ_four]; simp [zeta4]

private lemma zeta4_sum2 : ∑ k : Fin 4, zeta4 k * zeta4 k = 0 := by
  rw [Fin.sum_univ_four]; simp [zeta4]

/-- Core 4th-root character orthogonality on `Fin n → Fin 4`:
`∑_f ζ(f a) * star(ζ(f b)) * star(ζ(f c)) * ζ(f d)` equals `4^n` iff `(a=b ∧ c=d) ∨ (a=c ∧ b=d)`,
and `0` otherwise. -/
lemma fourth_root_char_sum {n : ℕ} (a b c d : Fin n) :
    (∑ f : Fin n → Fin 4, zeta4 (f a) * star (zeta4 (f b)) * star (zeta4 (f c)) * zeta4 (f d)) =
      if (a = b ∧ c = d) ∨ (a = c ∧ b = d) then ((4 ^ n : ℕ) : ℂ) else 0 := by
  split_ifs with hmatch
  · have h1 (f : Fin n → Fin 4) :
        zeta4 (f a) * star (zeta4 (f b)) * star (zeta4 (f c)) * zeta4 (f d) = 1 := by
      rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [zeta4_mul_star, one_mul, zeta4_star_mul]
      · rw [show zeta4 (f a) * star (zeta4 (f b)) * star (zeta4 (f a)) * zeta4 (f b) =
            (zeta4 (f a) * star (zeta4 (f a))) * (star (zeta4 (f b)) * zeta4 (f b)) by ring,
          zeta4_mul_star, zeta4_star_mul, mul_one]
    simp_rw [h1]; simp
  · have hsplit (idx : Fin n) (g : Fin 4 → ℂ) (hrest : ({j : Fin n // j ≠ idx} → Fin 4) → ℂ)
        (hg : ∑ z : Fin 4, g z = 0)
        (heq : ∀ f : Fin n → Fin 4,
          zeta4 (f a) * star (zeta4 (f b)) * star (zeta4 (f c)) * zeta4 (f d) =
            g (f idx) * hrest (fun j => f j.1)) :
        (∑ f : Fin n → Fin 4, zeta4 (f a) * star (zeta4 (f b)) * star (zeta4 (f c)) * zeta4 (f d)) = 0 := by
      let e := (Equiv.piSplitAt idx (fun _ : Fin n => Fin 4)).symm
      rw [← Fintype.sum_equiv e (fun p => g p.1 * hrest p.2) _ (fun p => by
        rw [heq (e p)]
        have h1 : e p idx = p.1 := by simp [e]
        have h2 : (fun j : {j : Fin n // j ≠ idx} => e p j.1) = p.2 := by
          funext j; simp [e, j.2]
        rw [h1, h2])]
      rw [Fintype.sum_prod_type]; dsimp only
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hg, zero_mul]
    by_cases hab : a = b
    · subst hab
      have hcd : c ≠ d := fun h => hmatch (Or.inl ⟨rfl, h⟩)
      exact hsplit d zeta4 (fun r => star (zeta4 (r ⟨c, hcd⟩))) zeta4_sum1 fun f => by
        rw [zeta4_mul_star, one_mul, mul_comm]
    · by_cases hac : a = c
      · subst hac
        have hbd : b ≠ d := fun h => hmatch (Or.inr ⟨rfl, h⟩)
        exact hsplit d zeta4 (fun r => star (zeta4 (r ⟨b, hbd⟩))) zeta4_sum1 fun f => by
          rw [show zeta4 (f a) * star (zeta4 (f b)) * star (zeta4 (f a)) * zeta4 (f d) =
              (zeta4 (f a) * star (zeta4 (f a))) * (zeta4 (f d) * star (zeta4 (f b))) by ring,
            zeta4_mul_star, one_mul]
      · by_cases had : a = d
        · subst had
          exact hsplit a (fun z => zeta4 z * zeta4 z)
            (fun r => star (zeta4 (r ⟨b, Ne.symm hab⟩)) * star (zeta4 (r ⟨c, Ne.symm hac⟩)))
            zeta4_sum2 fun f => by ring
        · exact hsplit a zeta4
            (fun r => star (zeta4 (r ⟨b, Ne.symm hab⟩)) * star (zeta4 (r ⟨c, Ne.symm hac⟩)) *
              zeta4 (r ⟨d, Ne.symm had⟩))
            zeta4_sum1 fun f => by ring

/-- Universal fourth-root discrete phase averaging for ANY block-positive `W` on `ℂ^n ⊗ ℂ^m`
and ANY collection of weights `a_i ≥ 0` and vectors `b_i : Fin m → ℂ`:
setting `z = ∑_i a_i² (e_i ⊗ b_i)`, we have
`0 ≤ Re ⟨z, W z⟩ + ∑_{i ≠ k} a_i² a_k² Re ⟨e_i ⊗ b_k, W (e_i ⊗ b_k)⟩`.
Used BOTH for `PROOF_v13 §5` (`α ≤ s₁ s₂ ≤ 1/2`) AND `PROOF_v149 §3` (`w + k d ≤ A`)! -/
theorem fourth_root_phase_avg {n m : ℕ} {W : State n m} (hW : IsProductPositive W)
    (a : Fin n → ℝ) (b : Fin n → Fin m → ℂ) :
    let z : Fin n × Fin m → ℂ := fun p => ((a p.1 ^ 2 : ℝ) : ℂ) * b p.1 p.2
    0 ≤ (star z ⬝ᵥ W *ᵥ z).re +
      ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
        (a i ^ 2 * a k ^ 2) * (star (b k) ⬝ᵥ piece W i i *ᵥ b k).re := by
  intro z
  have hterm_nn (f : Fin n → Fin 4) :
      0 ≤ (star (GurvitsBarnum.kroneckerVec
          (fun i => (a i : ℂ) * zeta4 (f i))
          (fun j => ∑ k : Fin n, (a k : ℂ) * star (zeta4 (f k)) * b k j)) ⬝ᵥ
        W *ᵥ GurvitsBarnum.kroneckerVec
          (fun i => (a i : ℂ) * zeta4 (f i))
          (fun j => ∑ k : Fin n, (a k : ℂ) * star (zeta4 (f k)) * b k j)).re := by
    have hkv : GurvitsBarnum.kroneckerVec
        (fun i => (a i : ℂ) * zeta4 (f i))
        (fun j => ∑ k : Fin n, (a k : ℂ) * star (zeta4 (f k)) * b k j) =
        fun p : Fin n × Fin m => ((a p.1 : ℂ) * zeta4 (f p.1)) *
          (∑ k : Fin n, (a k : ℂ) * star (zeta4 (f k)) * b k p.2) :=
      funext fun ⟨_, _⟩ => rfl
    rw [hkv]
    exact hW.2 (fun i => (a i : ℂ) * zeta4 (f i))
      (fun j => ∑ k : Fin n, (a k : ℂ) * star (zeta4 (f k)) * b k j)
  have hsum_nn : 0 ≤ ∑ f : Fin n → Fin 4,
      (star (GurvitsBarnum.kroneckerVec
          (fun i => (a i : ℂ) * zeta4 (f i))
          (fun j => ∑ k : Fin n, (a k : ℂ) * star (zeta4 (f k)) * b k j)) ⬝ᵥ
        W *ᵥ GurvitsBarnum.kroneckerVec
          (fun i => (a i : ℂ) * zeta4 (f i))
          (fun j => ∑ k : Fin n, (a k : ℂ) * star (zeta4 (f k)) * b k j)).re :=
    Finset.sum_nonneg fun f _ => hterm_nn f
  have hsum_eq : (∑ f : Fin n → Fin 4,
      star (GurvitsBarnum.kroneckerVec
          (fun i => (a i : ℂ) * zeta4 (f i))
          (fun j => ∑ k : Fin n, (a k : ℂ) * star (zeta4 (f k)) * b k j)) ⬝ᵥ
        W *ᵥ GurvitsBarnum.kroneckerVec
          (fun i => (a i : ℂ) * zeta4 (f i))
          (fun j => ∑ k : Fin n, (a k : ℂ) * star (zeta4 (f k)) * b k j)) =
      ((4 ^ n : ℕ) : ℂ) * (star z ⬝ᵥ W *ᵥ z +
        ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
          ((a i ^ 2 * a k ^ 2 : ℝ) : ℂ) * (star (b k) ⬝ᵥ piece W i i *ᵥ b k)) := by
    -- Expand `x(f) (i, j) = ∑ k, a_i a_k ζ(f i) star(ζ(f k)) b_k(j)` and average over `f`!
    have hx_eq (f : Fin n → Fin 4) (i : Fin n) (j : Fin m) :
        GurvitsBarnum.kroneckerVec (fun r => (a r : ℂ) * zeta4 (f r))
          (fun s => ∑ k : Fin n, (a k : ℂ) * star (zeta4 (f k)) * b k s) (i, j) =
        ∑ k : Fin n, (a i : ℂ) * (a k : ℂ) * (zeta4 (f i) * star (zeta4 (f k))) * b k j := by
      simp only [GurvitsBarnum.kroneckerVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    let T (i k c d : Fin n) : ℂ :=
      ((a i * a k * a c * a d : ℝ) : ℂ) * (star (b k) ⬝ᵥ piece W i c *ᵥ b d)
    have hquad_f (f : Fin n → Fin 4) :
        star (GurvitsBarnum.kroneckerVec
          (fun r => (a r : ℂ) * zeta4 (f r))
          (fun s => ∑ k : Fin n, (a k : ℂ) * star (zeta4 (f k)) * b k s)) ⬝ᵥ
        W *ᵥ GurvitsBarnum.kroneckerVec
          (fun r => (a r : ℂ) * zeta4 (f r))
          (fun s => ∑ k : Fin n, (a k : ℂ) * star (zeta4 (f k)) * b k s) =
        ∑ i : Fin n, ∑ k : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (zeta4 (f c) * star (zeta4 (f d)) * star (zeta4 (f i)) * zeta4 (f k)) * T i k c d := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply]
      simp_rw [hx_eq]
      simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => arg 2; ext j; arg 2; ext c; arg 2; ext l; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; arg 2; ext c; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext k; arg 2; ext c; arg 2; ext j; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext k; arg 2; ext c; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun d _ => ?_
      simp only [T, piece, dotProduct, mulVec, Pi.star_apply, Complex.star_def, Finset.mul_sum,
        Complex.ofReal_mul]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hquad_f]
    -- Push `∑ f` inside the 4 finite sums and apply `fourth_root_char_sum c d i k`!
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext k; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; arg 2; ext k; arg 2; ext c; rw [Finset.sum_comm]
    have hcoeff (i k c d : Fin n) :
        (∑ f : Fin n → Fin 4,
          (zeta4 (f c) * star (zeta4 (f d)) * star (zeta4 (f i)) * zeta4 (f k)) * T i k c d) =
        ((4 ^ n : ℕ) : ℂ) * (if (c = d ∧ i = k) ∨ (c = i ∧ d = k) then T i k c d else 0) := by
      rw [← Finset.sum_mul, fourth_root_char_sum c d i k]
      split_ifs <;> simp
    simp_rw [hcoeff, ← Finset.mul_sum]
    congr 1
    -- Split the sum over `(i, k, c, d)` into `(i = k ∧ c = d)` plus `(i ≠ k ∧ c = i ∧ d = k)`!
    have hcond_split (i k c d : Fin n) :
        (if (c = d ∧ i = k) ∨ (c = i ∧ d = k) then T i k c d else 0) =
        (if i = k ∧ c = d then T i k c d else 0) +
        (if i ≠ k ∧ c = i ∧ d = k then T i k c d else 0) := by
      by_cases hik : i = k <;> by_cases hcd : c = d <;> by_cases hci : c = i <;> by_cases hdk : d = k <;>
        simp [hik, hcd, hci, hdk]
    simp_rw [hcond_split, Finset.sum_add_distrib]
    congr 1
    · -- First term: `i = k ∧ c = d` gives `star z ⬝ᵥ W *ᵥ z`!
      have hterm1 : ∑ i : Fin n, ∑ k : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (if i = k ∧ c = d then T i k c d else 0) = ∑ i : Fin n, ∑ c : Fin n, T i i c c := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 (k : Fin n) : (∑ c : Fin n, ∑ d : Fin n, if i = k ∧ c = d then T i k c d else 0) =
            if i = k then ∑ c : Fin n, T i k c c else 0 := by
          by_cases hik : i = k
          · simp [hik]
          · simp [hik]
        simp_rw [h1]; simp
      rw [hterm1]
      simp only [T, z, dotProduct, mulVec, Fintype.sum_prod_type, piece, Pi.star_apply,
        star_mul, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      refine Finset.sum_congr rfl fun l _ => ?_
      push_cast; ring
    · -- Second term: `i ≠ k ∧ c = i ∧ d = k` gives `∑_i ∑_{k ≠ i} a_i² a_k² ⟨b_k, W_{ii} b_k⟩`!
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfilt : Finset.univ.filter (fun k : Fin n => k ≠ i) = Finset.univ.erase i := by
        ext k; simp
      have hterm2 (k : Fin n) :
          (∑ c : Fin n, ∑ d : Fin n, if i ≠ k ∧ c = i ∧ d = k then T i k c d else 0) =
          if k ≠ i then ((a i ^ 2 * a k ^ 2 : ℝ) : ℂ) * (star (b k) ⬝ᵥ piece W i i *ᵥ b k) else 0 := by
        by_cases hki : k = i
        · subst hki; simp
        · have hik : ¬ i = k := fun h => hki h.symm
          simp only [ne_eq, hki, hik, not_false_eq_true, true_and, ↓reduceIte]
          have h2 (c : Fin n) : (∑ d : Fin n, if c = i ∧ d = k then T i k c d else 0) =
              if c = i then T i k c k else 0 := by
            by_cases hci : c = i <;> simp [hci]
          simp_rw [h2]; simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte, T]
          congr 1; push_cast; ring
      simp_rw [hterm2]; rw [← Finset.sum_filter, hfilt]
  have hre' : (∑ f : Fin n → Fin 4,
      (star (GurvitsBarnum.kroneckerVec
          (fun i => (a i : ℂ) * zeta4 (f i))
          (fun j => ∑ k : Fin n, (a k : ℂ) * star (zeta4 (f k)) * b k j)) ⬝ᵥ
        W *ᵥ GurvitsBarnum.kroneckerVec
          (fun i => (a i : ℂ) * zeta4 (f i))
          (fun j => ∑ k : Fin n, (a k : ℂ) * star (zeta4 (f k)) * b k j)).re) =
      ((4 ^ n : ℕ) : ℝ) * ((star z ⬝ᵥ W *ᵥ z).re +
        ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
          (a i ^ 2 * a k ^ 2) * (star (b k) ⬝ᵥ piece W i i *ᵥ b k).re) := by
    have h1 := congrArg Complex.re hsum_eq
    simp only [Complex.re_sum, Complex.add_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul] at h1
    exact h1
  have h4pos : (0 : ℝ) < ((4 ^ n : ℕ) : ℝ) := by positivity
  nlinarith [hsum_nn, hre', h4pos]

/-- Schmidt negative-eigenvalue bound (`PROOF_v13 §5`): for any unit-trace BP `W` and any unit
vector `z` on `ℂ^n ⊗ ℂ^m`, there exist `w ∈ [0, 1]` and product vector `a ⊗ b` (unit vectors)
such that `‖⟨a ⊗ b, z⟩‖² = w` and `-(star z ⬝ᵥ W *ᵥ z).re ≤ min (1 / 2) w`. -/
theorem bp_neg_eig_schmidt_bound {n m : ℕ} (hn : 1 ≤ n) (_hm : 1 ≤ m)
    {W : State n m} (hW : IsProductPositive W) (hWtr : W.trace.re = 1)
    {z : Fin n × Fin m → ℂ} (hz : (star z ⬝ᵥ z).re = 1) :
    ∃ (w : ℝ) (a0 : Fin n → ℂ) (b0 : Fin m → ℂ),
      0 ≤ w ∧ w ≤ 1 ∧ (star a0 ⬝ᵥ a0).re = 1 ∧ (star b0 ⬝ᵥ b0).re = 1 ∧
      ‖star (GurvitsBarnum.kroneckerVec a0 b0) ⬝ᵥ z‖ ^ 2 = w ∧
      -(star z ⬝ᵥ W *ᵥ z).re ≤ 1 / 2 ∧ -(star z ⬝ᵥ W *ᵥ z).re ≤ w := by
  -- Diagonalize reduced density matrix `ρA = TrB |z⟩⟨z|`.
  let ρA : Sq n := TrB (vecMulVec z (star z))
  have hρA_psd : ρA.PosSemidef := by
    have h1 : ρA = ∑ j : Fin m, vecMulVec (fun i => z (i, j)) (star fun i => z (i, j)) := by
      ext i k; simp [ρA, TrB, Matrix.sum_apply, vecMulVec_apply]
    rw [h1]; exact Matrix.posSemidef_sum Finset.univ fun j _ => posSemidef_vecMulVec_self_star _
  obtain ⟨Q, p, hQhQ, hdiag⟩ := exists_cdiag_of_isHermitian hρA_psd.isHermitian
  have hQu : Q ∈ unitaryGroup (Fin n) ℂ := mem_unitaryGroup_iff'.mpr hQhQ
  have hQQh : Q * Qᴴ = 1 := mem_unitaryGroup_iff.mp hQu
  have hQconj : Qᴴ * ρA * Q = diagonal (fun i => (p i : ℂ)) := by
    rw [hdiag, cdiag]
    calc Qᴴ * (Q * diagonal (fun i => (p i : ℂ)) * Qᴴ) * Q
        = (Qᴴ * Q) * diagonal (fun i => (p i : ℂ)) * (Qᴴ * Q) := by simp only [Matrix.mul_assoc]
      _ = diagonal (fun i => (p i : ℂ)) := by rw [hQhQ, Matrix.one_mul, Matrix.mul_one]
  have hp_nn (i : Fin n) : 0 ≤ p i := by
    have hpsd := hρA_psd.conjTranspose_mul_mul_same Q
    rw [hQconj] at hpsd
    simpa using (Complex.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).1
  have hp_sum : ∑ i : Fin n, p i = 1 := by
    have h1 : (Qᴴ * ρA * Q).trace = ρA.trace := by rw [Matrix.trace_mul_cycle, hQQh, Matrix.one_mul]
    have h2 : ρA.trace = (vecMulVec z (star z)).trace := by simp [ρA, TrB, Matrix.trace, Fintype.sum_prod_type]
    have h3 : (vecMulVec z (star z)).trace = star z ⬝ᵥ z := by rw [trace_vecMulVec, dotProduct_comm]
    rw [hQconj] at h1
    have hre := congrArg Complex.re (h1.trans (h2.trans h3))
    simpa [trace_diagonal, Complex.re_sum, hz] using hre
  -- Rotate by `QI = Q ⊗ I_m`: `W1 = QIᴴ * W * QI`, `z1 = QIᴴ *ᵥ z`.
  let QI : State n m := Q ⊗ₖ (1 : Sq m)
  have hQI_mul : QI * QIᴴ = 1 := by
    dsimp only [QI]
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      hQQh, one_kronecker_one]
  let W1 : State n m := QIᴴ * W * QI
  let z1 : Fin n × Fin m → ℂ := QIᴴ *ᵥ z
  have hW1_bp : IsProductPositive W1 := Budget.local_bp hW Q
  have hW1_tr : W1.trace.re = 1 := by
    dsimp only [W1]; rw [Matrix.trace_mul_cycle, hQI_mul, Matrix.one_mul, hWtr]
  have hz1_form : (star z1 ⬝ᵥ W1 *ᵥ z1).re = (star z ⬝ᵥ W *ᵥ z).re := by
    dsimp only [z1, W1]
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      show QI * (QIᴴ * W * QI) * QIᴴ = W by
        calc QI * (QIᴴ * W * QI) * QIᴴ = (QI * QIᴴ) * W * (QI * QIᴴ) := by simp only [Matrix.mul_assoc]
          _ = W := by rw [hQI_mul, Matrix.one_mul, Matrix.mul_one]]
  -- Rows `r i j := z1 (i, j)` are pairwise orthogonal with `‖r i‖² = p i`!
  let r (i : Fin n) : Fin m → ℂ := fun j => z1 (i, j)
  have hTrB_z1 : TrB (vecMulVec z1 (star z1)) = diagonal (fun i => (p i : ℂ)) := by
    have hvv : vecMulVec z1 (star z1) = QIᴴ * vecMulVec z (star z) * QI := by
      ext x y
      simp only [z1, Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Pi.star_apply,
        conjTranspose_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    have hTrB_conj : TrB (QIᴴ * vecMulVec z (star z) * QI) = Qᴴ * ρA * Q := by
      ext i k
      have hL : TrB (QIᴴ * vecMulVec z (star z) * QI) i k =
          ∑ j : Fin m, ∑ c : Fin n, ∑ a : Fin n, star (Q a i) * vecMulVec z (star z) (a, j) (c, j) * Q c k := by
        simp only [TrB, QI, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply,
          kronecker_apply, Matrix.one_apply, apply_ite star, star_zero, mul_ite, mul_one, mul_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]; simp
      have hR : (Qᴴ * ρA * Q) i k =
          ∑ c : Fin n, ∑ a : Fin n, ∑ j : Fin m, star (Q a i) * vecMulVec z (star z) (a, j) (c, j) * Q c k := by
        simp only [ρA, TrB, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
      rw [hL, hR, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
    rw [hvv, hTrB_conj, hQconj]
  have hr_dot (i k : Fin n) : star (r i) ⬝ᵥ r k = if k = i then (p i : ℂ) else 0 := by
    have h := congrFun (congrFun hTrB_z1 k) i
    simp only [TrB, vecMulVec_apply, Pi.star_apply, diagonal_apply] at h
    have h1 : star (r i) ⬝ᵥ r k = ∑ j : Fin m, z1 (k, j) * star (z1 (i, j)) := by
      simp only [dotProduct, r, Pi.star_apply]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h1, h]; split_ifs with hki
    · subst hki; rfl
    · rfl
  -- Define normalized Schmidt right vectors `b i` and fourth-root weights `a i = (p i)^(1/4)`.
  let a (i : Fin n) : ℝ := Real.sqrt (Real.sqrt (p i))
  let b (i : Fin n) : Fin m → ℂ := if p i = 0 then 0 else (((Real.sqrt (p i))⁻¹ : ℝ) : ℂ) • r i
  have ha_sq (i : Fin n) : a i ^ 2 = Real.sqrt (p i) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hz1_eq (i : Fin n) (j : Fin m) : z1 (i, j) = ((a i ^ 2 : ℝ) : ℂ) * b i j := by
    rw [ha_sq]
    dsimp only [b]; split_ifs with hp0
    · have hri0 : r i = 0 := by
        have hdot : (star (r i) ⬝ᵥ r i).re = 0 := by rw [hr_dot i i]; simp [hp0]
        rw [norm_sq_eq_dot_re] at hdot
        funext l
        have hl := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg ‖r i s‖).mp hdot l (mem_univ l)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hl)
      have : z1 (i, j) = 0 := congrFun hri0 j
      simp [this]
    · have hpos : 0 < p i := lt_of_le_of_ne (hp_nn i) (Ne.symm hp0)
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne', Complex.ofReal_one, one_mul]; rfl
  -- Pick `i0` maximizing `p i`!
  have hne_n : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ p hne_n
  let w : ℝ := p i0
  have hw0 : 0 ≤ w := hp_nn i0
  have hw1 : w ≤ 1 := by
    have h1 : p i0 ≤ ∑ i : Fin n, p i := Finset.single_le_sum (fun i _ => hp_nn i) (mem_univ i0)
    linarith
  have hw_pos : 0 < w := by
    by_contra! hle
    have hw0' : w = 0 := le_antisymm hle hw0
    have hsum0 : ∑ i : Fin n, p i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm ((hi0_max i (mem_univ i)).trans hw0'.le) (hp_nn i)
    linarith
  -- Apply `fourth_root_phase_avg` to `W1, a, b`!
  have havg := fourth_root_phase_avg hW1_bp a b
  dsimp only at havg
  have hz1_fn : (fun p : Fin n × Fin m => ((a p.1 ^ 2 : ℝ) : ℂ) * b p.1 p.2) = z1 := by
    funext ⟨i, j⟩; exact (hz1_eq i j).symm
  rw [hz1_fn, hz1_form] at havg
  -- Bound `∑_{k ≠ i} √(p i) √(p k) Re ⟨b k, W1_{ii} b k⟩` by `s * blockTr W1 i` for ANY `s ≥ max_{k ≠ i} √(p i p k)`!
  have hsum_b_le (i : Fin n) (s : ℝ) (hs_nn : 0 ≤ s)
      (hs_ge : ∀ k : Fin n, k ≠ i → Real.sqrt (p i) * Real.sqrt (p k) ≤ s) :
      ∑ k ∈ Finset.univ.erase i, (a i ^ 2 * a k ^ 2) * (star (b k) ⬝ᵥ piece W1 i i *ᵥ b k).re ≤
        s * blockTr W1 i := by
    have hW1ii_psd : (piece W1 i i).PosSemidef := piece_pos hW1_bp i
    have hterm_nn (k : Fin n) : 0 ≤ (star (b k) ⬝ᵥ piece W1 i i *ᵥ b k).re :=
      (Complex.nonneg_iff.mp (hW1ii_psd.dotProduct_mulVec_nonneg (b k))).1
    have hstep1 : ∑ k ∈ Finset.univ.erase i, (a i ^ 2 * a k ^ 2) * (star (b k) ⬝ᵥ piece W1 i i *ᵥ b k).re ≤
        s * ∑ k : Fin n, (star (b k) ⬝ᵥ piece W1 i i *ᵥ b k).re := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.univ.erase i, (a i ^ 2 * a k ^ 2) * (star (b k) ⬝ᵥ piece W1 i i *ᵥ b k).re
          ≤ ∑ k ∈ Finset.univ.erase i, s * (star (b k) ⬝ᵥ piece W1 i i *ᵥ b k).re := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [ha_sq i, ha_sq k]
            exact mul_le_mul_of_nonneg_right (hs_ge k (Finset.mem_erase.mp hk).1) (hterm_nn k)
        _ ≤ ∑ k : Fin n, s * (star (b k) ⬝ᵥ piece W1 i i *ᵥ b k).re :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
              fun k _ _ => mul_nonneg hs_nn (hterm_nn k)
    -- Bound `∑_k Re ⟨b k, W1_{ii} b k⟩ ≤ blockTr W1 i` since `P_b = ∑_k |b_k⟩⟨b_k|` is a projector (`P_b ≤ 1`)!
    have hPb_le : ∑ k : Fin n, (star (b k) ⬝ᵥ piece W1 i i *ᵥ b k).re ≤ blockTr W1 i := by
      let Pb : Sq m := ∑ k : Fin n, vecMulVec (b k) (star (b k))
      have hPb_tr : (piece W1 i i * Pb).trace.re = ∑ k : Fin n, (star (b k) ⬝ᵥ piece W1 i i *ᵥ b k).re := by
        dsimp only [Pb]
        rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
      have hbk_dot (k l : Fin n) : star (b k) ⬝ᵥ b l = if k = l ∧ p k ≠ 0 then 1 else 0 := by
        dsimp only [b]
        by_cases hpk : p k = 0
        · simp [hpk]
        · by_cases hpl : p l = 0
          · have hkl : k ≠ l := fun h => hpk (h ▸ hpl)
            simp [hpk, hpl, hkl]
          · simp only [hpk, hpl, ↓reduceIte, star_smul, smul_dotProduct, dotProduct_smul,
              smul_eq_mul, hr_dot k l]
            by_cases hkl : k = l
            · subst hkl
              have hpos : 0 < p k := lt_of_le_of_ne (hp_nn k) (Ne.symm hpk)
              simp only [↓reduceIte, hpk, ne_eq, not_false_eq_true, and_self]
              rw [Complex.star_def, Complex.conj_ofReal,
                show (((Real.sqrt (p k))⁻¹ : ℝ) : ℂ) * ((((Real.sqrt (p k))⁻¹ : ℝ) : ℂ) * (p k : ℂ)) =
                (((Real.sqrt (p k))⁻¹ * (Real.sqrt (p k))⁻¹ * p k : ℝ) : ℂ) by push_cast; ring,
                ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
            · simp [hkl, Ne.symm hkl]
      have hPb_h : Pb.IsHermitian := by
        dsimp only [Pb]
        rw [IsHermitian, conjTranspose_sum]
        exact Finset.sum_congr rfl fun k _ => (posSemidef_vecMulVec_self_star (b k)).isHermitian.eq
      have hPb_id : Pb * Pb = Pb := by
        dsimp only [Pb]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        have hmul (l : Fin n) : vecMulVec (b k) (star (b k)) * vecMulVec (b l) (star (b l)) =
            (star (b k) ⬝ᵥ b l) • vecMulVec (b k) (star (b l)) := by
          ext x y; simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
            smul_eq_mul, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun s _ => by ring
        simp_rw [hmul, hbk_dot]
        by_cases hpk : p k = 0
        · simp [b, hpk]
        · simp [hpk]
      have h1mPb_id : (1 - Pb) * (1 - Pb) = 1 - Pb := by simp [sub_mul, mul_sub, hPb_id]
      have h1mPb_psd : (1 - Pb).PosSemidef := by
        have h : (1 - Pb)ᴴ * (1 - Pb) = 1 - Pb := by rw [(isHermitian_one.sub hPb_h).eq, h1mPb_id]
        rw [← h]; exact Matrix.posSemidef_conjTranspose_mul_self (1 - Pb)
      have hnn : 0 ≤ (piece W1 i i * (1 - Pb)).trace.re := by
        obtain ⟨rr, ww, hww⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp h1mPb_psd
        rw [hww, Matrix.mul_sum, trace_sum, Complex.re_sum]
        refine Finset.sum_nonneg fun t _ => ?_
        rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
        exact (Complex.nonneg_iff.mp (hW1ii_psd.dotProduct_mulVec_nonneg (ww t))).1
      rw [mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re] at hnn
      change 0 ≤ blockTr W1 i - (piece W1 i i * Pb).trace.re at hnn
      linarith
    exact hstep1.trans (mul_le_mul_of_nonneg_left hPb_le hs_nn)
  have hneg_le (s : ℝ) (hs_nn : 0 ≤ s)
      (hs_ge : ∀ i k : Fin n, k ≠ i → Real.sqrt (p i) * Real.sqrt (p k) ≤ s) :
      -(star z ⬝ᵥ W *ᵥ z).re ≤ s := by
    have hsum_blk : ∑ i : Fin n, blockTr W1 i = 1 := by
      simpa only [blockTr, piece, Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Complex.re_sum] using hW1_tr
    have h1 : ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
        (a i ^ 2 * a k ^ 2) * (star (b k) ⬝ᵥ piece W1 i i *ᵥ b k).re ≤ s := by
      calc ∑ i : Fin n, ∑ k ∈ Finset.univ.erase i,
              (a i ^ 2 * a k ^ 2) * (star (b k) ⬝ᵥ piece W1 i i *ᵥ b k).re
          ≤ ∑ i : Fin n, s * blockTr W1 i := Finset.sum_le_sum fun i _ => hsum_b_le i s hs_nn (hs_ge i)
        _ = s := by rw [← Finset.mul_sum, hsum_blk, mul_one]
    linarith
  have hle_half : -(star z ⬝ᵥ W *ᵥ z).re ≤ 1 / 2 := by
    refine hneg_le (1 / 2) (by norm_num) fun i k hki => ?_
    have hsum_ik : p i + p k ≤ 1 := by
      have h1 : p i + p k = ∑ r ∈ ({i, k} : Finset (Fin n)), p r := (Finset.sum_pair hki.symm).symm
      rw [h1]; exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ => hp_nn r).trans hp_sum.le
    have hsq : 0 ≤ (Real.sqrt (p i) - Real.sqrt (p k)) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt (hp_nn i), Real.sq_sqrt (hp_nn k), hsum_ik, hsq]
  have hle_w : -(star z ⬝ᵥ W *ᵥ z).re ≤ w := by
    refine hneg_le w hw0 fun i k _ => ?_
    have h1 : Real.sqrt (p i) ≤ Real.sqrt w := Real.sqrt_le_sqrt (hi0_max i (mem_univ i))
    have h2 : Real.sqrt (p k) ≤ Real.sqrt w := Real.sqrt_le_sqrt (hi0_max k (mem_univ k))
    calc Real.sqrt (p i) * Real.sqrt (p k) ≤ Real.sqrt w * Real.sqrt w :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = w := Real.mul_self_sqrt hw0
  -- Construct the unit product vector `a0 ⊗ b0` with `a0 = Q *ᵥ e_{i0}`, `b0 = b i0`!
  let a0 : Fin n → ℂ := fun i => Q i i0
  let b0 : Fin m → ℂ := b i0
  have ha0 : (star a0 ⬝ᵥ a0).re = 1 := by
    have h := congrFun (congrFun hQhQ i0) i0
    have h1 : star a0 ⬝ᵥ a0 = 1 := by simpa [a0, Matrix.mul_apply, conjTranspose_apply, dotProduct] using h
    rw [h1, Complex.one_re]
  have hpi0_ne : p i0 ≠ 0 := hw_pos.ne'
  have hb0 : (star b0 ⬝ᵥ b0).re = 1 := by
    have h1 : star b0 ⬝ᵥ b0 = 1 := by
      dsimp only [b0, b]
      simp only [hpi0_ne, ↓reduceIte, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hr_dot i0 i0, Complex.star_def, Complex.conj_ofReal]
      rw [show (((Real.sqrt (p i0))⁻¹ : ℝ) : ℂ) * ((((Real.sqrt (p i0))⁻¹ : ℝ) : ℂ) * (p i0 : ℂ)) =
        (((Real.sqrt (p i0))⁻¹ * (Real.sqrt (p i0))⁻¹ * p i0 : ℝ) : ℂ) by push_cast; ring,
        ← mul_inv, Real.mul_self_sqrt hw0, inv_mul_cancel₀ hw_pos.ne', Complex.ofReal_one]
    rw [h1, Complex.one_re]
  have hov : ‖star (GurvitsBarnum.kroneckerVec a0 b0) ⬝ᵥ z‖ ^ 2 = w := by
    have hdot_eq : star (GurvitsBarnum.kroneckerVec a0 b0) ⬝ᵥ z = ((Real.sqrt w : ℝ) : ℂ) := by
      have hQI_vec : QI *ᵥ GurvitsBarnum.kroneckerVec (Pi.single i0 1) b0 = GurvitsBarnum.kroneckerVec a0 b0 := by
        funext ⟨i, j⟩
        dsimp only [a0]
        simp [QI, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply,
          GurvitsBarnum.kroneckerVec, Pi.single_apply]
      rw [← hQI_vec, star_mulVec, ← dotProduct_mulVec]
      change star (GurvitsBarnum.kroneckerVec (Pi.single i0 1) b0) ⬝ᵥ z1 = ((Real.sqrt w : ℝ) : ℂ)
      have h1 : star (GurvitsBarnum.kroneckerVec (Pi.single i0 1) b0) ⬝ᵥ z1 = star b0 ⬝ᵥ r i0 := by
        simp only [dotProduct, Fintype.sum_prod_type, GurvitsBarnum.kroneckerVec, Pi.star_apply,
          Pi.single_apply, star_mul, r]
        simp
      rw [h1]
      dsimp only [b0, b]
      simp only [hpi0_ne, ↓reduceIte, star_smul, smul_dotProduct, smul_eq_mul, hr_dot i0 i0,
        Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul]
      congr 1
      change (Real.sqrt w)⁻¹ * w = Real.sqrt w
      field_simp [(Real.sqrt_pos.mpr hw_pos).ne']
      exact (Real.sq_sqrt hw0).symm
    rw [hdot_eq, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg w), Real.sq_sqrt hw0]
  exact ⟨w, a0, b0, hw0, hw1, ha0, hb0, hov, hle_half, hle_w⟩

/-- Direct corollary: for every unit-trace BP `W` and every unit vector `z`, `-(star z ⬝ᵥ W *ᵥ z).re ≤ 1 / 2`. -/
lemma bp_neg_eig_le_half {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {W : State n m} (hW : IsProductPositive W) (hWtr : W.trace.re = 1)
    {z : Fin n × Fin m → ℂ} (hz : (star z ⬝ᵥ z).re = 1) :
    -(star z ⬝ᵥ W *ᵥ z).re ≤ 1 / 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, hhalf, _⟩ := bp_neg_eig_schmidt_bound hn hm hW hWtr hz
  exact hhalf

/-! ## Section 2: Unified Signed Arc Engine (`PROOF_v145 §2` & `PROOF_v13 §§2–4`) -/

/-- Helper: local unitary `(Q ⊗ I_m)` action on vectors. -/
private lemma mulVec_kron_one_conj {n m : ℕ} (Q : Sq n) (u : Fin n × Fin m → ℂ)
    (i : Fin n) (j : Fin m) :
    ((Q ⊗ₖ (1 : Sq m))ᴴ *ᵥ u) (i, j) = ∑ k : Fin n, star (Q k i) * u (k, j) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, kronecker_apply, Matrix.one_apply, apply_ite star, star_zero,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte]

private lemma TrB_conj_first {n m : ℕ} (A : State n m) (Q : Sq n) :
    TrB ((Q ⊗ₖ (1 : Sq m))ᴴ * A * (Q ⊗ₖ (1 : Sq m))) = Qᴴ * TrB A * Q := by
  ext a c
  have hL : TrB ((Q ⊗ₖ (1 : Sq m))ᴴ * A * (Q ⊗ₖ (1 : Sq m))) a c =
      ∑ j : Fin m, ∑ l : Fin n, ∑ k : Fin n, star (Q k a) * A (k, j) (l, j) * Q l c := by
    simp only [TrB, Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kronecker_apply,
      Matrix.one_apply, apply_ite star, star_zero, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]; simp
  have hR : (Qᴴ * TrB A * Q) a c =
      ∑ l : Fin n, ∑ k : Fin n, ∑ j : Fin m, star (Q k a) * A (k, j) (l, j) * Q l c := by
    simp only [TrB, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]

/-- Given Hermitian `W` and orthonormal `u_m, v_m`, replace `(u_m, v_m)` by orthonormal eigenvectors
`(U, V)` maximizing `(1 - t²) ⟨u, W u⟩ + 2 t σ ⟨v, W v⟩`. -/
private lemma eig_opt_signed_arc {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (σ tMax : ℝ) (hCase : (σ = 1 ∧ tMax = Real.sqrt 2 - 1) ∨ (σ = -1 ∧ tMax = 1))
    {W : State N M} (hWh : W.IsHermitian) {t : ℝ} (ht_pos : 0 < t) (ht_lt : t < tMax) (ht_lt1 : t < 1)
    {u_m v_m : Fin N × Fin M → ℂ}
    (hum_n : (star u_m ⬝ᵥ u_m).re = 1) (hvm_n : (star v_m ⬝ᵥ v_m).re = 1) (humvm : star u_m ⬝ᵥ v_m = 0) :
    ∃ (U V : Fin N × Fin M → ℂ) (r s : ℝ),
      (star U ⬝ᵥ U).re = 1 ∧ (star V ⬝ᵥ V).re = 1 ∧ star U ⬝ᵥ V = 0 ∧
      W *ᵥ U = (r : ℂ) • U ∧ W *ᵥ V = ((σ * s : ℝ) : ℂ) • V ∧
      (1 - t ^ 2) * (star u_m ⬝ᵥ W *ᵥ u_m).re + 2 * t * σ * (star v_m ⬝ᵥ W *ᵥ v_m).re ≤
        (1 - t ^ 2) * r + 2 * t * s := by
  have hσ_sq : σ ^ 2 = 1 := by rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  obtain ⟨QW, lam, hQWhQW, hWdiag⟩ := exists_cdiag_of_isHermitian hWh
  have hQWQWh : QW * QWᴴ = 1 := mem_unitaryGroup_iff.mp (mem_unitaryGroup_iff'.mpr hQWhQW)
  have hne_univ : (Finset.univ : Finset (Fin N × Fin M)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith)
  have hcard : 2 ≤ Fintype.card (Fin N × Fin M) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith
  obtain ⟨k1, _, hk1_max⟩ := Finset.exists_max_image Finset.univ lam hne_univ
  have hne_er : (Finset.univ.erase k1 : Finset (Fin N × Fin M)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (mem_univ k1), Finset.card_univ]; omega
  obtain ⟨k2, hk2_mem, hk2_opt⟩ := Finset.exists_max_image (Finset.univ.erase k1) (fun k => σ * lam k) hne_er
  have hk2_ne : k2 ≠ k1 := (Finset.mem_erase.mp hk2_mem).1
  let U : Fin N × Fin M → ℂ := fun p => QW p k1
  let V : Fin N × Fin M → ℂ := fun p => QW p k2
  let r : ℝ := lam k1
  let s : ℝ := σ * lam k2
  have hcol_dot (a b : Fin N × Fin M) :
      star (fun p => QW p a) ⬝ᵥ (fun p => QW p b) = if a = b then 1 else 0 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, dotProduct, Matrix.one_apply] using
      congrFun (congrFun hQWhQW a) b
  have hU_n : (star U ⬝ᵥ U).re = 1 := by rw [show star U ⬝ᵥ U = 1 by simpa using hcol_dot k1 k1, Complex.one_re]
  have hV_n : (star V ⬝ᵥ V).re = 1 := by rw [show star V ⬝ᵥ V = 1 by simpa using hcol_dot k2 k2, Complex.one_re]
  have hUV : star U ⬝ᵥ V = 0 := by simpa [hk2_ne.symm] using hcol_dot k1 k2
  have hWeig (k : Fin N × Fin M) : W *ᵥ (fun p => QW p k) = (lam k : ℂ) • (fun p => QW p k) := by
    funext p
    have h1 : W * QW = QW * diagonal (fun i => (lam i : ℂ)) := by
      rw [hWdiag, cdiag, Matrix.mul_assoc, Matrix.mul_assoc, hQWhQW, Matrix.mul_one]
    have h2 := congrFun (congrFun h1 p) k
    rw [Matrix.mul_diagonal] at h2
    simpa [Matrix.mul_apply, mulVec, dotProduct, mul_comm] using h2
  have hWU : W *ᵥ U = (r : ℂ) • U := hWeig k1
  have hWV : W *ᵥ V = ((σ * s : ℝ) : ℂ) • V := by
    have : σ * s = lam k2 := by
      calc σ * s = σ ^ 2 * lam k2 := by dsimp only [s]; ring
        _ = lam k2 := by rw [hσ_sq, one_mul]
    rw [this]; exact hWeig k2
  refine ⟨U, V, r, s, hU_n, hV_n, hUV, hWU, hWV, ?_⟩
  have hform (p : Fin N × Fin M → ℂ) : (star p ⬝ᵥ W *ᵥ p).re = ∑ k, lam k * ‖(QWᴴ *ᵥ p) k‖ ^ 2 := by
    rw [hWdiag, cdiag]
    have h1 : star p ⬝ᵥ (QW * diagonal (fun i => (lam i : ℂ)) * QWᴴ) *ᵥ p =
        star (QWᴴ *ᵥ p) ⬝ᵥ diagonal (fun i => (lam i : ℂ)) *ᵥ (QWᴴ *ᵥ p) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        show star p ᵥ* QW = star (QWᴴ *ᵥ p) by rw [star_mulVec, conjTranspose_conjTranspose]]
    rw [h1]; simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show star ((QWᴴ *ᵥ p) k) * ((lam k : ℂ) * (QWᴴ *ᵥ p) k) =
      (lam k : ℂ) * (star ((QWᴴ *ᵥ p) k) * (QWᴴ *ᵥ p) k) by ring, Complex.re_ofReal_mul,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hform u_m, hform v_m]
  let x := QWᴴ *ᵥ u_m
  let y := QWᴴ *ᵥ v_m
  have hdot_rot (a b : Fin N × Fin M → ℂ) : star (QWᴴ *ᵥ a) ⬝ᵥ (QWᴴ *ᵥ b) = star a ⬝ᵥ b := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, hQWQWh, one_mulVec]
  have hx_n : (star x ⬝ᵥ x).re = 1 := by rw [hdot_rot]; exact hum_n
  have hy_n : (star y ⬝ᵥ y).re = 1 := by rw [hdot_rot]; exact hvm_n
  have hxy : star x ⬝ᵥ y = 0 := by rw [hdot_rot]; exact humvm
  have hx_sum : ∑ k, ‖x k‖ ^ 2 = 1 := by rw [← norm_sq_eq_dot_re]; exact hx_n
  have hy_sum : ∑ k, ‖y k‖ ^ 2 = 1 := by rw [← norm_sq_eq_dot_re]; exact hy_n
  have hxy_le1 (k : Fin N × Fin M) : ‖x k‖ ^ 2 + ‖y k‖ ^ 2 ≤ 1 := by
    let e : Fin N × Fin M → ℂ := Pi.single k 1
    let rem : Fin N × Fin M → ℂ := e - (star x ⬝ᵥ e) • x - (star y ⬝ᵥ e) • y
    have hrem_nn : 0 ≤ (star rem ⬝ᵥ rem).re := norm_sq_re_nonneg rem
    have hxx : star x ⬝ᵥ x = 1 := by rw [dot_self_eq_re, hx_n, Complex.ofReal_one]
    have hyy : star y ⬝ᵥ y = 1 := by rw [dot_self_eq_re, hy_n, Complex.ofReal_one]
    have hyx : star y ⬝ᵥ x = 0 := by rw [dot_conj_symm_gen, hxy, star_zero]
    have hee : star e ⬝ᵥ e = 1 := by simp [e, dotProduct, Pi.single_apply]
    have hxe : star x ⬝ᵥ e = star (x k) := by simp [e, dotProduct, Pi.single_apply]
    have hye : star y ⬝ᵥ e = star (y k) := by simp [e, dotProduct, Pi.single_apply]
    have hrem_eq : star rem ⬝ᵥ rem = 1 - star (x k) * x k - star (y k) * y k := by
      have hex : star e ⬝ᵥ x = star (star x ⬝ᵥ e) := dot_conj_symm_gen x e
      have hey : star e ⬝ᵥ y = star (star y ⬝ᵥ e) := dot_conj_symm_gen y e
      simp only [rem, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, hxx, hyy, hxy, hyx, hee, hex, hey, hxe, hye, star_star]
      ring
    have hre := congrArg Complex.re hrem_eq
    simp only [Complex.sub_re, Complex.one_re, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    linarith only [hrem_nn, hre]
  have hle_x : ∑ k, lam k * ‖x k‖ ^ 2 ≤ r := by
    calc ∑ k, lam k * ‖x k‖ ^ 2 ≤ ∑ k, r * ‖x k‖ ^ 2 :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hk1_max k (mem_univ k)) (sq_nonneg _)
      _ = r := by rw [← Finset.mul_sum, hx_sum, mul_one]
  rcases hCase with ⟨hσ1, htM1⟩ | ⟨hσm1, _⟩
  · have hgap : 0 ≤ 1 - t ^ 2 - 2 * t := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith only [ht_lt, htM1, hs2, ht_pos]
    have hsum2_le : ∑ k, lam k * (‖x k‖ ^ 2 + ‖y k‖ ^ 2) ≤ r + s := by
      let Rset := (Finset.univ.erase k1).erase k2
      have hsp (f : Fin N × Fin M → ℝ) : ∑ k, f k = f k1 + f k2 + ∑ k ∈ Rset, f k := by
        have h1 := Finset.add_sum_erase Finset.univ f (mem_univ k1)
        have h2 := Finset.add_sum_erase (Finset.univ.erase k1) f hk2_mem
        linarith only [h1, h2]
      have hsp_p := hsp (fun k => ‖x k‖ ^ 2 + ‖y k‖ ^ 2)
      have hsp_lp := hsp (fun k => lam k * (‖x k‖ ^ 2 + ‖y k‖ ^ 2))
      have htot_p : ∑ k, (‖x k‖ ^ 2 + ‖y k‖ ^ 2) = 2 := by
        rw [Finset.sum_add_distrib, hx_sum, hy_sum]; norm_num
      have hs_eq : s = lam k2 := by dsimp only [s]; rw [hσ1, one_mul]
      have hrem_le : ∑ k ∈ Rset, (lam k - s) * (‖x k‖ ^ 2 + ‖y k‖ ^ 2) ≤ 0 := by
        refine Finset.sum_nonpos fun k hk => mul_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
        have hle := hk2_opt k (Finset.mem_of_mem_erase hk)
        rw [hσ1, one_mul, one_mul] at hle; linarith only [hle, hs_eq]
      have h12 : s ≤ r := by rw [hs_eq]; exact hk1_max k2 (mem_univ k2)
      have ht1 : (r - s) * (‖x k1‖ ^ 2 + ‖y k1‖ ^ 2 - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith only [h12]) (by linarith only [hxy_le1 k1])
      have hid : (∑ k, lam k * (‖x k‖ ^ 2 + ‖y k‖ ^ 2)) - (r + s) =
          (r - s) * (‖x k1‖ ^ 2 + ‖y k1‖ ^ 2 - 1) + ∑ k ∈ Rset, (lam k - s) * (‖x k‖ ^ 2 + ‖y k‖ ^ 2) := by
        have hsub : ∑ k ∈ Rset, (lam k - s) * (‖x k‖ ^ 2 + ‖y k‖ ^ 2) =
            (∑ k ∈ Rset, lam k * (‖x k‖ ^ 2 + ‖y k‖ ^ 2)) - s * ∑ k ∈ Rset, (‖x k‖ ^ 2 + ‖y k‖ ^ 2) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ => by ring
        dsimp only [r] at *; rw [hs_eq] at hsub ⊢
        linear_combination hsp_lp + lam k2 * (htot_p - hsp_p) - hsub
      linarith only [hid, ht1, hrem_le]
    have hrew : (1 - t ^ 2) * (∑ k, lam k * ‖x k‖ ^ 2) + 2 * t * σ * (∑ k, lam k * ‖y k‖ ^ 2) =
        (1 - t ^ 2 - 2 * t) * (∑ k, lam k * ‖x k‖ ^ 2) + 2 * t * (∑ k, lam k * (‖x k‖ ^ 2 + ‖y k‖ ^ 2)) := by
      rw [hσ1, mul_one]
      have : ∑ k, lam k * (‖x k‖ ^ 2 + ‖y k‖ ^ 2) = (∑ k, lam k * ‖x k‖ ^ 2) + ∑ k, lam k * ‖y k‖ ^ 2 := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [this]; ring
    rw [hrew]
    nlinarith only [mul_le_mul_of_nonneg_left hle_x hgap,
      mul_le_mul_of_nonneg_left hsum2_le (by linarith only [ht_pos] : 0 ≤ 2 * t)]
  · have hle_y : ∑ k, (-lam k) * ‖y k‖ ^ 2 ≤ s := by
      have hmin (k : Fin N × Fin M) : -lam k ≤ s := by
        by_cases hk : k = k1
        · rw [hk]
          have h12 : lam k2 ≤ lam k1 := hk1_max k2 (mem_univ k2)
          dsimp only [s]; rw [hσm1]; linarith only [h12]
        · have h1 := hk2_opt k (Finset.mem_erase.mpr ⟨hk, mem_univ k⟩)
          dsimp only [s]; rw [hσm1] at h1 ⊢; linarith only [h1]
      calc ∑ k, (-lam k) * ‖y k‖ ^ 2 ≤ ∑ k, s * ‖y k‖ ^ 2 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hmin k) (sq_nonneg _)
        _ = s := by rw [← Finset.mul_sum, hy_sum, mul_one]
    have hrew : 2 * t * σ * (∑ k, lam k * ‖y k‖ ^ 2) = 2 * t * ∑ k, (-lam k) * ‖y k‖ ^ 2 := by
      rw [hσm1]; simp only [neg_mul, Finset.sum_neg_distrib]; ring
    rw [hrew]
    have h1mt2_nn : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht_pos, ht_lt1]
    have h2t_nn : 0 ≤ 2 * t := by linarith only [ht_pos]
    nlinarith only [mul_le_mul_of_nonneg_left hle_x h1mt2_nn, mul_le_mul_of_nonneg_left hle_y h2t_nn]

/-- Extract an interior stationary maximizer `(t, W, U, V, r, s)` for the signed arc functional
whenever a counterexample exists. -/
private lemma exists_max_signed_arc {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (σ tMax : ℝ) (hCase : (σ = 1 ∧ tMax = Real.sqrt 2 - 1) ∨ (σ = -1 ∧ tMax = 1))
    {W0 : State N M} (hW0 : IsProductPositive W0) (hW0tr : W0.trace.re = 1)
    {u0 v0 : Fin N × Fin M → ℂ}
    (hu0 : (star u0 ⬝ᵥ u0).re = 1) (hv0 : (star v0 ⬝ᵥ v0).re = 1) (huv0 : star u0 ⬝ᵥ v0 = 0)
    {t0 : ℝ} (ht0lo : 0 ≤ t0) (ht0hi : t0 ≤ tMax)
    (hgt : 1 < (1 - t0 ^ 2) * (star u0 ⬝ᵥ W0 *ᵥ u0).re + 2 * t0 * σ * (star v0 ⬝ᵥ W0 *ᵥ v0).re) :
    ∃ (t : ℝ) (W : State N M) (U V : Fin N × Fin M → ℂ) (r s : ℝ),
      0 < t ∧ t < tMax ∧ t < 1 ∧
      IsProductPositive W ∧ W.trace.re = 1 ∧
      (star U ⬝ᵥ U).re = 1 ∧ (star V ⬝ᵥ V).re = 1 ∧ star U ⬝ᵥ V = 0 ∧
      W *ᵥ U = (r : ℂ) • U ∧ W *ᵥ V = ((σ * s : ℝ) : ℂ) • V ∧
      s = t * r ∧ 0 < r ∧ 1 < (1 + t ^ 2) * r ∧
      (((1 + t ^ 2) * r : ℝ) : ℂ) • TrB W =
        TrB ((((1 - t ^ 2) * r : ℝ) : ℂ) • vecMulVec U (star U) +
          ((2 * t ^ 2 * r : ℝ) : ℂ) • vecMulVec V (star V)) := by
  have htMax_le1 : tMax ≤ 1 := by
    rcases hCase with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
    · exact le_rfl
  have hσ_sq : σ ^ 2 = 1 := by rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hbdry0 (W : State N M) (hW : IsProductPositive W) (hWtr : W.trace.re = 1)
      (u v : Fin N × Fin M → ℂ) (hu : (star u ⬝ᵥ u).re = 1) :
      (1 - (0 : ℝ) ^ 2) * (star u ⬝ᵥ W *ᵥ u).re + 2 * 0 * σ * (star v ⬝ᵥ W *ᵥ v).re ≤ 1 := by
    have := bp_rayleigh_le_one hW hWtr hu; linarith
  have hbdry1 (W : State N M) (hW : IsProductPositive W) (hWtr : W.trace.re = 1)
      (u v : Fin N × Fin M → ℂ) (hu : (star u ⬝ᵥ u).re = 1) (hv : (star v ⬝ᵥ v).re = 1)
      (huv : star u ⬝ᵥ v = 0) :
      (1 - tMax ^ 2) * (star u ⬝ᵥ W *ᵥ u).re + 2 * tMax * σ * (star v ⬝ᵥ W *ᵥ v).re ≤ 1 := by
    rcases hCase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · let P : State N M := vecMulVec u (star u) + vecMulVec v (star v)
      have hPh : P.IsHermitian :=
        (posSemidef_vecMulVec_self_star u).isHermitian.add (posSemidef_vecMulVec_self_star v).isHermitian
      have hvv_mul (a b c d : Fin N × Fin M → ℂ) :
          vecMulVec a (star b) * vecMulVec c (star d) = (star b ⬝ᵥ c) • vecMulVec a (star d) := by
        ext p q; simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
          smul_eq_mul, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by ring
      have huu : star u ⬝ᵥ u = 1 := by rw [dot_self_eq_re, hu, Complex.ofReal_one]
      have hvv : star v ⬝ᵥ v = 1 := by rw [dot_self_eq_re, hv, Complex.ofReal_one]
      have hvu : star v ⬝ᵥ u = 0 := by rw [dot_conj_symm_gen, huv, star_zero]
      have hPid : P * P = P := by
        dsimp only [P]
        rw [add_mul, mul_add, mul_add, hvv_mul, hvv_mul, hvv_mul, hvv_mul, huu, hvv, huv, hvu]; simp
      have hPtr : P.trace = 2 := by
        dsimp only [P]
        rw [trace_add, trace_vecMulVec, trace_vecMulVec, dotProduct_comm u, dotProduct_comm v, huu, hvv]
        norm_num
      have hT2 := bp_two_largest_eig_sum_all_dims_proof N M hN hM W hW hWtr P hPh hPid hPtr
      have hWP : (W * P).trace.re = (star u ⬝ᵥ W *ᵥ u).re + (star v ⬝ᵥ W *ᵥ v).re := by
        dsimp only [P]
        rw [mul_add, trace_add, mul_vecMulVec, mul_vecMulVec, trace_vecMulVec, trace_vecMulVec,
          dotProduct_comm (W *ᵥ u), dotProduct_comm (W *ᵥ v), Complex.add_re]
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hcoef : 1 - (Real.sqrt 2 - 1) ^ 2 = 2 * (Real.sqrt 2 - 1) := by nlinarith only [hs2]
      have hprod : 2 * (Real.sqrt 2 - 1) * ((1 + Real.sqrt 2) / 2) = 1 := by nlinarith only [hs2]
      have hpos : 0 ≤ 2 * (Real.sqrt 2 - 1) := by
        have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        linarith only [this]
      rw [hWP] at hT2
      rw [hcoef, mul_one]
      linarith only [mul_le_mul_of_nonneg_left hT2 hpos, hprod]
    · have hhalf := bp_neg_eig_le_half (by omega : 1 ≤ N) (by omega : 1 ≤ M) hW hWtr hv
      linarith only [hhalf]
  let Sphere : Set (Fin N × Fin M → ℂ) := {u | (star u ⬝ᵥ u).re = 1}
  have hSphere_cp : IsCompact Sphere := by
    let B : Set (Fin N × Fin M → ℂ) := Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1
    have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
    have hcont : Continuous (fun u : Fin N × Fin M → ℂ => (star u ⬝ᵥ u).re) := by
      have h1 : (fun u : Fin N × Fin M → ℂ => (star u ⬝ᵥ u).re) = fun u => ∑ p, ‖u p‖ ^ 2 := by
        funext u; exact norm_sq_eq_dot_re u
      rw [h1]; exact continuous_finsetSum _ fun p _ => ((continuous_apply p).norm).pow 2
    refine hB.of_isClosed_subset (isClosed_eq hcont continuous_const) fun u hu p _ => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖u p‖ ^ 2 ≤ ∑ q : Fin N × Fin M, ‖u q‖ ^ 2 :=
      Finset.single_le_sum (fun q _ => sq_nonneg ‖u q‖) (mem_univ p)
    have h2 : ∑ q : Fin N × Fin M, ‖u q‖ ^ 2 = 1 := by rw [← norm_sq_eq_dot_re]; exact hu
    nlinarith only [h1, h2, norm_nonneg (u p)]
  let Base : Set (ℝ × State N M × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ)) :=
    Set.Icc (0 : ℝ) tMax ×ˢ
      ({W : State N M | IsProductPositive W ∧ W.trace.re = 1} ×ˢ (Sphere ×ˢ Sphere))
  let Dom : Set (ℝ × State N M × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ)) :=
    Base ∩ {x | star x.2.2.1 ⬝ᵥ x.2.2.2 = 0}
  have hDom_cp : IsCompact Dom := by
    have hbase : IsCompact Base := isCompact_Icc.prod (compact_bp.prod (hSphere_cp.prod hSphere_cp))
    have hcont_dot : Continuous (fun x : ℝ × State N M × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) =>
        star x.2.2.1 ⬝ᵥ x.2.2.2) := by
      simp only [dotProduct, Pi.star_apply]
      exact continuous_finsetSum _ fun p _ =>
        ((continuous_apply p).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).star.mul
          ((continuous_apply p).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    exact hbase.of_isClosed_subset ((hbase.isClosed).inter (isClosed_eq hcont_dot continuous_const))
      Set.inter_subset_left
  let obj : ℝ × State N M × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) → ℝ :=
    fun x => (1 - x.1 ^ 2) * (star x.2.2.1 ⬝ᵥ x.2.1 *ᵥ x.2.2.1).re +
      2 * x.1 * σ * (star x.2.2.2 ⬝ᵥ x.2.1 *ᵥ x.2.2.2).re
  have hobj_cont : Continuous obj := by
    have h1 : Continuous (fun x : ℝ × State N M × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) =>
        star x.2.2.1 ⬝ᵥ x.2.1 *ᵥ x.2.2.1) := by
      simp only [dotProduct, mulVec, Pi.star_apply]
      refine continuous_finsetSum _ fun p _ =>
        ((continuous_apply p).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).star.mul ?_
      exact continuous_finsetSum _ fun q _ =>
        ((continuous_fst.comp continuous_snd).matrix_elem p q).mul
          ((continuous_apply q).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    have h2 : Continuous (fun x : ℝ × State N M × (Fin N × Fin M → ℂ) × (Fin N × Fin M → ℂ) =>
        star x.2.2.2 ⬝ᵥ x.2.1 *ᵥ x.2.2.2) := by
      simp only [dotProduct, mulVec, Pi.star_apply]
      refine continuous_finsetSum _ fun p _ =>
        ((continuous_apply p).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).star.mul ?_
      exact continuous_finsetSum _ fun q _ =>
        ((continuous_fst.comp continuous_snd).matrix_elem p q).mul
          ((continuous_apply q).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    exact ((continuous_const.sub (continuous_fst.pow 2)).mul (Complex.continuous_re.comp h1)).add
      (((continuous_const.mul continuous_fst).mul continuous_const).mul (Complex.continuous_re.comp h2))
  have h0_mem : (t0, W0, u0, v0) ∈ Dom := ⟨⟨⟨ht0lo, ht0hi⟩, ⟨hW0, hW0tr⟩, hu0, hv0⟩, huv0⟩
  obtain ⟨⟨t, W, u_m, v_m⟩, hmax_mem, hmax_is⟩ := hDom_cp.exists_isMaxOn ⟨(t0, W0, u0, v0), h0_mem⟩ hobj_cont.continuousOn
  have ht_lo : 0 ≤ t := hmax_mem.1.1.1
  have ht_hi : t ≤ tMax := hmax_mem.1.1.2
  have hW_bp : IsProductPositive W := hmax_mem.1.2.1.1
  have hW_tr : W.trace.re = 1 := hmax_mem.1.2.1.2
  have hum_n : (star u_m ⬝ᵥ u_m).re = 1 := hmax_mem.1.2.2.1
  have hvm_n : (star v_m ⬝ᵥ v_m).re = 1 := hmax_mem.1.2.2.2
  have humvm : star u_m ⬝ᵥ v_m = 0 := hmax_mem.2
  have hR_m_gt : 1 < obj (t, W, u_m, v_m) := hgt.trans_le (hmax_is h0_mem)
  have ht_pos : 0 < t := by
    refine lt_of_le_of_ne ht_lo fun h0 => ?_
    have := hbdry0 W hW_bp hW_tr u_m v_m hum_n
    dsimp only [obj] at hR_m_gt; rw [← h0] at hR_m_gt; linarith only [this, hR_m_gt]
  have ht_lt : t < tMax := by
    refine lt_of_le_of_ne ht_hi fun h1 => ?_
    have := hbdry1 W hW_bp hW_tr u_m v_m hum_n hvm_n humvm
    dsimp only [obj] at hR_m_gt; rw [h1] at hR_m_gt; linarith only [this, hR_m_gt]
  have ht_lt1 : t < 1 := ht_lt.trans_le htMax_le1
  obtain ⟨U, V, r, s, hU_n, hV_n, hUV, hWU, hWV, hUV_ge_raw⟩ :=
    eig_opt_signed_arc hN hM σ tMax hCase hW_bp.1 ht_pos ht_lt ht_lt1 hum_n hvm_n humvm
  let R : ℝ := (1 - t ^ 2) * r + 2 * t * s
  have hobj_UV_gen (τ : ℝ) : obj (τ, W, U, V) = (1 - τ ^ 2) * r + 2 * τ * s := by
    dsimp only [obj]
    rw [hWU, hWV, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dot_self_eq_re U, dot_self_eq_re V, hU_n, hV_n, Complex.ofReal_one, mul_one, mul_one,
      Complex.ofReal_re, Complex.ofReal_re]
    calc (1 - τ ^ 2) * r + 2 * τ * σ * (σ * s) = (1 - τ ^ 2) * r + 2 * τ * σ ^ 2 * s := by ring
      _ = (1 - τ ^ 2) * r + 2 * τ * s := by rw [hσ_sq]; ring
  have hobj_UV : obj (t, W, U, V) = R := hobj_UV_gen t
  have hUV_ge : obj (t, W, u_m, v_m) ≤ obj (t, W, U, V) := by
    rw [hobj_UV]; exact hUV_ge_raw
  have hR_gt : 1 < R := by linarith only [hR_m_gt, hUV_ge, hobj_UV]
  have hUV_max (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ tMax) : (1 - τ ^ 2) * r + 2 * τ * s ≤ R := by
    have hmem : (τ, W, U, V) ∈ Dom := ⟨⟨⟨hτ0, hτ1⟩, ⟨hW_bp, hW_tr⟩, hU_n, hV_n⟩, hUV⟩
    have h1 := (hmax_is hmem).trans hUV_ge
    rw [hobj_UV, hobj_UV_gen τ] at h1; exact h1
  have hs_eq_tr : s = t * r := by
    by_contra hne
    let δ : ℝ := s - t * r
    have hδ : δ ≠ 0 := sub_ne_zero.mpr hne
    let ε : ℝ := min (min t (tMax - t)) (|δ| / (|r| + 1)) / 2
    have hε_pos : 0 < ε := by
      have h1 : 0 < min t (tMax - t) := lt_min ht_pos (sub_pos.mpr ht_lt)
      have h2 : 0 < |δ| / (|r| + 1) := div_pos (abs_pos.mpr hδ) (by linarith only [abs_nonneg r])
      dsimp only [ε]; linarith only [lt_min h1 h2]
    have hε_t : ε ≤ t := by
      have h1 : ε ≤ min t (tMax - t) / 2 := by
        dsimp only [ε]; linarith only [min_le_left (min t (tMax - t)) (|δ| / (|r| + 1))]
      linarith only [h1, min_le_left t (tMax - t), ht_pos]
    have hε_hi : ε ≤ tMax - t := by
      have h1 : ε ≤ min t (tMax - t) / 2 := by
        dsimp only [ε]; linarith only [min_le_left (min t (tMax - t)) (|δ| / (|r| + 1))]
      linarith only [h1, min_le_right t (tMax - t), ht_lt]
    have hε_r : ε * |r| < |δ| := by
      have h1 : ε ≤ |δ| / (|r| + 1) / 2 := by
        dsimp only [ε]; linarith only [min_le_right (min t (tMax - t)) (|δ| / (|r| + 1))]
      have h2 : ε * (|r| + 1) ≤ |δ| / 2 := by
        have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ |r| + 1 by linarith only [abs_nonneg r])
        rw [div_div, mul_comm (|r| + 1) 2, ← div_div, div_mul_cancel₀ _ (show |r| + 1 ≠ 0 by linarith only [abs_nonneg r])] at this
        exact this
      have h3 : 0 < |δ| := abs_pos.mpr hδ
      nlinarith only [h2, h3, abs_nonneg r, hε_pos]
    rcases lt_or_gt_of_ne hδ with hneg | hpos
    · have hle := hUV_max (t - ε) (by linarith only [hε_t]) (by linarith only [ht_hi, hε_pos])
      have hid : (1 - (t - ε) ^ 2) * r + 2 * (t - ε) * s - R = ε * (2 * (-δ) - ε * r) := by
        dsimp only [R, δ]; ring
      have hgt0 : 0 < 2 * (-δ) - ε * r := by
        have h1 : |δ| = -δ := abs_of_neg hneg
        have h2 : ε * r ≤ ε * |r| := mul_le_mul_of_nonneg_left (le_abs_self r) hε_pos.le
        linarith only [hε_r, h1, h2, hneg]
      nlinarith only [hle, hid, mul_pos hε_pos hgt0]
    · have hle := hUV_max (t + ε) (by linarith only [ht_lo, hε_pos]) (by linarith only [hε_hi])
      have hid : (1 - (t + ε) ^ 2) * r + 2 * (t + ε) * s - R = ε * (2 * δ - ε * r) := by
        dsimp only [R, δ]; ring
      have hgt0 : 0 < 2 * δ - ε * r := by
        have h1 : |δ| = δ := abs_of_pos hpos
        have h2 : ε * r ≤ ε * |r| := mul_le_mul_of_nonneg_left (le_abs_self r) hε_pos.le
        linarith only [hε_r, h1, h2, hpos]
      nlinarith only [hle, hid, mul_pos hε_pos hgt0]
  have hR_eq : R = (1 + t ^ 2) * r := by dsimp only [R]; rw [hs_eq_tr]; ring
  have hr_pos : 0 < r := by nlinarith only [hR_gt, hR_eq, sq_nonneg t]
  let T : State N M := ((1 - t ^ 2 : ℝ) : ℂ) • vecMulVec U (star U) +
    ((2 * t * σ : ℝ) : ℂ) • vecMulVec V (star V)
  have hTh : T.IsHermitian := by
    dsimp only [T]
    simp only [IsHermitian, conjTranspose_add, conjTranspose_smul,
      (posSemidef_vecMulVec_self_star U).isHermitian.eq,
      (posSemidef_vecMulVec_self_star V).isHermitian.eq,
      Complex.star_def, Complex.conj_ofReal]
  have hWT_re : (W * T).trace.re = R := by
    dsimp only [T]
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
      mul_vecMulVec, mul_vecMulVec, trace_vecMulVec, trace_vecMulVec,
      dotProduct_comm (W *ᵥ U), dotProduct_comm (W *ᵥ V), smul_eq_mul, smul_eq_mul,
      Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    exact hobj_UV
  have hmax_V (V' : State N M) (hV' : IsProductPositive V') :
      (V' * T).trace.re ≤ (W * T).trace.re * V'.trace.re := by
    rw [hWT_re]
    rcases Budget.normalized hV' with rfl | ⟨V1, hV1, hV1tr, htr_pos, hVeq⟩
    · simp
    · have hle : obj (t, V1, U, V) ≤ R := by
        rw [← hobj_UV]; exact (hmax_is ⟨⟨⟨ht_lo, ht_hi⟩, ⟨hV1, hV1tr⟩, hU_n, hV_n⟩, hUV⟩).trans hUV_ge
      have heq : (V' * T).trace.re = V'.trace.re * obj (t, V1, U, V) := by
        conv_lhs => rw [hVeq, Matrix.smul_mul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
        congr 1; dsimp only [T, obj]
        rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, trace_add, trace_smul, trace_smul,
          mul_vecMulVec, mul_vecMulVec, trace_vecMulVec, trace_vecMulVec,
          dotProduct_comm (V1 *ᵥ U), dotProduct_comm (V1 *ᵥ V), smul_eq_mul, smul_eq_mul,
          Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      rw [heq]; nlinarith only [hle, htr_pos]
  have hstat := stationary_TrB hW_bp hTh hW_tr hmax_V
  have hWT_eq : W * T = (((1 - t ^ 2) * r : ℝ) : ℂ) • vecMulVec U (star U) +
      ((2 * t ^ 2 * r : ℝ) : ℂ) • vecMulVec V (star V) := by
    dsimp only [T]
    rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_vecMulVec, mul_vecMulVec,
      hWU, hWV, smul_vecMulVec, smul_vecMulVec, smul_smul, smul_smul,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 2; congr 1; rw [hs_eq_tr]
    calc 2 * t * σ * (σ * (t * r)) = 2 * t ^ 2 * r * σ ^ 2 := by ring
      _ = 2 * t ^ 2 * r := by rw [hσ_sq, mul_one]
  rw [hWT_re, hWT_eq, hR_eq] at hstat
  exact ⟨t, W, U, V, r, s, ht_pos, ht_lt, ht_lt1, hW_bp, hW_tr,
    hU_n, hV_n, hUV, hWU, hWV, hs_eq_tr, hr_pos, by linarith only [hR_gt, hR_eq], hstat⟩

/-- Positive-sign (`σ = 1, t < √2 - 1`) scalar contradiction via `TwoEnds.force_positive` + affine-in-`M`. -/
private lemma signed_arc_pos_contradiction
    (t x y u b v z h q M_mass : ℝ)
    (ht_pos : 0 < t) (ht_lt : t < Real.sqrt 2 - 1) (ht_lt1 : t < 1)
    (hx0 : 0 ≤ x) (hx_lt1 : x < 1) (hy0 : 0 ≤ y) (hy_pos : 0 < y) (hy_lt1 : y < 1)
    (hb1 : 1 ≤ b) (hv_pos : 0 < v) (hz0 : 0 ≤ z)
    (hh_pos : 0 < h) (hq_pos : 0 < q) (hM_nn : 0 ≤ M_mass)
    (hu_def : u = 2 * y ^ 2 - 1) (hv2 : v ^ 2 = 1 + t ^ 2 * u)
    (hb2 : b ^ 2 = 1 + t ^ 2) (hz2 : z ^ 2 = 2 * t ^ 2 + (1 - t ^ 2) * x ^ 2)
    (h1_mass : h + q * x ^ 2 = 1 - M_mass) (h2_mass : h * y ^ 2 + q = 1 - M_mass)
    (hE : 1 + x * (t * y) < h * v ^ 2 + M_mass * (b * v) + x * (q * v * z))
    (hD : 1 + t * y < h * v ^ 2 + M_mass * (b * v) + q * v * z) : False := by
  have hhe : h * v ^ 2 + q * z ^ 2 = (1 - M_mass) * b ^ 2 := by
    linarith only [congrArg (fun w : ℝ => h * w) hv2, congrArg (fun w : ℝ => q * w) hz2,
      congrArg (fun w : ℝ => h * t ^ 2 * w) hu_def,
      congrArg (fun w : ℝ => (1 - M_mass) * w) hb2,
      congrArg (fun w : ℝ => (1 - t ^ 2) * w) h1_mass,
      congrArg (fun w : ℝ => 2 * t ^ 2 * w) h2_mass]
  have hcs : h * v + q * x * z ≤ (1 - M_mass) * b := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < b)
    linarith only [mul_nonneg hh_pos.le (sq_nonneg (v - b)),
      mul_nonneg hq_pos.le (sq_nonneg (z - b * x)), hhe,
      congrArg (fun w : ℝ => b ^ 2 * w) h1_mass]
  have hE' : 1 + x * (t * y) ≤ b * v := by linarith only [hE, mul_le_mul_of_nonneg_right hcs hv_pos.le]
  have hD' : b * v < 1 + t * y := by
    have H : b * v ≤ 1 + (t * y) ^ 2 := by
      have hsq : (b * v) ^ 2 ≤ (1 + (t * y) ^ 2) ^ 2 := by
        rw [mul_pow, hb2, hv2, hu_def]; nlinarith [sq_nonneg (t ^ 2 * (1 - y ^ 2))]
      nlinarith [mul_pos (by linarith : 0 < b) hv_pos]
    have hty_lt1 : t * y < 1 := by nlinarith
    nlinarith [mul_pos ht_pos hy_pos]
  have hstep1 : t * y * ((1 - M_mass) * (b * v) - h * v ^ 2) < q * v * z * (b * v - 1) := by
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hx_lt1.le)
    linarith only [mul_lt_mul_of_pos_left hE (sub_pos.mpr hD'),
      mul_le_mul_of_nonneg_left hD.le (sub_nonneg.mpr hE')]
  have hstep2 : y * (2 * t ^ 2 + x ^ 2 * (b * v + 1 - t ^ 2)) < t * z * (v + b * u) := by
    have K : (b * v - 1) * (b + v) = t ^ 2 * (v + b * u) := by
      linarith only [congrArg (fun w : ℝ => b * w) hv2, congrArg (fun w : ℝ => v * w) hb2]
    have F : ((1 - M_mass) * b - h * v) * (b + v) = q * (2 * t ^ 2 + x ^ 2 * (b * v + 1 - t ^ 2)) := by
      linarith only [congrArg (fun w : ℝ => h * t ^ 2 * w) hu_def,
        congrArg (fun w : ℝ => h * w) hv2, congrArg (fun w : ℝ => (1 - M_mass) * w) hb2,
        congrArg (fun w : ℝ => b * v * w) h1_mass, congrArg (fun w : ℝ => (1 - t ^ 2) * w) h1_mass,
        congrArg (fun w : ℝ => 2 * t ^ 2 * w) h2_mass]
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ t * q * v by positivity)
    linarith only [mul_lt_mul_of_pos_right hstep1 (show 0 < b + v by linarith),
      congrArg (fun w : ℝ => t * y * v * w) F, congrArg (fun w : ℝ => q * v * z * w) K]
  obtain ⟨hu_pos, hx2_lt⟩ := TwoEnds.force_positive t x y u b v z (Real.sqrt 2)
    ht_pos ht_lt1 hy0 hy_lt1.le hb1 hv_pos hz0 (by positivity) (Real.sq_sqrt (by norm_num))
    hu_def hv2 hb2 hz2 hstep2
  have hu_lt1 : u < 1 := by rw [hu_def]; nlinarith [hy_lt1, hy0]
  have hvz_le : v * z ≤ Real.sqrt 2 * t * (1 + u / 2) := by
    have hz2_le : z ^ 2 ≤ 2 * t ^ 2 * (1 + (1 - t ^ 2) * u) := by
      have ha_nn : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht_pos, ht_lt1]
      nlinarith only [hz2, hx2_lt, ha_nn]
    have hprod_le : (v * z) ^ 2 ≤ (Real.sqrt 2 * t * (1 + u / 2)) ^ 2 := by
      rw [mul_pow, hv2, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      have h1 : (1 + t ^ 2 * u) * (1 + (1 - t ^ 2) * u) ≤ (1 + u / 2) ^ 2 := by
        nlinarith only [sq_nonneg ((1 / 2 - t ^ 2) * u)]
      have h2 : (1 + t ^ 2 * u) * z ^ 2 ≤ (1 + t ^ 2 * u) * (2 * t ^ 2 * (1 + (1 - t ^ 2) * u)) :=
        mul_le_mul_of_nonneg_left hz2_le (by nlinarith only [hv2, sq_nonneg v])
      have ht2_nn : 0 ≤ 2 * t ^ 2 := by positivity
      nlinarith only [h1, h2, ht2_nn]
    exact le_of_sq_le_sq hprod_le (by positivity)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_lo : (141 / 100 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hvz_lt1 : v * z < 1 := by
    have h1 : Real.sqrt 2 * t ≤ 2 - Real.sqrt 2 := by nlinarith only [ht_lt, hs2, Real.sqrt_nonneg 2]
    have h2 : 1 + u / 2 ≤ 3 / 2 := by linarith only [hu_lt1]
    have h3 : 0 ≤ Real.sqrt 2 * t := by positivity
    nlinarith only [hvz_le, h1, h2, h3, hs2_lo, hu_pos]
  have hv_ge1 : 1 ≤ v := by nlinarith only [hv2, hu_pos, sq_nonneg t, hv_pos]
  have hq_term : q * (v * z - v ^ 2 * x ^ 2) ≤ (1 - M_mass) * (1 - y ^ 2) * (v * z) := by
    have hq_eq : (1 - x ^ 2 * y ^ 2) * q = (1 - M_mass) * (1 - y ^ 2) := by
      linear_combination h2_mass - y ^ 2 * h1_mass
    have hden_pos : 0 < 1 - x ^ 2 * y ^ 2 := by
      have hx2 : x ^ 2 < 1 := by nlinarith only [hx0, hx_lt1]
      have hy2 : y ^ 2 < 1 := by nlinarith only [hy0, hy_lt1]
      nlinarith only [hx2, hy2, sq_nonneg x, sq_nonneg y]
    have hineq : v * z - v ^ 2 * x ^ 2 ≤ v * z * (1 - x ^ 2 * y ^ 2) := by
      have h1 : v * z * y ^ 2 ≤ v ^ 2 := by nlinarith only [hvz_lt1, hv_ge1, hy_lt1, hy0, mul_nonneg hv_pos.le hz0]
      nlinarith only [h1, sq_nonneg x]
    have h1mM_nn : 0 ≤ 1 - M_mass := by nlinarith only [h1_mass, hh_pos, hq_pos, sq_nonneg x]
    have h1my2_nn : 0 ≤ 1 - y ^ 2 := by nlinarith only [hy_lt1, hy0]
    have h1 : (1 - x ^ 2 * y ^ 2) * (q * (v * z - v ^ 2 * x ^ 2)) ≤
        (1 - x ^ 2 * y ^ 2) * ((1 - M_mass) * (1 - y ^ 2) * (v * z)) := by
      calc (1 - x ^ 2 * y ^ 2) * (q * (v * z - v ^ 2 * x ^ 2))
          = (1 - M_mass) * (1 - y ^ 2) * (v * z - v ^ 2 * x ^ 2) := by rw [← mul_assoc, hq_eq]
        _ ≤ (1 - M_mass) * (1 - y ^ 2) * (v * z * (1 - x ^ 2 * y ^ 2)) :=
            mul_le_mul_of_nonneg_left hineq (mul_nonneg h1mM_nn h1my2_nn)
        _ = (1 - x ^ 2 * y ^ 2) * ((1 - M_mass) * (1 - y ^ 2) * (v * z)) := by ring
    nlinarith only [h1, hden_pos]
  have hD_M0 : 1 + t * y < v ^ 2 + (1 - y ^ 2) * (v * z) := by
    have h1mM_pos : 0 < 1 - M_mass := by nlinarith only [h1_mass, hh_pos, hq_pos, sq_nonneg x]
    have hrew : h * v ^ 2 + M_mass * (b * v) + q * v * z =
        M_mass * (b * v) + (1 - M_mass) * v ^ 2 + q * (v * z - v ^ 2 * x ^ 2) := by
      linarith only [congrArg (fun w : ℝ => w * v ^ 2) h1_mass]
    have hcomb : 1 + t * y < M_mass * (b * v) + (1 - M_mass) * (v ^ 2 + (1 - y ^ 2) * (v * z)) := by
      linarith only [hD, hrew, hq_term]
    have hM_le : M_mass * (b * v) ≤ M_mass * (1 + t * y) := mul_le_mul_of_nonneg_left hD'.le hM_nn
    nlinarith only [hcomb, hM_le, h1mM_pos]
  have hstep_u : y < t * u + ((1 - u) / 2) * Real.sqrt 2 * (1 + u / 2) := by
    have h1my2 : 1 - y ^ 2 = (1 - u) / 2 := by rw [hu_def]; ring
    have h1 : t * y < t ^ 2 * u + ((1 - u) / 2) * (Real.sqrt 2 * t * (1 + u / 2)) := by
      have hmul := mul_le_mul_of_nonneg_left hvz_le (show 0 ≤ (1 - u) / 2 by linarith only [hu_lt1])
      rw [h1my2] at hD_M0
      linarith only [hD_M0, hv2, hmul]
    nlinarith only [h1, ht_pos]
  let aConst : ℝ := Real.sqrt 2 - 1
  have hsy_ge : 1 + aConst * u ≤ Real.sqrt 2 * y := by
    have hsq : (1 + aConst * u) ^ 2 ≤ (Real.sqrt 2 * y) ^ 2 := by
      rw [mul_pow, hs2]
      have h2y2 : 2 * y ^ 2 = 1 + u := by rw [hu_def]; ring
      have ha_id : 2 * aConst + aConst ^ 2 = 1 := by dsimp only [aConst]; nlinarith only [hs2]
      have hu1mu : 0 ≤ u * (1 - u) := by nlinarith only [hu_pos, hu_lt1]
      nlinarith only [h2y2, ha_id, mul_nonneg (sq_nonneg aConst) hu1mu]
    exact le_of_sq_le_sq hsq (by positivity)
  have hstep_mul := mul_lt_mul_of_pos_left hstep_u (show 0 < Real.sqrt 2 by positivity)
  have ht_le_a : t ≤ aConst := ht_lt.le
  have hcoef_neg : Real.sqrt 2 * aConst - aConst - 1 / 2 < 0 := by
    dsimp only [aConst]; nlinarith only [hs2, hs2_lo]
  have hrhs_eq : Real.sqrt 2 * (t * u + ((1 - u) / 2) * Real.sqrt 2 * (1 + u / 2)) =
      Real.sqrt 2 * t * u + (1 - u) * (1 + u / 2) := by
    have : Real.sqrt 2 * (((1 - u) / 2) * Real.sqrt 2 * (1 + u / 2)) = (1 - u) * (1 + u / 2) := by
      calc Real.sqrt 2 * (((1 - u) / 2) * Real.sqrt 2 * (1 + u / 2))
          = (Real.sqrt 2 ^ 2 / 2) * (1 - u) * (1 + u / 2) := by ring
        _ = (1 - u) * (1 + u / 2) := by rw [hs2]; ring
    linarith only [mul_add (Real.sqrt 2) (t * u) (((1 - u) / 2) * Real.sqrt 2 * (1 + u / 2)), this]
  rw [hrhs_eq] at hstep_mul
  have h1 : Real.sqrt 2 * t * u ≤ Real.sqrt 2 * aConst * u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le_a (Real.sqrt_nonneg 2)) hu_pos.le
  nlinarith only [hsy_ge, hstep_mul, h1, hcoef_neg, hu_pos, sq_nonneg u]

/-- Neutralize rows `i ≥ 2` on factor 1 via `exists_neutral_unitary` for a stationary signed-arc maximizer. -/
private lemma signed_arc_neutralize {N M : ℕ} (hN : 2 ≤ N)
    {σ t r s : ℝ} (hσ_sq : σ ^ 2 = 1) (hr_pos : 0 < r)
    {W : State N M} (hW_bp : IsProductPositive W)
    {U V : Fin N × Fin M → ℂ}
    (hU_n : (star U ⬝ᵥ U).re = 1) (hV_n : (star V ⬝ᵥ V).re = 1) (hUV : star U ⬝ᵥ V = 0)
    (hWU : W *ᵥ U = (r : ℂ) • U) (hWV : W *ᵥ V = ((σ * s : ℝ) : ℂ) • V)
    (hstat : (((1 + t ^ 2) * r : ℝ) : ℂ) • TrB W =
      TrB ((((1 - t ^ 2) * r : ℝ) : ℂ) • vecMulVec U (star U) +
        ((2 * t ^ 2 * r : ℝ) : ℂ) • vecMulVec V (star V))) :
    ∃ (W1 : State N M) (rU rV : Fin N → Fin M → ℂ),
      IsProductPositive W1 ∧
      (∑ i : Fin N, (star (rU i) ⬝ᵥ rU i).re = 1) ∧
      (∑ i : Fin N, (star (rV i) ⬝ᵥ rV i).re = 1) ∧
      (∀ i : Fin N, star (rU i) ⬝ᵥ rV i = 0) ∧
      (∀ i : Fin N, 2 ≤ i.val → (star (rV i) ⬝ᵥ rV i).re = (star (rU i) ⬝ᵥ rU i).re) ∧
      (∀ i : Fin N, (1 + t ^ 2) * blockTr W1 i =
        (1 - t ^ 2) * (star (rU i) ⬝ᵥ rU i).re + 2 * t ^ 2 * (star (rV i) ⬝ᵥ rV i).re) ∧
      (∀ i : Fin N, ∑ j : Fin N, (star (rU i) ⬝ᵥ piece W1 i j *ᵥ rU j).re = r * (star (rU i) ⬝ᵥ rU i).re) ∧
      (∀ i : Fin N, ∑ j : Fin N, σ * (star (rV i) ⬝ᵥ piece W1 i j *ᵥ rV j).re = s * (star (rV i) ⬝ᵥ rV i).re) := by
  let R : ℝ := (1 + t ^ 2) * r
  let C : Sq N := fun k l => ∑ j : Fin M, V (k, j) * star (U (l, j))
  let H1 : Sq N := fun k l => ∑ j : Fin M, (U (k, j) * star (U (l, j)) - V (k, j) * star (V (l, j)))
  let H2 : Sq N := ((1 / 2 : ℝ) : ℂ) • (C + Cᴴ)
  let H3 : Sq N := (-(Complex.I / 2)) • (C - Cᴴ)
  have hH1 : H1.IsHermitian := by
    ext a c; rw [conjTranspose_apply]; simp only [H1, star_sum, star_sub, star_mul, star_star]
  have hH2 : H2.IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose, add_comm,
      Complex.star_def, Complex.conj_ofReal]
  have hH3 : H3.IsHermitian := by
    ext a c; rw [conjTranspose_apply]
    simp only [H3, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul,
      star_mul, star_neg, star_div₀, star_sub, star_star]
    rw [Complex.star_def, Complex.conj_I, map_ofNat]; ring
  have hC_tr : C.trace = 0 := by
    have : C.trace = star U ⬝ᵥ V := by
      simp only [C, Matrix.trace, Matrix.diag, dotProduct, Fintype.sum_prod_type, Pi.star_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [this, hUV]
  have hH1_tr : H1.trace.re = 0 := by
    have h1 : H1.trace = star U ⬝ᵥ U - star V ⬝ᵥ V := by
      simp only [H1, Matrix.trace, Matrix.diag, Finset.sum_sub_distrib, dotProduct,
        Fintype.sum_prod_type, Pi.star_apply]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h1, Complex.sub_re, hU_n, hV_n, sub_self]
  have hH2_tr : H2.trace.re = 0 := by
    have hCh : Cᴴ.trace = 0 := by rw [trace_conjTranspose, hC_tr, star_zero]
    simp [H2, trace_add, hC_tr, hCh]
  have hH3_tr : H3.trace.re = 0 := by
    have hCh : Cᴴ.trace = 0 := by rw [trace_conjTranspose, hC_tr, star_zero]
    simp [H3, trace_sub, hC_tr, hCh]
  obtain ⟨Q, hQu, hQ1, hQ2, hQ3⟩ := exists_neutral_unitary N hN H1 H2 H3 hH1 hH2 hH3 hH1_tr hH2_tr hH3_tr
  let QI : State N M := Q ⊗ₖ (1 : Sq M)
  have hQI_mul : QI * QIᴴ = 1 := by
    dsimp only [QI]
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      show Q * Qᴴ = 1 from mem_unitaryGroup_iff.mp hQu, one_kronecker_one]
  let W1 : State N M := QIᴴ * W * QI
  let U1 : Fin N × Fin M → ℂ := QIᴴ *ᵥ U
  let V1 : Fin N × Fin M → ℂ := QIᴴ *ᵥ V
  have hW1_bp : IsProductPositive W1 := Budget.local_bp hW_bp Q
  have hdot_rot1 (a b : Fin N × Fin M → ℂ) : star (QIᴴ *ᵥ a) ⬝ᵥ (QIᴴ *ᵥ b) = star a ⬝ᵥ b := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, hQI_mul, one_mulVec]
  have hU1_n : (star U1 ⬝ᵥ U1).re = 1 := by rw [hdot_rot1]; exact hU_n
  have hV1_n : (star V1 ⬝ᵥ V1).re = 1 := by rw [hdot_rot1]; exact hV_n
  have hW1U1 : W1 *ᵥ U1 = (r : ℂ) • U1 := by
    dsimp only [W1, U1]
    rw [mulVec_mulVec, show QIᴴ * W * QI * QIᴴ = QIᴴ * W by
      rw [Matrix.mul_assoc, hQI_mul, Matrix.mul_one], ← mulVec_mulVec, hWU, Matrix.mulVec_smul]
  have hW1V1 : W1 *ᵥ V1 = ((σ * s : ℝ) : ℂ) • V1 := by
    dsimp only [W1, V1]
    rw [mulVec_mulVec, show QIᴴ * W * QI * QIᴴ = QIᴴ * W by
      rw [Matrix.mul_assoc, hQI_mul, Matrix.mul_one], ← mulVec_mulVec, hWV, Matrix.mulVec_smul]
  let rU (i : Fin N) : Fin M → ℂ := fun j => U1 (i, j)
  let rV (i : Fin N) : Fin M → ℂ := fun j => V1 (i, j)
  refine ⟨W1, rU, rV, hW1_bp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [rU, dotProduct, Fintype.sum_prod_type, Pi.star_apply, Complex.re_sum] using hU1_n
  · simpa only [rV, dotProduct, Fintype.sum_prod_type, Pi.star_apply, Complex.re_sum] using hV1_n
  · intro i
    have hC_rot : (Qᴴ * C * Q) i i = star (rU i) ⬝ᵥ rV i := by
      rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
      simp only [conjTranspose_apply, C, rU, rV, U1, V1, QI, mulVec_kron_one_conj,
        dotProduct, Pi.star_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hre : ((Qᴴ * C * Q) i i).re = 0 := by
      have h := hQ2 i
      have heq : Qᴴ * H2 * Q = ((1 / 2 : ℝ) : ℂ) • (Qᴴ * C * Q + (Qᴴ * C * Q)ᴴ) := by
        dsimp only [H2]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
          conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      rw [heq] at h
      simp only [Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, smul_eq_mul,
        Complex.re_ofReal_mul, Complex.add_re, Complex.star_def, Complex.conj_re] at h; linarith only [h]
    have him : ((Qᴴ * C * Q) i i).im = 0 := by
      have h := hQ3 i
      have heq : Qᴴ * H3 * Q = (-(Complex.I / 2)) • (Qᴴ * C * Q - (Qᴴ * C * Q)ᴴ) := by
        dsimp only [H3]
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
      rw [heq] at h
      simp only [Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul,
        neg_mul, Complex.neg_re, div_mul_eq_mul_div, Complex.div_ofNat_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, zero_sub, Complex.sub_im, Complex.star_def,
        Complex.conj_im] at h; linarith only [h]
    rw [← hC_rot]; exact Complex.ext hre him
  · intro i hi
    have h1 := hQ1 i hi
    have hH1_rot : (Qᴴ * H1 * Q) i i = star (rU i) ⬝ᵥ rU i - star (rV i) ⬝ᵥ rV i := by
      rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
      simp only [conjTranspose_apply, H1, rU, rV, U1, V1, QI, mulVec_kron_one_conj,
        dotProduct, Pi.star_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum,
        mul_sub, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_comm]; conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      · rw [Finset.sum_comm]; conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hre := congrArg Complex.re hH1_rot
    rw [Complex.sub_re] at hre
    linarith only [h1, hre]
  · intro i
    have hTrB_add (A B : State N M) : TrB (A + B) = TrB A + TrB B := by ext a c; simp [TrB, Finset.sum_add_distrib]
    have hTrB_smul (z : ℂ) (A : State N M) : TrB (z • A) = z • TrB A := by ext a c; simp [TrB, Finset.mul_sum]
    have hvv (x : Fin N × Fin M → ℂ) : vecMulVec (QIᴴ *ᵥ x) (star (QIᴴ *ᵥ x)) = QIᴴ * vecMulVec x (star x) * QI := by
      ext p q
      simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Pi.star_apply,
        conjTranspose_apply, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => by ring
    have hstat1 : (R : ℂ) • TrB W1 = (((1 - t ^ 2) * r : ℝ) : ℂ) • TrB (vecMulVec U1 (star U1)) +
        ((2 * t ^ 2 * r : ℝ) : ℂ) • TrB (vecMulVec V1 (star V1)) := by
      calc (R : ℂ) • TrB W1 = Qᴴ * ((R : ℂ) • TrB W) * Q := by
              rw [TrB_conj_first W Q, Matrix.mul_smul, Matrix.smul_mul]
        _ = Qᴴ * TrB ((((1 - t ^ 2) * r : ℝ) : ℂ) • vecMulVec U (star U) +
              ((2 * t ^ 2 * r : ℝ) : ℂ) • vecMulVec V (star V)) * Q := by rw [hstat]
        _ = (((1 - t ^ 2) * r : ℝ) : ℂ) • (Qᴴ * TrB (vecMulVec U (star U)) * Q) +
            ((2 * t ^ 2 * r : ℝ) : ℂ) • (Qᴴ * TrB (vecMulVec V (star V)) * Q) := by
              rw [hTrB_add, hTrB_smul, hTrB_smul, Matrix.mul_add, Matrix.add_mul,
                Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
        _ = (((1 - t ^ 2) * r : ℝ) : ℂ) • TrB (vecMulVec U1 (star U1)) +
            ((2 * t ^ 2 * r : ℝ) : ℂ) • TrB (vecMulVec V1 (star V1)) := by
              dsimp only [U1, V1]; rw [hvv U, hvv V, TrB_conj_first, TrB_conj_first]
    have h := congrArg Complex.re (congrFun (congrFun hstat1 i) i)
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re] at h
    have htu : (TrB (vecMulVec U1 (star U1)) i i).re = (star (rU i) ⬝ᵥ rU i).re := by
      simp only [TrB, vecMulVec_apply, Pi.star_apply, rU, dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => congrArg Complex.re (mul_comm _ _)
    have htv : (TrB (vecMulVec V1 (star V1)) i i).re = (star (rV i) ⬝ᵥ rV i).re := by
      simp only [TrB, vecMulVec_apply, Pi.star_apply, rV, dotProduct, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => congrArg Complex.re (mul_comm _ _)
    rw [TrB_diag_re, htu, htv] at h
    dsimp only [R] at h
    nlinarith only [h, hr_pos]
  · intro i
    have h1 : ∑ j : Fin N, (star (rU i) ⬝ᵥ piece W1 i j *ᵥ rU j) = star (rU i) ⬝ᵥ (fun l => (W1 *ᵥ U1) (i, l)) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, piece, rU, Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    have h2 : (fun l => (W1 *ᵥ U1) (i, l)) = (r : ℂ) • rU i := funext fun l => congrFun hW1U1 (i, l)
    have hre := congrArg Complex.re h1
    rw [Complex.re_sum, h2, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hre
    exact hre
  · intro i
    have h1 : ∑ j : Fin N, (star (rV i) ⬝ᵥ piece W1 i j *ᵥ rV j) = star (rV i) ⬝ᵥ (fun l => (W1 *ᵥ V1) (i, l)) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, piece, rV, Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    have h2 : (fun l => (W1 *ᵥ V1) (i, l)) = ((σ * s : ℝ) : ℂ) • rV i := funext fun l => congrFun hW1V1 (i, l)
    have hre := congrArg Complex.re h1
    rw [Complex.re_sum, h2, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul] at hre
    rw [← Finset.mul_sum, hre]
    calc σ * (σ * s * (star (rV i) ⬝ᵥ rV i).re) = σ ^ 2 * (s * (star (rV i) ⬝ᵥ rV i).re) := by ring
      _ = s * (star (rV i) ⬝ᵥ rV i).re := by rw [hσ_sq, one_mul]

/-- Unified signed arc bound:
- For `σ = 1`, `tMax = √2 - 1` (`PROOF_v145 §1–2`): `(1 - t²) Re ⟨u, W u⟩ + 2 t Re ⟨v, W v⟩ ≤ 1`.
- For `σ = -1`, `tMax = 1` (`PROOF_v13 §§2–4`): `(1 - t²) Re ⟨u, W u⟩ - 2 t Re ⟨v, W v⟩ ≤ 1`. -/
private theorem bp_signed_arc_bound {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (σ tMax : ℝ) (hCase : (σ = 1 ∧ tMax = Real.sqrt 2 - 1) ∨ (σ = -1 ∧ tMax = 1))
    {W0 : State N M} (hW0 : IsProductPositive W0) (hW0tr : W0.trace.re = 1)
    {u0 v0 : Fin N × Fin M → ℂ}
    (hu0 : (star u0 ⬝ᵥ u0).re = 1) (hv0 : (star v0 ⬝ᵥ v0).re = 1) (huv0 : star u0 ⬝ᵥ v0 = 0)
    {t0 : ℝ} (ht0lo : 0 ≤ t0) (ht0hi : t0 ≤ tMax) :
    (1 - t0 ^ 2) * (star u0 ⬝ᵥ W0 *ᵥ u0).re + 2 * t0 * σ * (star v0 ⬝ᵥ W0 *ᵥ v0).re ≤ 1 := by
  by_contra! hgt
  have hσ_sq : σ ^ 2 = 1 := by rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hσ_abs : |σ| = 1 := by rcases hCase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  obtain ⟨t, W, U, V, r, s, ht_pos, ht_lt, ht_lt1, hW_bp, _hW_tr, hU_n, hV_n, hUV,
    hWU, hWV, hs_eq_tr, hr_pos, hR_gt, hstat⟩ :=
    exists_max_signed_arc hN hM σ tMax hCase hW0 hW0tr hu0 hv0 huv0 ht0lo ht0hi hgt
  let R : ℝ := (1 + t ^ 2) * r
  obtain ⟨W1, rU, rV, hW1_bp, hpi_sum, hqi_sum, hrow_orth, hrow_neu, hrow_stat, hf_row, hg_row⟩ :=
    signed_arc_neutralize hN hσ_sq hr_pos hW_bp hU_n hV_n hUV hWU hWV hstat
  let pi (i : Fin N) : ℝ := (star (rU i) ⬝ᵥ rU i).re
  let qi (i : Fin N) : ℝ := (star (rV i) ⬝ᵥ rV i).re
  change ∑ i : Fin N, pi i = 1 at hpi_sum
  change ∑ i : Fin N, qi i = 1 at hqi_sum
  change ∀ i : Fin N, 2 ≤ i.val → qi i = pi i at hrow_neu
  change ∀ i : Fin N, (1 + t ^ 2) * blockTr W1 i = (1 - t ^ 2) * pi i + 2 * t ^ 2 * qi i at hrow_stat
  change ∀ i : Fin N, ∑ j : Fin N, (star (rU i) ⬝ᵥ piece W1 i j *ᵥ rU j).re = r * pi i at hf_row
  change ∀ i : Fin N, ∑ j : Fin N, σ * (star (rV i) ⬝ᵥ piece W1 i j *ᵥ rV j).re = s * qi i at hg_row
  have hpi_nn (i : Fin N) : 0 ≤ pi i := norm_sq_re_nonneg (rU i)
  have hqi_nn (i : Fin N) : 0 ≤ qi i := norm_sq_re_nonneg (rV i)
  -- Neutral set `S = {i | 2 ≤ i.val}`, top two rows `{i0, i1}`:
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => 2 ≤ i.val)
  let M_mass : ℝ := ∑ i ∈ S, pi i
  have hdisj : Disjoint ({i0, i1} : Finset (Fin N)) S := by
    rw [Finset.disjoint_left]; intro i hi hiS
    have h2 := (Finset.mem_filter.mp hiS).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [i0, i1] at h2
  have hunion : ({i0, i1} : Finset (Fin N)) ∪ S = Finset.univ := by
    ext i; simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      mem_univ, true_and, iff_true]
    by_cases h2 : 2 ≤ i.val
    · exact Or.inr h2
    · left
      have : i.val = 0 ∨ i.val = 1 := by omega
      rcases this with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
  have hsplit (f : Fin N → ℝ) : ∑ i : Fin N, f i = f i0 + f i1 + ∑ i ∈ S, f i := by
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair hi01]
  have hvn_u (i : Fin N) : vn (rU i) = Real.sqrt (pi i) := by
    have h := congrArg Real.sqrt (vn_sq (rU i)); rwa [Real.sqrt_sq (vn_nonneg _)] at h
  have hvn_v (i : Fin N) : vn (rV i) = Real.sqrt (qi i) := by
    have h := congrArg Real.sqrt (vn_sq (rV i)); rwa [Real.sqrt_sq (vn_nonneg _)] at h
  -- First rule out `pi i0 = qi i0` (all rows neutral → `r + s ≤ 1`, contradicting `r + s > R > 1`!):
  have hne_0 : pi i0 ≠ qi i0 := by
    intro heq0
    have heq1 : pi i1 = qi i1 := by
      have hp := hsplit pi; have hq := hsplit qi
      have hS_eq : ∑ i ∈ S, qi i = M_mass := Finset.sum_congr rfl fun i hi => hrow_neu i (Finset.mem_filter.mp hi).2
      linarith [hpi_sum, hqi_sum]
    have hall_eq (i : Fin N) : qi i = pi i := by
      by_cases h2 : 2 ≤ i.val
      · exact hrow_neu i h2
      · have : i = i0 ∨ i = i1 := by
          have : i.val = 0 ∨ i.val = 1 := by omega
          rcases this with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases this with rfl | rfl
        · exact heq0.symm
        · exact heq1.symm
    have hall_w (i : Fin N) : blockTr W1 i = pi i := by
      have h := hrow_stat i; rw [hall_eq i] at h
      have hpos1 : 0 < 1 + t ^ 2 := by positivity
      nlinarith only [h, hpos1]
    have hrs_le1 : r + s ≤ 1 := by
      have hsum_rs : r + s = ∑ i : Fin N, ∑ j : Fin N,
          ((star (rU i) ⬝ᵥ piece W1 i j *ᵥ rU j).re + σ * (star (rV i) ⬝ᵥ piece W1 i j *ᵥ rV j).re) := by
        simp_rw [Finset.sum_add_distrib, hf_row, hg_row, ← Finset.mul_sum, hpi_sum, hqi_sum, mul_one]
      rw [hsum_rs]
      calc ∑ i : Fin N, ∑ j : Fin N, ((star (rU i) ⬝ᵥ piece W1 i j *ᵥ rU j).re +
              σ * (star (rV i) ⬝ᵥ piece W1 i j *ᵥ rV j).re)
          ≤ ∑ i : Fin N, ∑ j : Fin N, pi i * pi j := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have h := orth_coupling_bound (by omega : 0 < M) hW1_bp i j (hrow_orth i) (hrow_orth j) 1 σ
            rw [hall_w i, hall_w j, hvn_u i, hvn_u j, hvn_v i, hvn_v j, hall_eq i, hall_eq j,
              one_mul, abs_one, hσ_abs, one_mul, max_self, ← Real.sqrt_mul (hpi_nn i),
              Real.mul_self_sqrt (mul_nonneg (hpi_nn i) (hpi_nn j))] at h
            exact h
        _ = 1 := by
            rw [← Finset.sum_mul_sum, hpi_sum, one_mul]
    have hrs_gt : R < r + s := by
      dsimp only [R]; rw [hs_eq_tr]
      have h1 : 0 < t * (1 - t) := mul_pos ht_pos (sub_pos.mpr ht_lt1)
      nlinarith only [mul_pos hr_pos h1]
    linarith only [hR_gt, hrs_le1, hrs_gt]
  -- Order `{hi, lo} = {i0, i1}` so `pi hi > qi hi` and `qi lo > pi lo`!
  have hord_ex : ∃ hi lo : Fin N, (hi = i0 ∧ lo = i1 ∨ hi = i1 ∧ lo = i0) ∧
      qi hi < pi hi ∧ pi lo < qi lo := by
    have hsum_diff : (pi i0 - qi i0) + (pi i1 - qi i1) = 0 := by
      have hp := hsplit pi; have hq := hsplit qi
      have hS_eq : ∑ i ∈ S, qi i = M_mass := Finset.sum_congr rfl fun i hi => hrow_neu i (Finset.mem_filter.mp hi).2
      linarith [hpi_sum, hqi_sum]
    rcases lt_or_gt_of_ne hne_0 with hlt | hgt'
    · exact ⟨i1, i0, Or.inr ⟨rfl, rfl⟩, by linarith, hlt⟩
    · exact ⟨i0, i1, Or.inl ⟨rfl, rfl⟩, hgt', by linarith⟩
  obtain ⟨hi, lo, hpair_id, hhi_gt, hlo_gt⟩ := hord_ex
  have hsplit_hl (f : Fin N → ℝ) : ∑ i : Fin N, f i = f hi + f lo + ∑ i ∈ S, f i := by
    rcases hpair_id with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hsplit f
    · rw [hsplit f]; ring
  -- Introduce the exact `v13`/`v145` scalar variables `(h, q, x, y, u, b, v, z)`!
  let h : ℝ := pi hi
  let q : ℝ := qi lo
  have hh_pos : 0 < h := lt_of_le_of_lt (hqi_nn hi) hhi_gt
  have hq_pos : 0 < q := lt_of_le_of_lt (hpi_nn lo) hlo_gt
  let y : ℝ := Real.sqrt (qi hi / h)
  let x : ℝ := Real.sqrt (pi lo / q)
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy_sq : y ^ 2 = qi hi / h := Real.sq_sqrt (div_nonneg (hqi_nn hi) hh_pos.le)
  have hx_sq : x ^ 2 = pi lo / q := Real.sq_sqrt (div_nonneg (hpi_nn lo) hq_pos.le)
  have hqhi_eq : qi hi = h * y ^ 2 := by rw [hy_sq, mul_div_cancel₀ _ hh_pos.ne']
  have hplo_eq : pi lo = q * x ^ 2 := by rw [hx_sq, mul_div_cancel₀ _ hq_pos.ne']
  have hy_lt1 : y < 1 := by
    have : y ^ 2 < 1 := by rw [hy_sq, div_lt_one hh_pos]; exact hhi_gt
    nlinarith only [this, hy0]
  have hx_lt1 : x < 1 := by
    have : x ^ 2 < 1 := by rw [hx_sq, div_lt_one hq_pos]; exact hlo_gt
    nlinarith only [this, hx0]
  have h1_mass : h + q * x ^ 2 = 1 - M_mass := by
    have := hsplit_hl pi; rw [hpi_sum, hplo_eq] at this; dsimp only [h, M_mass] at *; linarith
  have h2_mass : h * y ^ 2 + q = 1 - M_mass := by
    have hS_eq : ∑ i ∈ S, qi i = M_mass := Finset.sum_congr rfl fun i hi => hrow_neu i (Finset.mem_filter.mp hi).2
    have := hsplit_hl qi; rw [hqi_sum, hqhi_eq, hS_eq] at this; dsimp only [q] at *; linarith
  let u : ℝ := 2 * y ^ 2 - 1
  let b : ℝ := Real.sqrt (1 + t ^ 2)
  let v : ℝ := Real.sqrt (1 + t ^ 2 * u)
  let z : ℝ := Real.sqrt (2 * t ^ 2 + (1 - t ^ 2) * x ^ 2)
  have hb2 : b ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hb1 : 1 ≤ b := by nlinarith only [Real.sqrt_nonneg (1 + t ^ 2), hb2, sq_nonneg t]
  have hv_arg_pos : 0 < 1 + t ^ 2 * u := by
    dsimp only [u]; nlinarith only [sq_nonneg t, sq_nonneg y, ht_pos, ht_lt1]
  have hv2 : v ^ 2 = 1 + t ^ 2 * u := Real.sq_sqrt hv_arg_pos.le
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hv_arg_pos
  have hz_arg_nn : 0 ≤ 2 * t ^ 2 + (1 - t ^ 2) * x ^ 2 := by
    have : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht_pos, ht_lt1]
    positivity
  have hz2 : z ^ 2 = 2 * t ^ 2 + (1 - t ^ 2) * x ^ 2 := Real.sq_sqrt hz_arg_nn
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hw_neu (j : Fin N) (hj : j ∈ S) : blockTr W1 j = pi j := by
    have h1 := hrow_stat j; rw [hrow_neu j (Finset.mem_filter.mp hj).2] at h1
    have hpos1 : 0 < 1 + t ^ 2 := by positivity
    nlinarith only [h1, hpos1]
  have hw_hi : blockTr W1 hi = h * v ^ 2 / b ^ 2 := by
    have h1 := hrow_stat hi
    rw [hqhi_eq, ← hb2] at h1
    have h2 : (1 - t ^ 2) * h + 2 * t ^ 2 * (h * y ^ 2) = h * v ^ 2 := by rw [hv2]; dsimp only [u]; ring
    rw [eq_div_iff (by positivity : b ^ 2 ≠ 0)]; linarith
  have hw_lo : blockTr W1 lo = q * z ^ 2 / b ^ 2 := by
    have h1 := hrow_stat lo
    rw [hplo_eq, ← hb2] at h1
    have h2 : (1 - t ^ 2) * (q * x ^ 2) + 2 * t ^ 2 * q = q * z ^ 2 := by rw [hz2]; ring
    rw [eq_div_iff (by positivity : b ^ 2 ≠ 0)]; linarith
  have hR_b2 : R = b ^ 2 * r := by rw [hb2]
  -- First eliminate `y = 0` using `f` alone!
  have hy_pos : 0 < y := by
    by_contra! hy0'
    have hyeq : y = 0 := le_antisymm hy0' hy0
    have hsum_f : r * h ≤ h ^ 2 * v ^ 2 / b ^ 2 + h * M_mass * v / b + h * q * x * v * z / b ^ 2 := by
      have hrf := (hf_row hi).symm
      rw [hsplit_hl] at hrf
      have hterm_hi : (star (rU hi) ⬝ᵥ piece W1 hi hi *ᵥ rU hi).re ≤ h ^ 2 * v ^ 2 / b ^ 2 := by
        have h1 := orth_coupling_bound (by omega : 0 < M) hW1_bp hi hi (hrow_orth hi) (hrow_orth hi) 1 0
        rw [hw_hi, hvn_u hi, one_mul, zero_mul, add_zero, abs_one, abs_zero, zero_mul, zero_mul,
          one_mul, max_eq_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
          Real.mul_self_sqrt hh_pos.le, Real.sqrt_mul_self (by positivity)] at h1
        exact h1.trans_eq (by ring)
      have hterm_lo : (star (rU hi) ⬝ᵥ piece W1 hi lo *ᵥ rU lo).re ≤ h * q * x * v * z / b ^ 2 := by
        have h1 := orth_coupling_bound (by omega : 0 < M) hW1_bp hi lo (hrow_orth hi) (hrow_orth lo) 1 0
        rw [hw_hi, hw_lo, hvn_u hi, hvn_u lo, hplo_eq, one_mul, zero_mul, add_zero, abs_one, abs_zero,
          zero_mul, zero_mul, one_mul, max_eq_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h1
        have hrhs : Real.sqrt (h * v ^ 2 / b ^ 2 * (q * z ^ 2 / b ^ 2)) * (Real.sqrt h * Real.sqrt (q * x ^ 2)) =
            h * q * x * v * z / b ^ 2 := by
          have hsq1 : Real.sqrt (h * v ^ 2 / b ^ 2 * (q * z ^ 2 / b ^ 2)) =
              Real.sqrt h * Real.sqrt q * (v * z / b ^ 2) := by
            rw [show h * v ^ 2 / b ^ 2 * (q * z ^ 2 / b ^ 2) = (h * q) * (v * z / b ^ 2) ^ 2 by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_mul hh_pos.le, Real.sqrt_sq (by positivity)]
          have hsq2 : Real.sqrt (q * x ^ 2) = Real.sqrt q * x := by
            rw [Real.sqrt_mul hq_pos.le, Real.sqrt_sq hx0]
          rw [hsq1, hsq2]
          have : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh_pos.le
          have : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq_pos.le
          calc Real.sqrt h * Real.sqrt q * (v * z / b ^ 2) * (Real.sqrt h * (Real.sqrt q * x))
              = (Real.sqrt h * Real.sqrt h) * (Real.sqrt q * Real.sqrt q) * (x * v * z / b ^ 2) := by ring
            _ = h * q * x * v * z / b ^ 2 := by rw [Real.mul_self_sqrt hh_pos.le, Real.mul_self_sqrt hq_pos.le]; ring
        linarith
      have hterm_S (j : Fin N) (hj : j ∈ S) :
          (star (rU hi) ⬝ᵥ piece W1 hi j *ᵥ rU j).re ≤ h * pi j * v / b := by
        have h1 := orth_coupling_bound (by omega : 0 < M) hW1_bp hi j (hrow_orth hi) (hrow_orth j) 1 0
        rw [hw_hi, hw_neu j hj, hvn_u hi, hvn_u j, one_mul, zero_mul, add_zero, abs_one, abs_zero,
          zero_mul, zero_mul, one_mul, max_eq_left (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h1
        have hrhs : Real.sqrt (h * v ^ 2 / b ^ 2 * pi j) * (Real.sqrt h * Real.sqrt (pi j)) =
            h * pi j * v / b := by
          rw [show h * v ^ 2 / b ^ 2 * pi j = (h * pi j) * (v / b) ^ 2 by ring,
            Real.sqrt_mul (mul_nonneg hh_pos.le (hpi_nn j)), Real.sqrt_mul hh_pos.le,
            Real.sqrt_sq (div_nonneg hv_pos.le (by linarith))]
          calc Real.sqrt h * Real.sqrt (pi j) * (v / b) * (Real.sqrt h * Real.sqrt (pi j))
              = (Real.sqrt h * Real.sqrt h) * (Real.sqrt (pi j) * Real.sqrt (pi j)) * (v / b) := by ring
            _ = h * pi j * v / b := by rw [Real.mul_self_sqrt hh_pos.le, Real.mul_self_sqrt (hpi_nn j)]; ring
        linarith
      have hsumS : ∑ j ∈ S, (star (rU hi) ⬝ᵥ piece W1 hi j *ᵥ rU j).re ≤ h * M_mass * v / b := by
        calc ∑ j ∈ S, (star (rU hi) ⬝ᵥ piece W1 hi j *ᵥ rU j).re
            ≤ ∑ j ∈ S, pi j * (h * v / b) := Finset.sum_le_sum fun j hj => (hterm_S j hj).trans_eq (by ring)
          _ = h * M_mass * v / b := by rw [← Finset.sum_mul]; ring
      linarith
    -- Multiply by `b² / h`: `R ≤ h v² + M_mass b v + q x v z ≤ b v`!
    have hR_le_bv : R ≤ b * v := by
      have h1 : b ^ 2 * (r * h) ≤ h * (h * v ^ 2 + M_mass * (b * v) + q * x * v * z) := by
        have hmul := mul_le_mul_of_nonneg_left hsum_f (by positivity : 0 ≤ b ^ 2)
        have hrew : b ^ 2 * (h ^ 2 * v ^ 2 / b ^ 2 + h * M_mass * v / b + h * q * x * v * z / b ^ 2) =
            h * (h * v ^ 2 + M_mass * (b * v) + q * x * v * z) := by field_simp [show b ≠ 0 by linarith]
        linarith
      have hR_le : R ≤ h * v ^ 2 + M_mass * (b * v) + q * x * v * z := by
        rw [hR_b2]; nlinarith only [hh_pos, h1]
      have hhe : h * v ^ 2 + q * z ^ 2 = (1 - M_mass) * b ^ 2 := by
        rw [hv2, hz2, hb2]; dsimp only [u]
        linear_combination (1 - t ^ 2) * h1_mass + (2 * t ^ 2) * h2_mass
      have hcs : h * v + q * x * z ≤ (1 - M_mass) * b := by
        apply le_of_mul_le_mul_left _ (by linarith only [hb1] : 0 < b)
        have h1m : b ^ 2 * (h + q * x ^ 2) = b ^ 2 * (1 - M_mass) := by rw [h1_mass]
        nlinarith only [mul_nonneg hh_pos.le (sq_nonneg (v - b)),
          mul_nonneg hq_pos.le (sq_nonneg (z - b * x)), hhe, h1m]
      nlinarith only [hR_le, hcs, hv_pos]
    have hbv2 : (b * v) ^ 2 = 1 - t ^ 4 := by
      rw [mul_pow, hb2, hv2]; dsimp only [u]; rw [hyeq]; ring
    have hbv_lt1 : b * v < 1 := by
      have hbv_pos : 0 < b * v := mul_pos (by linarith only [hb1]) hv_pos
      nlinarith only [hbv2, pow_pos ht_pos 4, hbv_pos]
    linarith only [hR_gt, hR_le_bv, hbv_lt1]
  -- Now `0 < y < 1`! Derive the two main guards `E > 0` (`λ = x`) and `D > 0` (`λ = 1`)!
  have hguard (lam_c : ℝ) (hlam_x : x ≤ lam_c) (hlam_1 : lam_c ≤ 1) :
      1 + lam_c * (t * y) < h * v ^ 2 + M_mass * (b * v) + lam_c * (q * v * z) := by
    have hlam_nn : 0 ≤ lam_c := hx0.trans hlam_x
    have hrow_comb : r * h * (1 + t * lam_c * y) =
        ∑ j : Fin N, ((star (rU hi) ⬝ᵥ piece W1 hi j *ᵥ rU j).re +
          (lam_c / y) * σ * (star (rV hi) ⬝ᵥ piece W1 hi j *ᵥ rV j).re) := by
      rw [Finset.sum_add_distrib]
      simp_rw [mul_assoc (lam_c / y)]
      rw [← Finset.mul_sum, hf_row, hg_row, hs_eq_tr, hqhi_eq]
      dsimp only [h]; field_simp [hy_pos.ne']
    have hterm_hi : (star (rU hi) ⬝ᵥ piece W1 hi hi *ᵥ rU hi).re +
        (lam_c / y) * σ * (star (rV hi) ⬝ᵥ piece W1 hi hi *ᵥ rV hi).re ≤ h ^ 2 * v ^ 2 / b ^ 2 := by
      have h1 := orth_coupling_bound (by omega : 0 < M) hW1_bp hi hi (hrow_orth hi) (hrow_orth hi) 1 ((lam_c / y) * σ)
      rw [hw_hi, hvn_u hi, hvn_v hi, hqhi_eq, one_mul, abs_one, abs_mul, hσ_abs, mul_one,
        abs_of_nonneg (div_nonneg hlam_nn hy_pos.le), one_mul] at h1
      have hrt : Real.sqrt (h * y ^ 2) = Real.sqrt h * y := by
        rw [Real.sqrt_mul hh_pos.le, Real.sqrt_sq hy0]
      rw [hrt] at h1
      have hmax : max (Real.sqrt h * Real.sqrt h) (lam_c / y * (Real.sqrt h * y) * (Real.sqrt h * y)) = h := by
        rw [Real.mul_self_sqrt hh_pos.le,
          show lam_c / y * (Real.sqrt h * y) * (Real.sqrt h * y) = (Real.sqrt h * Real.sqrt h) * (lam_c * y) by
            field_simp [hy_pos.ne'],
          Real.mul_self_sqrt hh_pos.le]
        exact max_eq_left (by
          have hly : lam_c * y ≤ 1 := by nlinarith only [hlam_nn, hlam_1, hy0, hy_lt1]
          nlinarith only [hh_pos, hly])
      rw [hmax, Real.sqrt_mul_self (by positivity)] at h1
      exact h1.trans_eq (by ring)
    have hterm_lo : (star (rU hi) ⬝ᵥ piece W1 hi lo *ᵥ rU lo).re +
        (lam_c / y) * σ * (star (rV hi) ⬝ᵥ piece W1 hi lo *ᵥ rV lo).re ≤ lam_c * (h * q * v * z / b ^ 2) := by
      have h1 := orth_coupling_bound (by omega : 0 < M) hW1_bp hi lo (hrow_orth hi) (hrow_orth lo) 1 ((lam_c / y) * σ)
      rw [hw_hi, hw_lo, hvn_u hi, hvn_u lo, hvn_v hi, hvn_v lo, hplo_eq, hqhi_eq, one_mul, abs_one,
        abs_mul, hσ_abs, mul_one, abs_of_nonneg (div_nonneg hlam_nn hy_pos.le), one_mul] at h1
      have hrt1 : Real.sqrt (h * y ^ 2) = Real.sqrt h * y := by
        rw [Real.sqrt_mul hh_pos.le, Real.sqrt_sq hy0]
      have hrt2 : Real.sqrt (q * x ^ 2) = Real.sqrt q * x := by
        rw [Real.sqrt_mul hq_pos.le, Real.sqrt_sq hx0]
      rw [hrt1, hrt2] at h1
      have hmax : max (Real.sqrt h * (Real.sqrt q * x)) (lam_c / y * (Real.sqrt h * y) * Real.sqrt q) =
          lam_c * (Real.sqrt h * Real.sqrt q) := by
        rw [show lam_c / y * (Real.sqrt h * y) * Real.sqrt q = lam_c * (Real.sqrt h * Real.sqrt q) by
          field_simp [hy_pos.ne']]
        exact max_eq_right (by nlinarith only [hlam_x, mul_nonneg (Real.sqrt_nonneg h) (Real.sqrt_nonneg q)])
      rw [hmax] at h1
      have hsq : Real.sqrt (h * v ^ 2 / b ^ 2 * (q * z ^ 2 / b ^ 2)) * (lam_c * (Real.sqrt h * Real.sqrt q)) =
          lam_c * (h * q * v * z / b ^ 2) := by
        rw [show h * v ^ 2 / b ^ 2 * (q * z ^ 2 / b ^ 2) = (h * q) * (v * z / b ^ 2) ^ 2 by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul hh_pos.le, Real.sqrt_sq (by positivity)]
        calc Real.sqrt h * Real.sqrt q * (v * z / b ^ 2) * (lam_c * (Real.sqrt h * Real.sqrt q))
            = lam_c * ((Real.sqrt h * Real.sqrt h) * (Real.sqrt q * Real.sqrt q) * (v * z / b ^ 2)) := by ring
          _ = lam_c * (h * q * v * z / b ^ 2) := by
              rw [Real.mul_self_sqrt hh_pos.le, Real.mul_self_sqrt hq_pos.le]; ring
      linarith
    have hterm_S (j : Fin N) (hj : j ∈ S) :
        (star (rU hi) ⬝ᵥ piece W1 hi j *ᵥ rU j).re +
        (lam_c / y) * σ * (star (rV hi) ⬝ᵥ piece W1 hi j *ᵥ rV j).re ≤ h * pi j * v / b := by
      have h1 := orth_coupling_bound (by omega : 0 < M) hW1_bp hi j (hrow_orth hi) (hrow_orth j) 1 ((lam_c / y) * σ)
      rw [hw_hi, hw_neu j hj, hvn_u hi, hvn_u j, hvn_v hi, hvn_v j, hqhi_eq,
        hrow_neu j (Finset.mem_filter.mp hj).2, one_mul, abs_one, abs_mul, hσ_abs, mul_one,
        abs_of_nonneg (div_nonneg hlam_nn hy_pos.le), one_mul] at h1
      have hrt1 : Real.sqrt (h * y ^ 2) = Real.sqrt h * y := by
        rw [Real.sqrt_mul hh_pos.le, Real.sqrt_sq hy0]
      rw [hrt1] at h1
      have hmax : max (Real.sqrt h * Real.sqrt (pi j)) (lam_c / y * (Real.sqrt h * y) * Real.sqrt (pi j)) =
          Real.sqrt h * Real.sqrt (pi j) := by
        rw [show lam_c / y * (Real.sqrt h * y) * Real.sqrt (pi j) = lam_c * (Real.sqrt h * Real.sqrt (pi j)) by
          field_simp [hy_pos.ne']]
        exact max_eq_left (by nlinarith only [hlam_1, mul_nonneg (Real.sqrt_nonneg h) (Real.sqrt_nonneg (pi j))])
      rw [hmax] at h1
      have hsq : Real.sqrt (h * v ^ 2 / b ^ 2 * pi j) * (Real.sqrt h * Real.sqrt (pi j)) = h * pi j * v / b := by
        rw [show h * v ^ 2 / b ^ 2 * pi j = (h * pi j) * (v / b) ^ 2 by ring,
          Real.sqrt_mul (mul_nonneg hh_pos.le (hpi_nn j)), Real.sqrt_mul hh_pos.le,
          Real.sqrt_sq (div_nonneg hv_pos.le (by linarith))]
        calc Real.sqrt h * Real.sqrt (pi j) * (v / b) * (Real.sqrt h * Real.sqrt (pi j))
            = (Real.sqrt h * Real.sqrt h) * (Real.sqrt (pi j) * Real.sqrt (pi j)) * (v / b) := by ring
          _ = h * pi j * v / b := by rw [Real.mul_self_sqrt hh_pos.le, Real.mul_self_sqrt (hpi_nn j)]; ring
      linarith
    have hsum_bound : r * h * (1 + t * lam_c * y) ≤
        h ^ 2 * v ^ 2 / b ^ 2 + h * M_mass * v / b + lam_c * (h * q * v * z / b ^ 2) := by
      rw [hrow_comb, hsplit_hl]
      have hsumS : ∑ j ∈ S, ((star (rU hi) ⬝ᵥ piece W1 hi j *ᵥ rU j).re +
          (lam_c / y) * σ * (star (rV hi) ⬝ᵥ piece W1 hi j *ᵥ rV j).re) ≤ h * M_mass * v / b := by
        calc _ ≤ ∑ j ∈ S, pi j * (h * v / b) := Finset.sum_le_sum fun j hj => (hterm_S j hj).trans_eq (by ring)
          _ = h * M_mass * v / b := by rw [← Finset.sum_mul]; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_bound (by positivity : 0 ≤ b ^ 2)
    have hrew : b ^ 2 * (h ^ 2 * v ^ 2 / b ^ 2 + h * M_mass * v / b + lam_c * (h * q * v * z / b ^ 2)) =
        h * (h * v ^ 2 + M_mass * (b * v) + lam_c * (q * v * z)) := by field_simp [show b ≠ 0 by linarith]
    have hR_le : R * (1 + lam_c * (t * y)) ≤ h * v ^ 2 + M_mass * (b * v) + lam_c * (q * v * z) := by
      rw [hR_b2]; nlinarith only [hh_pos, hmul, hrew]
    have hpos_fac : 0 < 1 + lam_c * (t * y) := by positivity
    nlinarith only [hR_gt, hR_le, hpos_fac]
  have hE : 1 + x * (t * y) < h * v ^ 2 + M_mass * (b * v) + x * (q * v * z) := hguard x le_rfl hx_lt1.le
  have hD : 1 + t * y < h * v ^ 2 + M_mass * (b * v) + q * v * z := by
    simpa [one_mul] using hguard 1 hx_lt1.le le_rfl
  -- Branch cleanly on `σ = -1` (`TwoEnds.rows`!) vs `σ = 1` (`signed_arc_pos_contradiction`)
  rcases hCase with ⟨_hσ1, htM1⟩ | ⟨hσm1, _⟩
  · exact signed_arc_pos_contradiction t x y u b v z h q M_mass
      ht_pos (by rwa [← htM1]) ht_lt1 hx0 hx_lt1 hy0 hy_pos hy_lt1 hb1 hv_pos hz0 hh_pos hq_pos
      (Finset.sum_nonneg fun i _ => hpi_nn i) rfl hv2 hb2 hz2 h1_mass h2_mass hE hD
  · -- `σ = -1, t < 1` (`PROOF_v13 §§3–4`): derive third guard `H > 0` and call `TwoEnds.rows`!
    have hH : t * y < M_mass * (b * v) + q * v * z := by
      have hg_hi_le0 : σ * (star (rV hi) ⬝ᵥ piece W1 hi hi *ᵥ rV hi).re ≤ 0 := by
        rw [hσm1]
        have hnn : 0 ≤ (star (rV hi) ⬝ᵥ piece W1 hi hi *ᵥ rV hi).re :=
          (Complex.nonneg_iff.mp ((piece_pos hW1_bp hi).dotProduct_mulVec_nonneg (rV hi))).1
        linarith
      have hterm_lo : σ * (star (rV hi) ⬝ᵥ piece W1 hi lo *ᵥ rV lo).re ≤ h * y * q * v * z / b ^ 2 := by
        have h1 := orth_coupling_bound (by omega : 0 < M) hW1_bp hi lo (hrow_orth hi) (hrow_orth lo) 0 σ
        rw [hw_hi, hw_lo, hvn_v hi, hvn_v lo, hqhi_eq, zero_mul, zero_add, abs_zero, zero_mul, zero_mul,
          hσ_abs, one_mul, max_eq_right (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h1
        have hrt : Real.sqrt (h * y ^ 2) = Real.sqrt h * y := by
          rw [Real.sqrt_mul hh_pos.le, Real.sqrt_sq hy0]
        rw [hrt] at h1
        have hsq : Real.sqrt (h * v ^ 2 / b ^ 2 * (q * z ^ 2 / b ^ 2)) * (Real.sqrt h * y * Real.sqrt q) =
            h * y * q * v * z / b ^ 2 := by
          rw [show h * v ^ 2 / b ^ 2 * (q * z ^ 2 / b ^ 2) = (h * q) * (v * z / b ^ 2) ^ 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_mul hh_pos.le, Real.sqrt_sq (by positivity)]
          calc Real.sqrt h * Real.sqrt q * (v * z / b ^ 2) * (Real.sqrt h * y * Real.sqrt q)
              = (Real.sqrt h * Real.sqrt h) * (Real.sqrt q * Real.sqrt q) * (y * v * z / b ^ 2) := by ring
            _ = h * y * q * v * z / b ^ 2 := by
                rw [Real.mul_self_sqrt hh_pos.le, Real.mul_self_sqrt hq_pos.le]; ring
        linarith
      have hterm_S (j : Fin N) (hj : j ∈ S) :
          σ * (star (rV hi) ⬝ᵥ piece W1 hi j *ᵥ rV j).re ≤ h * y * pi j * v / b := by
        have h1 := orth_coupling_bound (by omega : 0 < M) hW1_bp hi j (hrow_orth hi) (hrow_orth j) 0 σ
        rw [hw_hi, hw_neu j hj, hvn_v hi, hvn_v j, hqhi_eq, hrow_neu j (Finset.mem_filter.mp hj).2,
          zero_mul, zero_add, abs_zero, zero_mul, zero_mul, hσ_abs, one_mul,
          max_eq_right (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h1
        have hrt : Real.sqrt (h * y ^ 2) = Real.sqrt h * y := by
          rw [Real.sqrt_mul hh_pos.le, Real.sqrt_sq hy0]
        rw [hrt] at h1
        have hsq : Real.sqrt (h * v ^ 2 / b ^ 2 * pi j) * (Real.sqrt h * y * Real.sqrt (pi j)) =
            h * y * pi j * v / b := by
          rw [show h * v ^ 2 / b ^ 2 * pi j = (h * pi j) * (v / b) ^ 2 by ring,
            Real.sqrt_mul (mul_nonneg hh_pos.le (hpi_nn j)), Real.sqrt_mul hh_pos.le,
            Real.sqrt_sq (div_nonneg hv_pos.le (by linarith))]
          calc Real.sqrt h * Real.sqrt (pi j) * (v / b) * (Real.sqrt h * y * Real.sqrt (pi j))
              = (Real.sqrt h * Real.sqrt h) * (Real.sqrt (pi j) * Real.sqrt (pi j)) * (y * v / b) := by ring
            _ = h * y * pi j * v / b := by
                rw [Real.mul_self_sqrt hh_pos.le, Real.mul_self_sqrt (hpi_nn j)]; ring
        linarith
      have hsum_g : s * (h * y ^ 2) ≤ h * y * M_mass * v / b + h * y * q * v * z / b ^ 2 := by
        have hrg := (hg_row hi).symm
        rw [hqhi_eq, hsplit_hl] at hrg
        have hsumS : ∑ j ∈ S, σ * (star (rV hi) ⬝ᵥ piece W1 hi j *ᵥ rV j).re ≤ h * y * M_mass * v / b := by
          calc _ ≤ ∑ j ∈ S, pi j * (h * y * v / b) := Finset.sum_le_sum fun j hj => (hterm_S j hj).trans_eq (by ring)
            _ = h * y * M_mass * v / b := by rw [← Finset.sum_mul]; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_g (by positivity : 0 ≤ b ^ 2)
      have hrew : b ^ 2 * (h * y * M_mass * v / b + h * y * q * v * z / b ^ 2) =
          (h * y) * (M_mass * (b * v) + q * v * z) := by field_simp [show b ≠ 0 by linarith]
      have hR_le : R * (t * y) ≤ M_mass * (b * v) + q * v * z := by
        rw [hR_b2]; rw [hs_eq_tr] at hmul
        have hhy : 0 < h * y := mul_pos hh_pos hy_pos
        nlinarith only [hmul, hrew, hhy]
      nlinarith only [hR_gt, hR_le, mul_pos ht_pos hy_pos]
    exact TwoEnds.rows t x y u b v z h q M_mass ht_pos ht_lt1 hx0 hx_lt1 hy0 hy_lt1
      hb1 hv_pos hz0 hh_pos hq_pos rfl hv2 hb2 hz2 h1_mass h2_mass hE hD hH

/-- Universal positive-sign arc bound (`PROOF_v145 §1–2`): for all `2 ≤ N`, `2 ≤ M`,
every unit-trace BP `W`, orthonormal `u, v`, and `t ∈ [0, √2 - 1]`:
`(1 - t²) Re ⟨u, W u⟩ + 2 t Re ⟨v, W v⟩ ≤ 1`. -/
theorem bp_arc_bound_all_dims {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    {W : State N M} (hW : IsProductPositive W) (hWtr : W.trace.re = 1)
    {u v : Fin N × Fin M → ℂ}
    (hu : (star u ⬝ᵥ u).re = 1) (hv : (star v ⬝ᵥ v).re = 1) (huv : star u ⬝ᵥ v = 0)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.sqrt 2 - 1) :
    (1 - t ^ 2) * (star u ⬝ᵥ W *ᵥ u).re + 2 * t * (star v ⬝ᵥ W *ᵥ v).re ≤ 1 := by
  simpa [mul_one] using bp_signed_arc_bound hN hM 1 (Real.sqrt 2 - 1) (Or.inl ⟨rfl, rfl⟩)
    hW hWtr hu hv huv ht0 ht1

/-- Universal negative-sign arc bound (`PROOF_v13 §§2–4`): for all `2 ≤ N`, `2 ≤ M`,
every unit-trace BP `W`, orthonormal `u, v`, and `t ∈ [0, 1]`:
`(1 - t²) Re ⟨u, W u⟩ - 2 t Re ⟨v, W v⟩ ≤ 1`. -/
theorem bp_max_min_arc_bound {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    {W : State N M} (hW : IsProductPositive W) (hWtr : W.trace.re = 1)
    {u v : Fin N × Fin M → ℂ}
    (hu : (star u ⬝ᵥ u).re = 1) (hv : (star v ⬝ᵥ v).re = 1) (huv : star u ⬝ᵥ v = 0)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t ^ 2) * (star u ⬝ᵥ W *ᵥ u).re - 2 * t * (star v ⬝ᵥ W *ᵥ v).re ≤ 1 := by
  have h := bp_signed_arc_bound hN hM (-1) 1 (Or.inr ⟨rfl, rfl⟩) hW hWtr hu hv huv ht0 ht1
  linarith

/-! ## Section 3: Universal `r² + α² ≤ r` Spectral Bound (`PROOF_v13 §5`, used by T5) -/

/-- For every unit-trace BP `W` on `ℂ^N ⊗ ℂ^M` (`2 ≤ N, 2 ≤ M`) with maximal eigenvalue `r`
and minimal eigenvalue `≤ -α` (`α ≥ 0`, eigenvector `z`), we have `r² + α² ≤ r`. -/
theorem bp_max_min_sq_bound {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    {W : State N M} (hW : IsProductPositive W) (hWtr : W.trace.re = 1)
    {r α : ℝ} (hr_max : ∀ u : Fin N × Fin M → ℂ, (star u ⬝ᵥ u).re = 1 → (star u ⬝ᵥ W *ᵥ u).re ≤ r)
    (hr_att : ∃ u : Fin N × Fin M → ℂ, (star u ⬝ᵥ u).re = 1 ∧ W *ᵥ u = (r : ℂ) • u)
    (hα0 : 0 ≤ α)
    {z : Fin N × Fin M → ℂ} (hz : (star z ⬝ᵥ z).re = 1) (hWz : W *ᵥ z = (-(α : ℂ)) • z) :
    r ^ 2 + α ^ 2 ≤ r := by
  obtain ⟨u, hu, hWu⟩ := hr_att
  have hr_le1 : r ≤ 1 := by
    have h1 := bp_rayleigh_le_one hW hWtr hu
    rw [hWu, dotProduct_smul, smul_eq_mul, dot_self_eq_re u, hu, Complex.ofReal_one, mul_one,
      Complex.ofReal_re] at h1
    exact h1
  have hr_nn : 0 ≤ r := by
    have h1 : (1 : ℝ) / ((N : ℝ) * M) ≤ r := by
      have hcard : (Fintype.card (Fin N × Fin M) : ℝ) = (N : ℝ) * M := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
      have hsum : ∑ p : Fin N × Fin M, (W p p).re ≤ (N : ℝ) * M * r := by
        have hdiag (p : Fin N × Fin M) : (W p p).re ≤ r := by
          have he : (star (Pi.single p (1 : ℂ)) ⬝ᵥ Pi.single p (1 : ℂ)).re = 1 := by
            simp [dotProduct, Pi.single_apply]
          have h := hr_max (Pi.single p 1) he
          simpa [dotProduct, mulVec, Pi.single_apply] using h
        calc ∑ p : Fin N × Fin M, (W p p).re ≤ ∑ _ : Fin N × Fin M, r := Finset.sum_le_sum fun p _ => hdiag p
          _ = (N : ℝ) * M * r := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      have htr : ∑ p : Fin N × Fin M, (W p p).re = 1 := by
        simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using hWtr
      have hNM_pos : (0 : ℝ) < (N : ℝ) * M := by positivity
      rw [div_le_iff₀ hNM_pos]; linarith
    have hNM_pos : (0 : ℝ) < (N : ℝ) * M := by positivity
    exact (div_nonneg zero_le_one hNM_pos.le).trans h1
  rcases hα0.eq_or_lt with rfl | hα_pos
  · nlinarith
  have hr_pos : 0 < r := by
    by_contra! hr0
    have hreq : r = 0 := le_antisymm hr0 hr_nn
    have hsum : ∑ p : Fin N × Fin M, (W p p).re ≤ 0 := by
      refine Finset.sum_nonpos fun p _ => ?_
      have he : (star (Pi.single p (1 : ℂ)) ⬝ᵥ Pi.single p (1 : ℂ)).re = 1 := by
        simp [dotProduct, Pi.single_apply]
      have h := hr_max (Pi.single p 1) he
      rw [hreq] at h; simpa [dotProduct, mulVec, Pi.single_apply] using h
    have htr : ∑ p : Fin N × Fin M, (W p p).re = 1 := by
      simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using hWtr
    linarith
  have huz : star u ⬝ᵥ z = 0 := by
    have h1 : star u ⬝ᵥ W *ᵥ z = (-(α : ℂ)) * (star u ⬝ᵥ z) := by
      rw [hWz, dotProduct_smul, smul_eq_mul]
    have h2 : star u ⬝ᵥ W *ᵥ z = (r : ℂ) * (star u ⬝ᵥ z) := by
      have hsym : star u ⬝ᵥ W *ᵥ z = star (W *ᵥ u) ⬝ᵥ z := by
        rw [star_mulVec, hW.1.eq, ← dotProduct_mulVec]
      rw [hsym, hWu, star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    have h3 : ((r + α : ℝ) : ℂ) * (star u ⬝ᵥ z) = 0 := by
      push_cast; linear_combination h2.symm.trans h1
    have hne : ((r + α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 0 < r + α by linarith).ne'
    exact (mul_eq_zero.mp h3).resolve_left hne
  by_cases hαr : α ≤ r
  · have h := bp_max_min_arc_bound hN hM hW hWtr hu hz huz
      (div_nonneg hα0 hr_pos.le) ((div_le_one hr_pos).mpr hαr)
    have hRu : (star u ⬝ᵥ W *ᵥ u).re = r := by
      rw [hWu, dotProduct_smul, smul_eq_mul, dot_self_eq_re u, hu, Complex.ofReal_one, mul_one, Complex.ofReal_re]
    have hRz : (star z ⬝ᵥ W *ᵥ z).re = -α := by
      rw [hWz, dotProduct_smul, smul_eq_mul, dot_self_eq_re z, hz, Complex.ofReal_one, mul_one,
        Complex.neg_re, Complex.ofReal_re]
    rw [hRu, hRz] at h
    have hmul := mul_le_mul_of_nonneg_left h hr_pos.le
    have hid : r * ((1 - (α / r) ^ 2) * r - 2 * (α / r) * -α) = r ^ 2 + α ^ 2 := by
      field_simp [hr_pos.ne']; ring
    linarith
  · push Not at hαr
    obtain ⟨w, a0, b0, hw0, _hw1, ha0, hb0, hov, _hhalf, hneg_le_w⟩ :=
      bp_neg_eig_schmidt_bound (by omega : 1 ≤ N) (by omega : 1 ≤ M) hW hWtr hz
    have hα_le_w : α ≤ w := by
      have hRz : (star z ⬝ᵥ W *ᵥ z).re = -α := by
        rw [hWz, dotProduct_smul, smul_eq_mul, dot_self_eq_re z, hz, Complex.ofReal_one, mul_one,
          Complex.neg_re, Complex.ofReal_re]
      linarith
    -- Show `(r + α) * w ≤ r` by testing `W ≤ r I - (r + α) |z⟩⟨z|` on `x = a0 ⊗ b0`!
    let x := GurvitsBarnum.kroneckerVec a0 b0
    have hx_n : (star x ⬝ᵥ x).re = 1 := by
      have h1 : star x ⬝ᵥ x = (star a0 ⬝ᵥ a0) * (star b0 ⬝ᵥ b0) := by
        simp only [x, GurvitsBarnum.kroneckerVec, dotProduct, Fintype.sum_prod_type, Pi.star_apply,
          star_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [h1, dot_self_eq_re a0, dot_self_eq_re b0, ha0, hb0, Complex.ofReal_one, mul_one, Complex.one_re]
    have hprod_bound : (r + α) * w ≤ r := by
      let c : ℂ := star z ⬝ᵥ x
      let y : Fin N × Fin M → ℂ := x - c • z
      have hzz : star z ⬝ᵥ z = 1 := by rw [dot_self_eq_re, hz, Complex.ofReal_one]
      have hzy : star z ⬝ᵥ y = 0 := by
        dsimp only [y]; rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hzz, mul_one, sub_self]
      have hyz : star y ⬝ᵥ z = 0 := by rw [dot_conj_symm_gen, hzy, star_zero]
      have hcnorm : ‖c‖ ^ 2 = w := by
        rw [← hov, show star x ⬝ᵥ z = star c from dot_conj_symm_gen z x, norm_star]
      have hy_n : (star y ⬝ᵥ y).re = 1 - w := by
        have h1 : star y ⬝ᵥ y = star x ⬝ᵥ x - star c * c := by
          have hxz : star x ⬝ᵥ z = star c := dot_conj_symm_gen z x
          have hzx : star z ⬝ᵥ x = c := rfl
          dsimp only [y]
          simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
            dotProduct_smul, smul_eq_mul, hzz, hxz, hzx]
          ring
        have hre := congrArg Complex.re h1
        rw [Complex.sub_re, hx_n, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re, hcnorm] at hre
        exact hre
      have hxW_eq : (star x ⬝ᵥ W *ᵥ x).re = (star y ⬝ᵥ W *ᵥ y).re - α * w := by
        have hx_split : x = y + c • z := by dsimp only [y]; abel
        have h1 : star x ⬝ᵥ W *ᵥ x = star y ⬝ᵥ W *ᵥ y + (-(α : ℂ)) * (star c * c) := by
          have hWyz : star z ⬝ᵥ W *ᵥ y = 0 := by
            have hsym : star z ⬝ᵥ W *ᵥ y = star (W *ᵥ z) ⬝ᵥ y := by
              rw [star_mulVec, hW.1.eq, ← dotProduct_mulVec]
            rw [hsym, hWz, star_smul, smul_dotProduct, hzy, smul_zero]
          conv_lhs => rw [hx_split]
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hWz, star_add, star_smul, add_dotProduct,
            dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hzz, hyz, hWyz]
          ring
        have hre := congrArg Complex.re h1
        rw [Complex.add_re, show (-(α : ℂ)) * (star c * c) =
          ((-α * w : ℝ) : ℂ) by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hcnorm]; push_cast; ring,
          Complex.ofReal_re] at hre
        linarith
      have hyW_le : (star y ⬝ᵥ W *ᵥ y).re ≤ r * (1 - w) := by
        by_cases hy0 : (star y ⬝ᵥ y).re = 0
        · have hy_vec : y = 0 := by
            rw [norm_sq_eq_dot_re] at hy0
            funext p
            have hp := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => sq_nonneg ‖y q‖).mp hy0 p (mem_univ p)
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
          rw [hy_vec, mulVec_zero, dotProduct_zero, Complex.zero_re]; nlinarith [hy_n, hy0]
        · have hy_pos : 0 < (star y ⬝ᵥ y).re := lt_of_le_of_ne (norm_sq_re_nonneg y) (Ne.symm hy0)
          let y1 := (((Real.sqrt (1 - w))⁻¹ : ℝ) : ℂ) • y
          have h1mw_pos : 0 < 1 - w := by linarith
          have hy1_n : (star y1 ⬝ᵥ y1).re = 1 := by
            dsimp only [y1]
            rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
              Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
              Real.mul_self_sqrt h1mw_pos.le, Complex.re_ofReal_mul, hy_n, inv_mul_cancel₀ h1mw_pos.ne']
          have hle := hr_max y1 hy1_n
          dsimp only [y1] at hle
          rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
            Real.mul_self_sqrt h1mw_pos.le, Complex.re_ofReal_mul] at hle
          have := mul_le_mul_of_nonneg_left hle h1mw_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ h1mw_pos.ne', one_mul] at this
          linarith
      have hxW_nn : 0 ≤ (star x ⬝ᵥ W *ᵥ x).re := hW.2 a0 b0
      linarith
    have hbey := TwoEnds.beyond α r w hα_le_w hprod_bound hαr.le hr_nn
    linarith

/-! ## Section 4: Flagship Theorem 3 (`PROOF_v148` + `PROOF_v145`) — Universal Two-Dip Absolute Separability -/

/-- **Flagship Theorem 3 (`PROOF_v148` + `PROOF_v145`):**
For all `2 ≤ N`, `2 ≤ M`, every APPT diagonal density matrix with `NM - 2` equal top weights `u > 0`
and two dips `0 ≤ w₁, w₂ ≤ u` is absolutely separable. -/
theorem two_dip_appt_as_all_dims_proof
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (u : ℝ) (hu : 0 < u)
    (w : Fin N × Fin M → ℝ)
    (hw : ∃ (i₁ i₂ : Fin N × Fin M), i₁ ≠ i₂ ∧
      0 ≤ w i₁ ∧ w i₁ ≤ u ∧ 0 ≤ w i₂ ∧ w i₂ ≤ u ∧
      ∀ i : Fin N × Fin M, i ≠ i₁ → i ≠ i₂ → w i = u)
    (hAPPT : IsAbsolutelyPPT
      (((∑ i : Fin N × Fin M, w i : ℝ)⁻¹ : ℂ) •
        Matrix.diagonal (fun i : Fin N × Fin M => (w i : ℂ)))) :
    IsAbsolutelySeparable
      (((∑ i : Fin N × Fin M, w i : ℝ)⁻¹ : ℂ) •
        Matrix.diagonal (fun i : Fin N × Fin M => (w i : ℂ))) := by
  let : NeZero N := ⟨by omega⟩
  let : NeZero M := ⟨by omega⟩
  -- Extract ordered dips `w j₁ ≤ w j₂ ≤ u`:
  obtain ⟨j₁, j₂, hjne, hj1_0, hj1_u, hj2_0, hj2_u, hj12, hother⟩ :
      ∃ j₁ j₂ : Fin N × Fin M, j₁ ≠ j₂ ∧ 0 ≤ w j₁ ∧ w j₁ ≤ u ∧ 0 ≤ w j₂ ∧ w j₂ ≤ u ∧
        w j₁ ≤ w j₂ ∧ ∀ i : Fin N × Fin M, i ≠ j₁ → i ≠ j₂ → w i = u := by
    obtain ⟨i₁, i₂, hne, h10, h1u, h20, h2u, hoth⟩ := hw
    rcases le_total (w i₁) (w i₂) with hle | hle
    · exact ⟨i₁, i₂, hne, h10, h1u, h20, h2u, hle, hoth⟩
    · exact ⟨i₂, i₁, hne.symm, h20, h2u, h10, h1u, hle, fun i h1 h2 => hoth i h2 h1⟩
  have hw_nn (i : Fin N × Fin M) : 0 ≤ w i := by
    by_cases h1 : i = j₁
    · subst h1; exact hj1_0
    · by_cases h2 : i = j₂
      · subst h2; exact hj2_0
      · rw [hother i h1 h2]; exact hu.le
  -- Compute trace sum `Sw = ∑ i, w i > 0` (at least 2 indices equal `u > 0` since `N M ≥ 4`):
  let Sw : ℝ := ∑ i : Fin N × Fin M, w i
  have hSw_pos : 0 < Sw := by
    have hcard : 4 ≤ Fintype.card (Fin N × Fin M) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith
    have hne_rem : (Finset.univ \ ({j₁, j₂} : Finset (Fin N × Fin M))).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_pair hjne]; omega
    obtain ⟨k0, hk0⟩ := hne_rem
    have hk0_ne1 : k0 ≠ j₁ := by simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hk0; exact hk0.2.1
    have hk0_ne2 : k0 ≠ j₂ := by simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hk0; exact hk0.2.2
    have hle : w k0 ≤ Sw := Finset.single_le_sum (fun i _ => hw_nn i) (mem_univ k0)
    rw [hother k0 hk0_ne1 hk0_ne2] at hle; linarith
  let ρ : State N M := ((Sw⁻¹ : ℝ) : ℂ) • Matrix.diagonal (fun i : Fin N × Fin M => (w i : ℂ))
  have hρ_eq : (((∑ i : Fin N × Fin M, w i : ℝ)⁻¹ : ℂ) •
      Matrix.diagonal (fun i : Fin N × Fin M => (w i : ℂ))) = ρ := by
    simp only [ρ, Sw, Complex.ofReal_inv]
  rw [hρ_eq] at hAPPT ⊢
  have hρ_dm : IsDensityMatrix ρ := by
    constructor
    · refine (posSemidef_diagonal_iff.mpr fun i => ?_).smul (show (0 : ℂ) ≤ ((Sw⁻¹ : ℝ) : ℂ) by
        exact_mod_cast (inv_pos.mpr hSw_pos).le)
      exact_mod_cast hw_nn i
    · dsimp only [ρ]
      rw [trace_smul, trace_diagonal, smul_eq_mul, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hSw_pos.ne', Complex.ofReal_one]
  -- Parameterize `w j₁ = u t²` and `w j₂ = u y` with `0 ≤ t ≤ 1`, `t² ≤ y ≤ 1`:
  let t : ℝ := Real.sqrt (w j₁ / u)
  let y : ℝ := w j₂ / u
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = w j₁ / u := Real.sq_sqrt (div_nonneg hj1_0 hu.le)
  have ht1 : t ≤ 1 := by
    have : t ^ 2 ≤ 1 := by rw [ht2, div_le_one hu]; exact hj1_u
    nlinarith
  have hy_lo : t ^ 2 ≤ y := by rw [ht2]; exact div_le_div_of_nonneg_right hj12 hu.le
  have hy_hi : y ≤ 1 := (div_le_one hu).mpr hj2_u
  have hw_j1 : w j₁ = u * t ^ 2 := by rw [ht2, mul_div_cancel₀ _ hu.ne']
  have hw_j2 : w j₂ = u * y := by dsimp only [y]; rw [mul_div_cancel₀ _ hu.ne']
  -- Step 1: Use APPT with the explicit Bell-Hadamard + permutation unitary to prove `1 - 2 * t ≤ y`!
  have hy_appt : 1 - 2 * t ≤ y := by
    let p00 : Fin N × Fin M := (⟨0, by omega⟩, ⟨0, by omega⟩)
    let p01 : Fin N × Fin M := (⟨0, by omega⟩, ⟨1, by omega⟩)
    let p10 : Fin N × Fin M := (⟨1, by omega⟩, ⟨0, by omega⟩)
    let p11 : Fin N × Fin M := (⟨1, by omega⟩, ⟨1, by omega⟩)
    have h00_01 : p00 ≠ p01 := by intro h; have := congrArg (fun p => p.2.val) h; simp [p00, p01] at this
    have h00_10 : p00 ≠ p10 := by intro h; have := congrArg (fun p => p.1.val) h; simp [p00, p10] at this
    have h00_11 : p00 ≠ p11 := by intro h; have := congrArg (fun p => p.1.val) h; simp [p00, p11] at this
    have h01_10 : p01 ≠ p10 := by intro h; have := congrArg (fun p => p.1.val) h; simp [p01, p10] at this
    have h01_11 : p01 ≠ p11 := by intro h; have := congrArg (fun p => p.1.val) h; simp [p01, p11] at this
    have h10_11 : p10 ≠ p11 := by intro h; have := congrArg (fun p => p.2.val) h; simp [p10, p11] at this
    -- Permutation `π` mapping `j₁ ↦ p00` and `j₂ ↦ p01`:
    let σ₁ : Equiv.Perm (Fin N × Fin M) := Equiv.swap j₁ p00
    let σ₂ : Equiv.Perm (Fin N × Fin M) := Equiv.swap (σ₁ j₂) p01
    let π : Equiv.Perm (Fin N × Fin M) := σ₁.trans σ₂
    have hπ1 : π j₁ = p00 := by
      have h1 : σ₁ j₁ = p00 := Equiv.swap_apply_left j₁ p00
      have h2 : σ₁ j₂ ≠ p00 := by rw [← h1]; exact σ₁.injective.ne hjne.symm
      dsimp only [π, Equiv.trans_apply, σ₂]; rw [h1, Equiv.swap_apply_of_ne_of_ne h2.symm h00_01]
    have hπ2 : π j₂ = p01 := by
      dsimp only [π, Equiv.trans_apply, σ₂]; exact Equiv.swap_apply_left (σ₁ j₂) p01
    -- Unitary `U = U_had * P_π`, where `U_had` applies `(1/√2) [[1, 1], [1, -1]]` on `{p01, p10}`:
    let s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    have hs2_sq : s2 * s2 = (1 / 2 : ℂ) := by
      dsimp only [s2]
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hs2_star : star s2 = s2 := by dsimp only [s2]; rw [Complex.star_def, Complex.conj_ofReal]
    let Uhad : State N M := fun a c =>
      if a = p01 ∧ c = p01 then s2
      else if a = p01 ∧ c = p10 then s2
      else if a = p10 ∧ c = p01 then s2
      else if a = p10 ∧ c = p10 then -s2
      else if a = c then 1 else 0
    have hUhad_h : Uhadᴴ = Uhad := by
      ext a c; rw [conjTranspose_apply]
      by_cases ha1 : a = p01 <;> by_cases ha2 : a = p10 <;>
        by_cases hc1 : c = p01 <;> by_cases hc2 : c = p10 <;>
        simp [Uhad, ha1, ha2, hc1, hc2, hs2_star, eq_comm, h01_10]
    have hUhad_sq : Uhad * Uhad = 1 := by
      ext a c; rw [Matrix.mul_apply, Matrix.one_apply]
      by_cases ha1 : a = p01
      · subst ha1
        have hsp : ∑ k, Uhad p01 k * Uhad k c = Uhad p01 p01 * Uhad p01 c + Uhad p01 p10 * Uhad p10 c := by
          rw [Finset.sum_eq_add p01 p10 h01_10]
          · rintro k _ ⟨hk1, hk2⟩; simp [Uhad, hk1, hk2, h01_10, hk1.symm]
          · intro h; exact absurd (mem_univ _) h
          · intro h; exact absurd (mem_univ _) h
        rw [hsp]
        by_cases hc1 : c = p01
        · subst hc1; simp only [Uhad, ↓reduceIte, h01_10, h01_10.symm, and_self, and_false, false_and]
          linear_combination 2 * hs2_sq
        · by_cases hc2 : c = p10
          · subst hc2; simp only [Uhad, ↓reduceIte, h01_10, h01_10.symm, and_self, and_false, false_and]; ring
          · simp [Uhad, hc1, hc2, Ne.symm hc1, Ne.symm hc2, h01_10, h01_10.symm]
      · by_cases ha2 : a = p10
        · subst ha2
          have hsp : ∑ k, Uhad p10 k * Uhad k c = Uhad p10 p01 * Uhad p01 c + Uhad p10 p10 * Uhad p10 c := by
            rw [Finset.sum_eq_add p01 p10 h01_10]
            · rintro k _ ⟨hk1, hk2⟩; simp [Uhad, hk1, hk2, h01_10.symm, hk2.symm]
            · intro h; exact absurd (mem_univ _) h
            · intro h; exact absurd (mem_univ _) h
          rw [hsp]
          by_cases hc1 : c = p01
          · subst hc1; simp only [Uhad, ↓reduceIte, h01_10, h01_10.symm, and_self, and_false, false_and]; ring
          · by_cases hc2 : c = p10
            · subst hc2; simp only [Uhad, ↓reduceIte, h01_10, h01_10.symm, and_self, and_false, false_and]
              linear_combination 2 * hs2_sq
            · simp [Uhad, hc1, hc2, Ne.symm hc1, Ne.symm hc2, h01_10, h01_10.symm]
        · have hrow (k : Fin N × Fin M) : Uhad a k = if a = k then 1 else 0 := by
            simp [Uhad, ha1, ha2]
          simp_rw [hrow]
          have h1 : ∑ k, (if a = k then (1 : ℂ) else 0) * Uhad k c = Uhad a c := by
            simp [ite_mul]
          rw [h1, hrow c]
    let Pperm : State N M := fun a c => if a = π c then 1 else 0
    have hPperm_u : Pperm ∈ unitaryGroup (Fin N × Fin M) ℂ := by
      rw [mem_unitaryGroup_iff']; change Ppermᴴ * Pperm = 1
      ext a c; rw [Matrix.mul_apply, Matrix.one_apply]
      have h1 (k : Fin N × Fin M) : Ppermᴴ a k * Pperm k c = if k = π a ∧ k = π c then 1 else 0 := by
        rw [conjTranspose_apply]; dsimp only [Pperm]
        by_cases h1 : k = π a <;> by_cases h2 : k = π c <;> simp [h1, h2]
      simp_rw [h1]
      by_cases hac : a = c
      · subst hac; simp
      · simp only [hac, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        have : ¬ (k = π a ∧ k = π c) := fun ⟨h1, h2⟩ => hac (π.injective (h1.symm.trans h2))
        simp [this]
    have hUhad_u : Uhad ∈ unitaryGroup (Fin N × Fin M) ℂ := by
      rw [mem_unitaryGroup_iff']; change Uhadᴴ * Uhad = 1; rw [hUhad_h, hUhad_sq]
    let U : State N M := Uhad * Pperm
    have hUu : U ∈ unitaryGroup (Fin N × Fin M) ℂ := Submonoid.mul_mem _ hUhad_u hPperm_u
    -- Decompose `D := diag(w) = u • 1 - u (1 - t²) |j₁⟩⟨j₁| - u (1 - y) |j₂⟩⟨j₂|`!
    let D : State N M := Matrix.diagonal (fun i => (w i : ℂ))
    have hD_eq : D = (u : ℂ) • (1 : State N M) -
        ((u * (1 - t ^ 2) : ℝ) : ℂ) • vecMulVec (Pi.single j₁ 1) (star (Pi.single j₁ 1)) -
        ((u * (1 - y) : ℝ) : ℂ) • vecMulVec (Pi.single j₂ 1) (star (Pi.single j₂ 1)) := by
      ext a c
      simp only [D, diagonal_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        vecMulVec_apply, Pi.star_apply, Pi.single_apply, smul_eq_mul, apply_ite star, star_one, star_zero]
      by_cases hac : a = c
      · subst hac
        by_cases h1 : a = j₁
        · subst h1; simp [hjne, hw_j1]; ring
        · by_cases h2 : a = j₂
          · subst h2; simp [hjne.symm, hw_j2]; ring
          · simp [h1, h2, hother a h1 h2]
      · by_cases h1 : a = j₁
        · subst h1; simp [hac, Ne.symm hac, hjne]
        · by_cases h2 : a = j₂
          · subst h2; simp [hac, Ne.symm hac, h1]
          · simp [hac, h1, h2]
    -- Compute `U *ᵥ e_{j₁} = e_{p00}` and `U *ᵥ e_{j₂} = s2 (e_{p01} + e_{p10})`!
    have hUj1 : U *ᵥ Pi.single j₁ (1 : ℂ) = Pi.single p00 1 := by
      funext a
      have hP : Pperm *ᵥ Pi.single j₁ (1 : ℂ) = Pi.single p00 1 := by
        funext k; simp [Pperm, mulVec, dotProduct, Pi.single_apply, hπ1]
      rw [show U *ᵥ Pi.single j₁ 1 = Uhad *ᵥ (Pperm *ᵥ Pi.single j₁ 1) from (mulVec_mulVec _ _ _).symm, hP]
      simp [Uhad, mulVec, dotProduct, Pi.single_apply, h00_01, h00_10]
    let φp : Fin N × Fin M → ℂ := s2 • Pi.single p01 1 + s2 • Pi.single p10 1
    have hUj2 : U *ᵥ Pi.single j₂ (1 : ℂ) = φp := by
      funext a
      have hP : Pperm *ᵥ Pi.single j₂ (1 : ℂ) = Pi.single p01 1 := by
        funext k; simp [Pperm, mulVec, dotProduct, Pi.single_apply, hπ2]
      rw [show U *ᵥ Pi.single j₂ 1 = Uhad *ᵥ (Pperm *ᵥ Pi.single j₂ 1) from (mulVec_mulVec _ _ _).symm, hP]
      simp only [Uhad, φp, mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      by_cases ha1 : a = p01
      · subst ha1; simp [h01_10]
      · by_cases ha2 : a = p10
        · subst ha2; simp [h01_10.symm]
        · simp [ha1, ha2]
    have hUDU : U * D * star U = (u : ℂ) • (1 : State N M) -
        ((u * (1 - t ^ 2) : ℝ) : ℂ) • vecMulVec (Pi.single p00 1) (star (Pi.single p00 1)) -
        ((u * (1 - y) : ℝ) : ℂ) • vecMulVec φp (star φp) := by
      have hUU : U * star U = 1 := mem_unitaryGroup_iff.mp hUu
      have hvv (x : Fin N × Fin M → ℂ) : U * vecMulVec x (star x) * star U = vecMulVec (U *ᵥ x) (star (U *ᵥ x)) := by
        ext a c
        simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Pi.star_apply,
          star_eq_conjTranspose, conjTranspose_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
      rw [hD_eq, Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU, hvv, hvv, hUj1, hUj2]
    -- Test `(U * ρ * star U)^Γ` on `ψ = |p00⟩ + ε |p11⟩` with `ε = (1 - y) / 2`!
    let ε : ℝ := (1 - y) / 2
    let ψ : Fin N × Fin M → ℂ := Pi.single p00 1 + (ε : ℂ) • Pi.single p11 1
    have hppt : (partialTranspose (U * ρ * star U)).PosSemidef := hAPPT U hUu
    have hq_nn : 0 ≤ (star ψ ⬝ᵥ partialTranspose (U * ρ * star U) *ᵥ ψ).re :=
      (Complex.nonneg_iff.mp (hppt.dotProduct_mulVec_nonneg ψ)).1
    have hUρU : U * ρ * star U = ((Sw⁻¹ : ℝ) : ℂ) • (U * D * star U) := by
      dsimp only [ρ, D]; rw [Matrix.mul_smul, Matrix.smul_mul]
    have hpt_smul : partialTranspose (U * ρ * star U) = ((Sw⁻¹ : ℝ) : ℂ) • partialTranspose (U * D * star U) := by
      rw [hUρU]; ext a c; simp [partialTranspose]
    have hpt_val : (star ψ ⬝ᵥ partialTranspose (U * D * star U) *ᵥ ψ).re =
        u * (t ^ 2 + ε ^ 2 - (1 - y) * ε) := by
      -- Evaluate `ψᴴ * A^Γ * ψ = ∑_{a,c ∈ {p00,p11}} star(ψ a) * (U D Uᴴ) (a.1, c.2) (c.1, a.2) * ψ c`!
      have hsum_ψ (f : Fin N × Fin M → ℂ) (hf : ∀ k, k ≠ p00 → k ≠ p11 → f k = 0) :
          ∑ k, f k = f p00 + f p11 := by
        rw [Finset.sum_eq_add p00 p11 h00_11]
        · rintro k _ ⟨h1, h2⟩; exact hf k h1 h2
        · intro h; exact absurd (mem_univ _) h
        · intro h; exact absurd (mem_univ _) h
      have hψ00 : ψ p00 = 1 := by simp [ψ, h00_11]
      have hψ11 : ψ p11 = (ε : ℂ) := by simp [ψ, h00_11.symm]
      have hψ_oth (k : Fin N × Fin M) (h1 : k ≠ p00) (h2 : k ≠ p11) : ψ k = 0 := by
        simp [ψ, h1, h2]
      have h4terms : star ψ ⬝ᵥ partialTranspose (U * D * star U) *ᵥ ψ =
          (U * D * star U) p00 p00 + (ε : ℂ) * (U * D * star U) p01 p10 +
          (ε : ℂ) * (U * D * star U) p10 p01 + ((ε ^ 2 : ℝ) : ℂ) * (U * D * star U) p11 p11 := by
        simp only [dotProduct, mulVec, Pi.star_apply]
        rw [hsum_ψ _ fun k h1 h2 => by rw [hψ_oth k h1 h2, star_zero, zero_mul]]
        simp only [hψ00, hψ11, star_one, one_mul, Complex.star_def, Complex.conj_ofReal]
        rw [hsum_ψ _ fun k h1 h2 => by rw [hψ_oth k h1 h2, mul_zero],
          hsum_ψ _ fun k h1 h2 => by rw [hψ_oth k h1 h2, mul_zero]]
        simp only [hψ00, hψ11, partialTranspose, p00, p01, p10, p11]
        push_cast; ring
      have he00 : (U * D * star U) p00 p00 = ((u * t ^ 2 : ℝ) : ℂ) := by
        rw [hUDU]; simp [vecMulVec_apply, φp, h00_01, h00_10]; ring
      have he11 : (U * D * star U) p11 p11 = (u : ℂ) := by
        rw [hUDU]; simp [vecMulVec_apply, φp, h00_11.symm, h01_11.symm, h10_11.symm]
      have he01 : (U * D * star U) p01 p10 = -(((u * (1 - y) / 2 : ℝ)) : ℂ) := by
        rw [hUDU]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, vecMulVec_apply,
          Pi.star_apply, Pi.single_apply, φp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h01_10,
          h00_01.symm, h00_10.symm, h01_10.symm, ↓reduceIte, mul_one, mul_zero, zero_mul,
          add_zero, zero_add, sub_zero, zero_sub, hs2_star]
        rw [show ((u * (1 - y) : ℝ) : ℂ) * (s2 * s2) = ((u * (1 - y) / 2 : ℝ) : ℂ) by
          rw [hs2_sq]; push_cast; ring]
      have he10 : (U * D * star U) p10 p01 = -(((u * (1 - y) / 2 : ℝ)) : ℂ) := by
        rw [hUDU]
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, vecMulVec_apply,
          Pi.star_apply, Pi.single_apply, φp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h01_10,
          h00_01.symm, h00_10.symm, h01_10.symm, ↓reduceIte, mul_one, mul_zero, zero_mul,
          add_zero, zero_add, sub_zero, zero_sub, hs2_star]
        rw [show ((u * (1 - y) : ℝ) : ℂ) * (s2 * s2) = ((u * (1 - y) / 2 : ℝ) : ℂ) by
          rw [hs2_sq]; push_cast; ring]
      rw [h4terms, he00, he11, he01, he10]
      simp only [mul_neg, Complex.add_re, Complex.neg_re, Complex.re_ofReal_mul, Complex.ofReal_re]
      ring
    rw [hpt_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hpt_val] at hq_nn
    have hq_simp : 0 ≤ t ^ 2 + ε ^ 2 - (1 - y) * ε := by
      have hfac : 0 < Sw⁻¹ * u := mul_pos (inv_pos.mpr hSw_pos) hu
      nlinarith
    have hsq_le : (1 - y) ^ 2 ≤ (2 * t) ^ 2 := by dsimp only [ε] at hq_simp; nlinarith
    nlinarith [le_of_sq_le_sq hsq_le (by linarith : 0 ≤ 2 * t)]
  -- Step 2: Dual separability check (`Budget.dual`) for EVERY unitary `U`!
  intro U hUu
  have hUρ_dm : IsDensityMatrix (U * ρ * star U) := Bridge.isDensityMatrix_conj hρ_dm hUu
  apply Budget.dual hUρ_dm.1.isHermitian hUρ_dm.2
  intro W hW
  rcases Budget.normalized hW with rfl | ⟨W1, hW1, hW1tr, hWtr_pos, hWeq⟩
  · simp
  rw [hWeq, Matrix.smul_mul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  apply mul_nonneg hWtr_pos.le
  -- Write `U * ρ * star U = Sw⁻¹ * u * (I - (1 - t²) |v₁⟩⟨v₁| - (1 - y) |v₂⟩⟨v₂|)`!
  let v₁ : Fin N × Fin M → ℂ := fun p => U p j₁
  let v₂ : Fin N × Fin M → ℂ := fun p => U p j₂
  have hUhU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hUu
  have hUUh : U * star U = 1 := mem_unitaryGroup_iff.mp hUu
  have hv_dot (a b : Fin N × Fin M) : star (fun p => U p a) ⬝ᵥ (fun p => U p b) = if a = b then 1 else 0 := by
    simpa [Matrix.mul_apply, conjTranspose_apply, dotProduct, Matrix.one_apply] using
      congrFun (congrFun hUhU a) b
  have hv₁ : (star v₁ ⬝ᵥ v₁).re = 1 := by rw [show star v₁ ⬝ᵥ v₁ = 1 by simpa using hv_dot j₁ j₁, Complex.one_re]
  have hv₂ : (star v₂ ⬝ᵥ v₂).re = 1 := by rw [show star v₂ ⬝ᵥ v₂ = 1 by simpa using hv_dot j₂ j₂, Complex.one_re]
  have hv₁₂ : star v₁ ⬝ᵥ v₂ = 0 := by simpa [hjne] using hv_dot j₁ j₂
  have hUρ_exp : U * ρ * star U = ((Sw⁻¹ * u : ℝ) : ℂ) •
      ((1 : State N M) - ((1 - t ^ 2 : ℝ) : ℂ) • vecMulVec v₁ (star v₁) -
        ((1 - y : ℝ) : ℂ) • vecMulVec v₂ (star v₂)) := by
    let D : State N M := Matrix.diagonal (fun i => (w i : ℂ))
    have hD_eq : D = (u : ℂ) • ((1 : State N M) -
        ((1 - t ^ 2 : ℝ) : ℂ) • vecMulVec (Pi.single j₁ 1) (star (Pi.single j₁ 1)) -
        ((1 - y : ℝ) : ℂ) • vecMulVec (Pi.single j₂ 1) (star (Pi.single j₂ 1))) := by
      ext a c
      simp only [D, diagonal_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        vecMulVec_apply, Pi.star_apply, Pi.single_apply, smul_eq_mul, apply_ite star, star_one, star_zero]
      by_cases hac : a = c
      · subst hac
        by_cases h1 : a = j₁
        · subst h1; simp [hjne, hw_j1]
        · by_cases h2 : a = j₂
          · subst h2; simp [hjne.symm, hw_j2]
          · simp [h1, h2, hother a h1 h2]
      · by_cases h1 : a = j₁
        · subst h1; simp [hac, Ne.symm hac, hjne]
        · by_cases h2 : a = j₂
          · subst h2; simp [hac, Ne.symm hac, h1]
          · simp [hac, h1, h2]
    have hvv (k : Fin N × Fin M) : U * vecMulVec (Pi.single k 1) (star (Pi.single k 1)) * star U =
        vecMulVec (fun p => U p k) (star fun p => U p k) := by
      ext a c
      simp [Matrix.mul_apply, vecMulVec_apply, Pi.single_apply, star_eq_conjTranspose, conjTranspose_apply]
    dsimp only [ρ]
    change U * (((Sw⁻¹ : ℝ) : ℂ) • D) * star U = _
    rw [hD_eq, smul_smul, ← Complex.ofReal_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUh, hvv, hvv]
  rw [hUρ_exp, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  apply mul_nonneg (mul_nonneg (inv_nonneg.mpr hSw_pos.le) hu.le)
  rw [mul_sub, mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, trace_sub, trace_sub,
    trace_smul, trace_smul, mul_vecMulVec, mul_vecMulVec, trace_vecMulVec, trace_vecMulVec,
    dotProduct_comm (W1 *ᵥ v₁), dotProduct_comm (W1 *ᵥ v₂), smul_eq_mul, smul_eq_mul,
    Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hW1tr]
  -- Goal: `0 ≤ 1 - (1 - t²) r₁ - (1 - y) r₂`!
  let r₁ : ℝ := (star v₁ ⬝ᵥ W1 *ᵥ v₁).re
  let r₂ : ℝ := (star v₂ ⬝ᵥ W1 *ᵥ v₂).re
  have hr1_le1 : r₁ ≤ 1 := bp_rayleigh_le_one hW1 hW1tr hv₁
  have hr2_le1 : r₂ ≤ 1 := bp_rayleigh_le_one hW1 hW1tr hv₂
  by_cases hr2 : r₂ ≤ 0
  · nlinarith [show 0 ≤ 1 - t ^ 2 by nlinarith, show 0 ≤ 1 - y by linarith, hr1_le1, hr2]
  · push Not at hr2
    by_cases ht_arc : t ≤ Real.sqrt 2 - 1
    · have harc := bp_arc_bound_all_dims hN hM hW1 hW1tr hv₁ hv₂ hv₁₂ ht0 ht_arc
      nlinarith [hy_appt, hr2]
    · push Not at ht_arc
      by_cases hr1 : r₁ ≤ 0
      · nlinarith [show 0 ≤ 1 - t ^ 2 by nlinarith, show 0 ≤ 1 - y by linarith, hr2_le1, hr1]
      · push Not at hr1
        -- `r₁ > 0, r₂ > 0, t > √2 - 1`: use T2 (`r₁ + r₂ ≤ (1 + √2) / 2`) and `1 - t² ≤ 1 / ((1 + √2)/2)`!
        let P : State N M := vecMulVec v₁ (star v₁) + vecMulVec v₂ (star v₂)
        have hPh : P.IsHermitian :=
          (posSemidef_vecMulVec_self_star v₁).isHermitian.add (posSemidef_vecMulVec_self_star v₂).isHermitian
        have hvv_mul (a b c d : Fin N × Fin M → ℂ) :
            vecMulVec a (star b) * vecMulVec c (star d) = (star b ⬝ᵥ c) • vecMulVec a (star d) := by
          ext p q; simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
            smul_eq_mul, dotProduct, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ => by ring
        have hv11 : star v₁ ⬝ᵥ v₁ = 1 := by rw [dot_self_eq_re, hv₁, Complex.ofReal_one]
        have hv22 : star v₂ ⬝ᵥ v₂ = 1 := by rw [dot_self_eq_re, hv₂, Complex.ofReal_one]
        have hv21 : star v₂ ⬝ᵥ v₁ = 0 := by rw [dot_conj_symm_gen, hv₁₂, star_zero]
        have hPid : P * P = P := by
          dsimp only [P]
          rw [add_mul, mul_add, mul_add, hvv_mul, hvv_mul, hvv_mul, hvv_mul, hv11, hv22, hv₁₂, hv21]; simp
        have hPtr : P.trace = 2 := by
          dsimp only [P]
          rw [trace_add, trace_vecMulVec, trace_vecMulVec, dotProduct_comm v₁, dotProduct_comm v₂, hv11, hv22]
          norm_num
        have hT2 := bp_two_largest_eig_sum_all_dims_proof N M hN hM W1 hW1 hW1tr P hPh hPid hPtr
        have hWP : (W1 * P).trace.re = r₁ + r₂ := by
          dsimp only [P, r₁, r₂]
          rw [mul_add, trace_add, mul_vecMulVec, mul_vecMulVec, trace_vecMulVec, trace_vecMulVec,
            dotProduct_comm (W1 *ᵥ v₁), dotProduct_comm (W1 *ᵥ v₂), Complex.add_re]
        rw [hWP] at hT2
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have h1mt2_le : 1 - t ^ 2 ≤ 2 * (Real.sqrt 2 - 1) := by
          have hs2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          have hsq : (Real.sqrt 2 - 1) ^ 2 ≤ t ^ 2 := by
            nlinarith only [ht_arc, hs2_ge1]
          nlinarith only [hsq, hs2]
        have hprod : 2 * (Real.sqrt 2 - 1) * ((1 + Real.sqrt 2) / 2) = 1 := by nlinarith only [hs2]
        have h1mt2_nn : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht0, ht1]
        have hc_pos : 0 ≤ (1 + Real.sqrt 2) / 2 := by positivity
        nlinarith only [mul_le_mul_of_nonneg_left hT2 h1mt2_nn, mul_le_mul_of_nonneg_right h1mt2_le hc_pos,
          hprod, hy_lo, hr2]

end TwoDipAllDims
end OpenQuantumProblem15
