module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.PeakLower
public import OQP15V3.Width

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Band
open PurityContact Blocks MinorCost _root_.OpenQuantumProblem15.Maximal Finset
variable {n m : ℕ} {W : State n m} {o : Fin n} {b : Fin m}

theorem narrow (d c s e g : ℝ) (hd : 2 ≤ d) (hc : 1 ≤ 2*d*c) (hs : 0 ≤ s)
    (he : 0 < e) (hg : 0 ≤ g) (ht : 40000*d^2*e ≤ 1) (h1 : c*s ≤ e)
    (h2 : s-s^2 ≤ e+g) (h3 : c^2*g ≤ 16*e^2) :
    s ≤ 2*e := by
  have ha : s ≤ 2*d*e := by
    linarith only [mul_le_mul_of_nonneg_right hc hs,
      mul_le_mul_of_nonneg_left h1 (show 0 ≤ d by linarith)]
  have hb : s ≤ 1/100 := by
    linarith only [ha,ht,mul_nonneg (show 0 ≤ d^2-d by nlinarith) he.le]
  have h4 : 1 ≤ (2*d*c)^2 := by nlinarith
  have h5 : g ≤ e/100 := by
    linarith only [mul_le_mul_of_nonneg_right h4 hg,mul_le_mul_of_nonneg_left h3 (sq_nonneg d),
      mul_le_mul_of_nonneg_right ht he.le,he]
  linarith only [h2,h5,mul_le_mul_of_nonneg_right hb hs,he]

theorem flank_nn (hw : IsProductPositive W) (o : Fin n) (b : Fin m) :
    0 ≤ flank W o b := by
  unfold flank blockTr
  rw [Matrix.trace,Complex.re_sum,sub_nonneg]
  exact single_le_sum (f:=fun i => (piece W o o i i).re)
    (fun _ _ => (Complex.nonneg_iff.mp ((piece_pos hw o).diag_nonneg)).1) (mem_univ b)

theorem peak_estimates (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hw : IsProductPositive W) (ht : W.trace=1) (hp : Peaked W o b)
    (he : 0 < 1-(W*W).trace.re) (hs : 40000*(n:ℝ)^2*(1-(W*W).trace.re) ≤ 1) :
    let c := (W (o,b) (o,b)).re
    let s := flank W o b+flank (rev W) b o
    let ε := 1-(W*W).trace.re
    1 ≤ 2*(n:ℝ)*c ∧ 4*direct W o b*crossed W o b+c*s ≤ ε ∧
      c^2*Spill.G2 W o b ≤ 16*ε^2 ∧ s ≤ 2*ε := by
  intro c s ε
  obtain ⟨p,hp'⟩ : ∃ p : Fin n, o ≠ p := by
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    obtain ⟨p,h⟩ := exists_ne o
    exact ⟨p,h.symm⟩
  obtain ⟨q,hq⟩ : ∃ q : Fin m, b ≠ q := by
    have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
    obtain ⟨q,h⟩ := exists_ne b
    exact ⟨q,h.symm⟩
  obtain ⟨h0,h1⟩ := first_order hw.1 hp
  have hz (i) (hi : i ≠ o) : W (o,b) (i,b)=0 := by rw [← hw.1.apply,h1 _ hi,star_zero]
  have hy (j) (hj : j ≠ b) : W (o,b) (o,j)=0 := by rw [← hw.1.apply,h0 _ hj,star_zero]
  have ha := peak_lower hn hm hw ht hp hs
  have hb := coupling (by omega) (by omega) hw ht hp' hq hz hy
  have hg := Spill.g_bound hw ht hz hy
  refine ⟨ha,hb,hg,narrow _ _ _ _ _ (by exact_mod_cast hn) ha
    (add_nonneg (flank_nn hw o b) (flank_nn (rev_bp hw) b o)) he ?_ hs ?_
    (Spill.width (by omega) (by omega) hw ht hz hy) hg⟩
  · exact add_nonneg (sum_nonneg fun _ _ => F2_nn _) (sum_nonneg fun _ _ => F2_nn _)
  exact (le_add_of_nonneg_left (by unfold direct crossed; positivity)).trans hb

end OpenQuantumProblem15.Band
