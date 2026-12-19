module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.VerbatimDefs

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace OddSphere

/-- Stereographic chart for the sphere in ℂ × ℝ, including the equator. -/
noncomputable def chart (z : ℂ) : ℂ × ℝ :=
  ((2 / (1 + ‖z‖^2) : ℝ) • z, (1 - ‖z‖^2) / (1 + ‖z‖^2))

theorem chart_mem (z : ℂ) : ‖(chart z).1‖^2 + (chart z).2^2 = 1 := by
  simp only [chart, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h : 0 < 1 + ‖z‖^2 := by positivity
  field_simp
  ring

theorem chart_equator {z : ℂ} (hz : ‖z‖ = 1) : chart z = (z,0) := by
  norm_num [chart,hz]

theorem chart_continuous : Continuous chart := by
  unfold chart
  fun_prop (disch := intros; positivity)

theorem lift_log (f : ℂ → ℂ) (hf : Continuous f) (hn : ∀ z, f z ≠ 0) :
    ∃ g : ℂ → ℂ, Continuous g ∧ ∀ z, Complex.exp (g z) = f z := by
  let F : C(ℂ, {z : ℂ // z ≠ 0}) :=
    ⟨fun z => ⟨f z, hn z⟩, hf.subtype_mk _⟩
  obtain ⟨G,⟨_,hG⟩,_⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    F 0 (Complex.log (f 0)) (Subtype.ext (Complex.exp_log (hn 0)))
  exact ⟨G,G.continuous,fun z => congrArg Subtype.val (congrFun hG z)⟩

theorem equator (g : ℂ → ℂ) (hg : Continuous g) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (g z).im = (g (-z)).im := by
  let u (t : ℝ) := Complex.exp (t * Complex.I)
  let d (t : ℝ) := (g (u t)).im - (g (-u t)).im
  have hc : Continuous d := by unfold d u; fun_prop
  have he : d Real.pi = -d 0 := by
    simp [d,u,Complex.exp_pi_mul_I]
  have hz : ∃ t, d t = 0 := by
    rcases le_total (d 0) 0 with h|h
    · obtain ⟨t,_,ht⟩ := intermediate_value_Icc Real.pi_pos.le hc.continuousOn
        (show (0:ℝ) ∈ Set.Icc (d 0) (d Real.pi) from ⟨h,by linarith⟩)
      exact ⟨t,ht⟩
    · obtain ⟨t,_,ht⟩ := intermediate_value_Icc' Real.pi_pos.le hc.continuousOn
        (show (0:ℝ) ∈ Set.Icc (d Real.pi) (d 0) from ⟨by linarith,h⟩)
      exact ⟨t,ht⟩
  obtain ⟨t,ht⟩ := hz
  exact ⟨u t,by simp [u,Complex.norm_exp],sub_eq_zero.mp ht⟩

abbrev Sphere := {p : ℂ × ℝ // ‖p.1‖^2 + p.2^2 = 1}

def antipode (p : Sphere) : Sphere :=
  ⟨(-p.val.1,-p.val.2),by simpa using p.property⟩

theorem odd_zero (f : Sphere → ℂ) (hf : Continuous f)
    (ho : ∀ p, f (antipode p) = -f p) : ∃ p, f p = 0 := by
  by_contra! hn
  let j (z : ℂ) : Sphere := ⟨chart z, chart_mem z⟩
  obtain ⟨g,hg,he⟩ := lift_log (fun z => f (j z))
    (hf.comp (chart_continuous.subtype_mk _)) (fun z => hn _)
  obtain ⟨z,hz,hi⟩ := equator g hg
  have ha : j (-z) = antipode (j z) := by
    apply Subtype.ext
    change chart (-z) = (-(chart z).1,-(chart z).2)
    rw [chart_equator (by simpa using hz : ‖-z‖ = 1), chart_equator hz]
    simp
  have hx : Complex.exp (g z - g (-z)) = -1 := by
    rw [Complex.exp_sub,he,he,ha,ho,div_neg,div_self (hn _)]
  have hp := congrArg Complex.re hx
  simp [Complex.exp_re,hi] at hp
  linarith [Real.exp_pos ((g z).re - (g (-z)).re)]

end OddSphere

end OpenQuantumProblem15
