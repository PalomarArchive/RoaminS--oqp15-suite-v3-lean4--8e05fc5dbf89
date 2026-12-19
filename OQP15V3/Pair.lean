module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.ClassBase

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

variable {N M : Type} [Fintype N] [Fintype M]

omit [Fintype N] [Fintype M] in
theorem partialTranspose_involutive (R : Matrix (N × M) (N × M) ℂ) :
    partialTranspose (partialTranspose R) = R := rfl

theorem IsSeparable.partialTranspose_of {R : Matrix (N × M) (N × M) ℂ}
    (h : IsSeparable R) : IsSeparable (partialTranspose R) := by
  obtain ⟨r,p,a,b,hp,ht,ha,hb,rfl⟩ := h
  refine ⟨r,p,a,fun i => (b i)ᵀ,hp,ht,ha,fun i => ?_,?_⟩
  · exact ⟨(hb i).1.transpose, by simpa using (hb i).2⟩
  · ext ⟨i,j⟩ ⟨k,l⟩
    simp [partialTranspose, Matrix.sum_apply, Matrix.smul_apply]

theorem separable_partialTranspose_iff (R : Matrix (N × M) (N × M) ℂ) :
    IsSeparable (partialTranspose R) ↔ IsSeparable R :=
  ⟨fun h => h.partialTranspose_of,fun h => h.partialTranspose_of⟩

namespace Pair

def Generated (R : Matrix (N × M) (N × M) ℂ) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (a : Fin r → Matrix N N ℂ) (b : Fin r → Matrix M M ℂ),
    (∀ i, 0 ≤ p i) ∧ (∀ i, IsDensityMatrix (a i)) ∧ (∀ i, IsDensityMatrix (b i)) ∧
    R = ∑ i, p i • (a i ⊗ₖ b i)

theorem Generated.of_family {ι : Type} [Fintype ι] (p : ι → ℝ)
    (a : ι → Matrix N N ℂ) (b : ι → Matrix M M ℂ)
    (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, IsDensityMatrix (a i)) (hb : ∀ i, IsDensityMatrix (b i)) :
    Generated (∑ i, p i • (a i ⊗ₖ b i)) := by
  let e := Fintype.equivFin ι
  refine ⟨_,p ∘ e.symm,a ∘ e.symm,b ∘ e.symm,fun i => hp _,fun i => ha _,fun i => hb _,?_⟩
  exact Fintype.sum_equiv e _ _ fun i => by simp

theorem Generated.sum {ι : Type} [Fintype ι] (T : ι → Matrix (N × M) (N × M) ℂ)
    (h : ∀ i, Generated (T i)) : Generated (∑ i, T i) := by
  unfold Generated at h
  choose r p a b hp ha hb he using h
  let v : (Σ i, Fin (r i)) → ℝ := fun t => p t.1 t.2
  have H := Generated.of_family v (fun t => a t.1 t.2) (fun t => b t.1 t.2)
    (fun t => hp _ _) (fun t => ha _ _) (fun t => hb _ _)
  rw [Fintype.sum_sigma] at H
  simpa only [v,he] using H

theorem Generated.add {R S : Matrix (N × M) (N × M) ℂ}
    (hr : Generated R) (hs : Generated S) : Generated (R+S) := by
  obtain ⟨r,p,a,b,hp,ha,hb,rfl⟩ := hr
  obtain ⟨s,q,c,d,hq,hc,hd,rfl⟩ := hs
  have H := Generated.of_family (Sum.elim p q) (Sum.elim a c) (Sum.elim b d)
    (by rintro (i|i); exact hp i; exact hq i)
    (by rintro (i|i); exact ha i; exact hc i)
    (by rintro (i|i); exact hb i; exact hd i)
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using H

theorem Generated.scale {R : Matrix (N × M) (N × M) ℂ}
    (h : Generated R) (s : ℝ) (hs : 0 ≤ s) : Generated (s • R) := by
  obtain ⟨r,p,a,b,hp,ha,hb,rfl⟩ := h
  refine ⟨r,fun i => s*p i,a,b,fun i => mul_nonneg hs (hp i),ha,hb,?_⟩
  simp only [Finset.smul_sum,smul_smul]

theorem Generated.separable {R : Matrix (N × M) (N × M) ℂ}
    (h : Generated R) (ht : R.trace = 1) : IsSeparable R := by
  obtain ⟨r,p,a,b,hp,ha,hb,rfl⟩ := h
  refine ⟨r,p,a,b,hp,?_,ha,hb,rfl⟩
  have h1 : ∀ i, (a i).trace = 1 := fun i => (ha i).2
  have h2 : ∀ i, (b i).trace = 1 := fun i => (hb i).2
  simpa [Matrix.trace_sum,Matrix.trace_smul,Matrix.trace_kronecker,h1,h2,
    Complex.real_smul] using congrArg Complex.re ht

def dyad {ι : Type} (x : ι → ℂ) : Matrix ι ι ℂ := vecMulVec x (star x)


@[simp] theorem dyad_apply {ι : Type} (x : ι → ℂ) (i j : ι) :
    dyad x i j = x i * star (x j) := rfl

omit [Fintype N] [Fintype M] in
theorem dyad_prod (x : N → ℂ) (y : M → ℂ) :
    dyad (prod x y) = dyad x ⊗ₖ dyad y := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [prod]
  ring

theorem dyad_phases {ι : Type} (g u v : ι → ℂ) :
    dyad (g-u+v) + dyad (g+u-v) + dyad (g+Complex.I • (u+v)) +
    dyad (g-Complex.I • (u+v)) = (4:ℝ) • (dyad g + dyad u + dyad v) := by
  ext i j
  simp [Complex.real_smul]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem dyad_normalize {x : N → ℂ} (hx : x ≠ 0) :
    ∃ (s : ℝ) (A : Matrix N N ℂ), 0 ≤ s ∧ IsDensityMatrix A ∧ dyad x = s • A := by
  let s := ∑ i, Complex.normSq (x i)
  have he : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨i,hi⟩ := he
  have hp : 0 < s := Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩
  have ht : (dyad x).trace = (s:ℂ) := by
    simp [Matrix.trace,s,Complex.mul_conj]
  have hc : (s:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hn : (0:ℂ) ≤ (↑s : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv,Complex.nonneg_iff]
    simp [hp.le]
  refine ⟨s,(s:ℂ)⁻¹ • dyad x,hp.le,⟨(posSemidef_vecMulVec_self_star x).smul hn,?_⟩,?_⟩
  · rw [Matrix.trace_smul,ht,smul_eq_mul,inv_mul_cancel₀ hc]
  · ext i j
    simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hc,one_mul]

theorem generated_zero : Generated (0 : Matrix (N × M) (N × M) ℂ) := by
  exact ⟨0,fun _ => 0,fun _ => 0,fun _ => 0,fun i => Fin.elim0 i,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i,by simp⟩

theorem atom (x : N → ℂ) (y : M → ℂ) : Generated (dyad (prod x y)) := by
  by_cases hx : x = 0
  · rw [hx,show prod (0:N → ℂ) y = 0 by ext; simp [prod],
      show dyad (0 : N × M → ℂ) = 0 by ext; simp [dyad]]
    exact generated_zero
  by_cases hy : y = 0
  · rw [hy,show prod x (0:M → ℂ) = 0 by ext; simp [prod],
      show dyad (0 : N × M → ℂ) = 0 by ext; simp [dyad]]
    exact generated_zero
  obtain ⟨s,A,hs,ha,ex⟩ := dyad_normalize hx
  obtain ⟨t,B,ht,hb,ey⟩ := dyad_normalize hy
  refine ⟨1,fun _ => s*t,fun _ => A,fun _ => B,fun _ => mul_nonneg hs ht,
    fun _ => ha,fun _ => hb,?_⟩
  rw [dyad_prod,ex,ey]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [Complex.real_smul]
  ring

def tile (a b : N → ℂ) (c d : M → ℂ) : Matrix (N × M) (N × M) ℂ :=
  dyad (prod a c - prod b d) + dyad (prod a d) + dyad (prod b c)

theorem tile_generated (a b : N → ℂ) (c d : M → ℂ) : Generated (tile a b c d) := by
  let g := prod a c - prod b d
  let u := prod a d
  let v := prod b c
  have E1 : g-u+v = prod (a+b) (c-d) := by
    funext i
    simp [g,u,v,prod]
    ring
  have E2 : g+u-v = prod (a-b) (c+d) := by
    funext i
    simp [g,u,v,prod]
    ring
  have E3 : g+Complex.I • (u+v) = prod (a+Complex.I • b) (c+Complex.I • d) := by
    funext i
    simp [g,u,v,prod]
    ring_nf
    simp [Complex.I_sq]
    ring
  have E4 : g-Complex.I • (u+v) = prod (a-Complex.I • b) (c-Complex.I • d) := by
    funext i
    simp [g,u,v,prod]
    ring_nf
    simp [Complex.I_sq]
    ring
  have T := dyad_phases g u v
  rw [E1,E2,E3,E4] at T
  have H := (((atom (a+b) (c-d)).add (atom (a-b) (c+d))).add
    (atom (a+Complex.I • b) (c+Complex.I • d))).add
    (atom (a-Complex.I • b) (c-Complex.I • d))
  rw [T] at H
  have K := H.scale (1/4) (by norm_num)
  rw [smul_smul,show (1:ℝ)/4*4 = 1 by norm_num,one_smul] at K
  exact K

theorem separable_of_tiles {ι κ : Type} [Fintype ι] [Fintype κ]
    (R : Matrix (N × M) (N × M) ℂ) (ht : R.trace = 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (a b : ι → N → ℂ) (c d : ι → M → ℂ)
    (s : κ → ℝ) (hs : ∀ i, 0 ≤ s i) (x : κ → N → ℂ) (y : κ → M → ℂ)
    (he : partialTranspose R = (∑ i, w i • tile (a i) (b i) (c i) (d i)) +
      ∑ i, s i • dyad (prod (x i) (y i))) : IsSeparable R := by
  have H : Generated (partialTranspose R) := by
    rw [he]
    exact (Generated.sum _ fun i => (tile_generated _ _ _ _).scale _ (hw i)).add
      (Generated.sum _ fun i => (atom _ _).scale _ (hs i))
  have T : (partialTranspose R).trace = 1 := ht
  exact (separable_partialTranspose_iff R).mp (H.separable T)

end Pair
end OpenQuantumProblem15

