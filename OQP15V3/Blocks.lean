module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Compactness

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

-- Adapted from KondraChoi, CompressRotate, Filter, RankContact, ProductMask,
-- TriangleBlockNorm and TriangleBlockCost of the Apache-2.0 v1 formalization.
namespace Blocks
open PurityContact GurvitsBarnum GurvitsBarnum.Contr
variable {n m : ℕ}

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

theorem entry_pair (B A : Sq n) (i j : Fin n) :
    star (fun k => B k i) ⬝ᵥ A.mulVec (fun k => B k j) = (Bᴴ*A*B) i j := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.mulVec,dotProduct,Pi.star_apply]

theorem entry_bound {φ : Sq m →ₗ[ℂ] Sq n} (hp : IsPositiveMap φ) (ht : (φ 1).PosDef)
    {X : Sq m} (hx : Bdd 1 X) (i j : Fin n) :
    2*(φ X i j).re ≤ (φ 1 i i).re + (φ 1 j j).re := by
  obtain ⟨B,S,hb,hbs,hsb⟩ := Witness.exists_unital_congr ht
  let ψ : Sq m →ₗ[ℂ] Sq n := (LinearMap.mulLeft ℂ S ∘ₗ LinearMap.mulRight ℂ Sᴴ) ∘ₗ φ
  have he (A) : ψ A = S * φ A * Sᴴ := by simp [ψ,Matrix.mul_assoc]
  have hψ : IsPositiveMap ψ := by
    intro A ha
    rw [he]
    exact (hp A ha).mul_mul_conjTranspose_same S
  have h1 : ψ 1 = 1 := by
    have hh : B * Sᴴ = 1 := by simpa using congrArg conjTranspose hsb
    rw [he,hb,← Matrix.mul_assoc,hsb,one_mul,hh]
  have hh : Bᴴ * ψ X * B = φ X := by
    have hh' : Sᴴ * B = 1 := by simpa using congrArg conjTranspose hbs
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hbs,one_mul,Matrix.mul_assoc,hh',mul_one]
  let u := fun k => B k i
  let v := fun k => B k j
  have hi : vn u ^ 2 = (φ 1 i i).re := by
    rw [vn_sq,hb]
    simpa only [one_mulVec,mul_one] using congrArg Complex.re (entry_pair B 1 i i)
  have hj : vn v ^ 2 = (φ 1 j j).re := by
    rw [vn_sq,hb]
    simpa only [one_mulVec,mul_one] using congrArg Complex.re (entry_pair B 1 j j)
  have hv := (Complex.re_le_norm _).trans (hψ.bdd_map h1 hx u v)
  rw [entry_pair,hh,one_mul] at hv
  nlinarith only [hi,hj,hv,sq_nonneg (vn u-vn v)]


theorem choi_shift (W : State n m) (t : ℝ) (X : Sq m) (i j : Fin n) :
    (choiMap (W + (t:ℂ) • 1) X i j).re =
    (choiMap W X i j).re + t * (choiMap (1 : State n m) X i j).re := by
  rw [choiMap_add,Matrix.add_apply,Complex.add_re,← Complex.re_ofReal_mul]
  simp only [choiMap_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem choi_bound (hm : 0 < m) {W : State n m} (hw : IsProductPositive W)
    {X : Sq m} (hx : Bdd 1 X) (i j : Fin n) :
    2*(choiMap W X i j).re ≤ (choiMap W 1 i i).re + (choiMap W 1 j j).re := by
  let G (A : State n m) :=
    (choiMap A 1 i i).re + (choiMap A 1 j j).re - 2*(choiMap A X i j).re
  apply sub_nonneg.mp
  apply Witness.nonneg_of_forall_pos_add _ (G 1)
  intro ε hε
  have hc : (0 : ℂ) < (ε : ℂ) * (Fintype.card (Fin m) : ℂ) := by
    rw [Fintype.card_fin]
    exact_mod_cast (show 0 < ε*(m:ℝ) by positivity)
  have hT : (choiMap (W + (ε:ℂ) • 1) 1).PosDef := by
    rw [choiMap_one_add_smul_one]
    exact PosDef.posSemidef_add (choiMap_posSemidef hw.1 hw.2 PosSemidef.one)
      (PosDef.one.smul hc)
  have ha := Witness.posSemidef_smul_one (ν := Fin n × Fin m) ε hε.le
  have hp : IsPositiveMap (choiMap (W + (ε:ℂ) • 1)) := fun _ h =>
    choiMap_posSemidef (hw.1.add ha.isHermitian)
      (IsBlockPositive.add hw.2 (IsBlockPositive.of_posSemidef ha)) h
  have hh := entry_bound hp hT hx i j
  rw [choi_shift,choi_shift,choi_shift] at hh
  unfold G
  linarith

theorem discriminant (a b c : ℝ) (h : ∀ s t : ℝ, 0 ≤ s^2*a+2*s*t*b+t^2*c) :
    b^2 ≤ a*c := by
  have ha : 0 ≤ a := by simpa using h 1 0
  rcases ha.eq_or_lt with he|he
  · subst a
    have H := h (-(c+1)) (2*b)
    nlinarith
  · by_contra! h0
    linarith only [h (-b) a,mul_pos he (sub_pos.mpr h0)]

noncomputable def piece (W : State n m) (i j : Fin n) : Matrix (Fin m) (Fin m) ℂ :=
  fun a b => W (i,a) (j,b)

noncomputable def rev (W : State n m) : State m n :=
  fun p q => W p.swap q.swap

theorem rev_bp {W : State n m} (hw : IsProductPositive W) : IsProductPositive (rev W) := by
  constructor
  · exact hw.1.submatrix Prod.swap
  intro a b
  have he : GurvitsBarnum.kroneckerVec a b = (GurvitsBarnum.kroneckerVec b a) ∘ (Equiv.prodComm _ _) := by
    funext p
    simp [GurvitsBarnum.kroneckerVec,mul_comm]
  change 0 ≤ (star (GurvitsBarnum.kroneckerVec a b) ⬝ᵥ rev W *ᵥ GurvitsBarnum.kroneckerVec a b).re
  rw [he]
  have hh (p) : (rev W *ᵥ (GurvitsBarnum.kroneckerVec b a ∘ (Equiv.prodComm _ _))) p =
      (W *ᵥ GurvitsBarnum.kroneckerVec b a) p.swap :=
    (Equiv.prodComm _ _).sum_comp (fun j => W p.swap j * GurvitsBarnum.kroneckerVec b a j)
  simp only [dotProduct,Pi.star_apply,Function.comp_apply,hh]
  change 0 ≤ (∑ p : Fin m × Fin n, star (GurvitsBarnum.kroneckerVec b a p.swap) * (W *ᵥ GurvitsBarnum.kroneckerVec b a) p.swap).re
  rw [show (∑ p : Fin m × Fin n, star (GurvitsBarnum.kroneckerVec b a p.swap) * (W *ᵥ GurvitsBarnum.kroneckerVec b a) p.swap) =
      star (GurvitsBarnum.kroneckerVec b a) ⬝ᵥ W *ᵥ GurvitsBarnum.kroneckerVec b a from
    (Equiv.prodComm _ _).sum_comp (fun j => star (GurvitsBarnum.kroneckerVec b a j) * (W *ᵥ GurvitsBarnum.kroneckerVec b a) j)]
  exact hw.2 b a

noncomputable def eval (W : State n m) (x : Fin n → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  ∑ i, ∑ j, (star (x i) * x j) • piece W i j

theorem psd {W : State n m} (hw : IsProductPositive W) (x : Fin n → ℂ) :
    (eval W x).PosSemidef := by
  have h := rev_bp hw
  have he : eval W x =
      (GurvitsBarnum.choiMap (rev W) (vecMulVec x (star x)))ᵀ := by
    ext a b : 2
    simp only [eval,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,piece,transpose_apply,
      GurvitsBarnum.choiMap_apply,rev,Prod.swap_prod_mk,vecMulVec_apply,Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  exact (GurvitsBarnum.choiMap_posSemidef h.1 h.2
    (posSemidef_vecMulVec_self_star x)).transpose

noncomputable def defect (A B : Matrix (Fin m) (Fin m) ℂ) :=
  A.trace * B.trace - (A*B).trace

theorem pos_defect {A : Matrix (Fin m) (Fin m) ℂ} (ha : A.PosSemidef) :
    0 ≤ (defect A A).re := by
  obtain ⟨V,d,hV,he⟩ := GurvitsBarnum.Contr.exists_cdiag_of_isHermitian ha.isHermitian
  let D := diagonal (fun i => (d i:ℂ))
  have hu : V ∈ unitaryGroup _ ℂ := mem_unitaryGroup_iff'.mpr hV
  change A = V * D * star V at he
  have ee : Vᴴ * A * V = D := by
    rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hV,Matrix.one_mul,
      Matrix.mul_assoc,mem_unitaryGroup_iff'.mp hu,Matrix.mul_one]
  have hD := ha.conjTranspose_mul_mul_same V
  rw [ee] at hD
  have lo (i) : 0 ≤ d i := by
    simpa [D] using (Complex.nonneg_iff.mp (hD.diag_nonneg (i:=i))).1
  have ht : A.trace = ((∑ i, d i:ℝ):ℂ) := by
    rw [he,trace_mul_cycle,mem_unitaryGroup_iff'.mp hu,Matrix.one_mul]
    simp [D]
  rw [defect,ht,he,Bridge.trace_conj_mul_conj hu]
  unfold D
  rw [diagonal_mul_diagonal,trace_diagonal,Complex.sub_re,← Complex.ofReal_mul,
    Complex.ofReal_re,Complex.re_sum,sub_nonneg,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [← Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f:=d) (fun j _ => lo j) (Finset.mem_univ i)) (lo i)

theorem piece_pos {W : State n m} (hw : IsProductPositive W) (i : Fin n) :
    (piece W i i).PosSemidef := by
  simpa [eval,Pi.single_apply,ite_mul,mul_ite,ite_smul,apply_ite (star : ℂ → ℂ)]
    using psd hw (Pi.single i (1:ℂ))

noncomputable def L (W : State n m) (a : Fin n → ℂ) (b : Fin m → ℂ)
    (x : Fin n → ℂ) (y : Fin m → ℂ) :=
  star (GurvitsBarnum.kroneckerVec a b) ⬝ᵥ W.mulVec (GurvitsBarnum.kroneckerVec x y)

noncomputable def masked (W : State n m) (f : Fin n → ℂ) (g : Fin m → ℂ) : State n m :=
  fun i j => star (GurvitsBarnum.kroneckerVec f g i) * W i j * GurvitsBarnum.kroneckerVec f g j

theorem mask_L (W : State n m) (f g x y) :
    L (masked W f g) x y x y = L W (f*x) (g*y) (f*x) (g*y) := by
  simp only [L,masked,dotProduct,mulVec,Pi.star_apply,GurvitsBarnum.kroneckerVec,Pi.mul_apply,star_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

noncomputable def F2 {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :=
  ∑ i, ∑ j, ‖A i j‖^2

theorem F2_nn {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : 0 ≤ F2 A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem F2_adj {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) : F2 Aᴴ = F2 A := by
  unfold F2
  rw [Finset.sum_comm]
  simp

theorem F2_trace {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    (A*Aᴴ).trace.re = F2 A := by
  simp only [F2,Matrix.trace,Matrix.diag,Matrix.mul_apply,conjTranspose_apply,
    Complex.star_def,Complex.mul_conj',← Complex.ofReal_pow,Complex.re_sum,Complex.ofReal_re]

variable {W : State n m} {A X : Sq m}

theorem dual_frob :
    ∃ X : Sq m, Bdd 1 X ∧ ((A*X).trace.re)^2 = F2 A := by
  by_cases hz : F2 A = 0
  · exact ⟨0,fun u v => by
      rw [Matrix.zero_mulVec,dotProduct_zero,norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_one (vn_nonneg _)) (vn_nonneg _),by simp [hz]⟩
  let c := Real.sqrt (F2 A)
  have hc : 0 < c := Real.sqrt_pos.mpr ((F2_nn _).lt_of_ne (Ne.symm hz))
  have he : c^2 = F2 A := Real.sq_sqrt (F2_nn A)
  have hb : Bdd c Aᴴ :=
    norm_dot_mulVec_le_of_sum_norm_sq_le Aᴴ hc.le
      (show F2 Aᴴ ≤ c^2 by rw [F2_adj,he])
  have hh := bdd_smul c⁻¹ (inv_nonneg.mpr hc.le) hb
  rw [inv_mul_cancel₀ hc.ne'] at hh
  refine ⟨_,hh,?_⟩
  rw [Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul,F2_trace,← he]
  field_simp

noncomputable def blockTr (W : State n m) (i : Fin n) := (piece W i i).trace.re

theorem blockTr_pos (hw : IsProductPositive W) (i) : 0 ≤ blockTr W i :=
  (Complex.nonneg_iff.mp (piece_pos hw i).trace_nonneg).1

theorem blockTr_sum (W : State n m) : ∑ i, blockTr W i = W.trace.re := by
  simp [blockTr,Matrix.trace,piece,Complex.re_sum,Fintype.sum_prod_type]

theorem masked_bp (hw : IsProductPositive W) (f : Fin n → ℂ) (g : Fin m → ℂ) :
    IsProductPositive (masked W f g) := by
  constructor
  · ext i j : 2
    rw [conjTranspose_apply,masked,masked,star_mul,star_mul,star_star,hw.1.apply]
    ring
  intro x y
  change 0 ≤ (L (masked W f g) x y x y).re
  rw [mask_L]
  exact hw.2 _ _

theorem choi_pair (hm : 0 < m) (hw : IsProductPositive W) (hx : Bdd 1 X)
    {i j : Fin n} (hne : i ≠ j) :
    ((piece W i j * X).trace.re)^2 ≤ blockTr W i * blockTr W j := by
  apply discriminant
  intro s t
  let f := fun k => if k=i then s else -t
  let V := masked W (fun k => (f k:ℂ)) 1
  have he (k l) : matBlock V k l = ((f k*f l:ℝ):ℂ) • piece W k l := by
    ext a b : 2
    simp [V,masked,GurvitsBarnum.kroneckerVec,piece]
    ring
  have hh := choi_bound hm (show IsProductPositive V from masked_bp hw _ _) hx j i
  change 2*(matBlock V i j*X).trace.re ≤
    (matBlock V j j * 1).trace.re + (matBlock V i i * 1).trace.re at hh
  rw [mul_one,mul_one,he,he,he,Matrix.smul_mul,trace_smul,trace_smul,trace_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    Complex.re_ofReal_mul] at hh
  simp only [f,ite_eq_right hne.symm,ite_eq_left rfl] at hh
  unfold blockTr
  linarith

theorem F2_piece (hm : 0 < m) (hw : IsProductPositive W) (i j) :
    F2 (piece W i j) ≤ blockTr W i * blockTr W j := by
  by_cases hn : i=j
  · subst j
    have hh := pos_defect (piece_pos hw i)
    have he := (piece_pos hw i).isHermitian
    have hi := (Complex.nonneg_iff.mp (piece_pos hw i).trace_nonneg).2.symm
    rw [defect,Complex.sub_re,Complex.mul_re,hi,mul_zero,sub_zero] at hh
    rw [← F2_trace,he.eq]
    exact sub_nonneg.mp hh
  obtain ⟨X,hx,he⟩ := dual_frob (A:=piece W i j)
  rw [← he]
  exact choi_pair hm hw hx hn


theorem cross_cost {W : State n m} (hm : 0 < m) (hw : IsProductPositive W)
    (I J : Finset (Fin n)) :
    ∑ i ∈ I, ∑ j ∈ J, F2 (piece W i j) ≤
      (∑ i ∈ I, blockTr W i) * (∑ j ∈ J, blockTr W j) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => F2_piece hm hw i j

end Blocks
end OpenQuantumProblem15
end
