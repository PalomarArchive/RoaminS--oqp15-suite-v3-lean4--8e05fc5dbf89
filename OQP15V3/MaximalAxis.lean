module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Tangent
public import OQP15V3.Classify

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.Maximal
open PurityContact Compress
variable {n m : ℕ}

def Peaked (W : State n m) (i : Fin n) (j : Fin m) :=
  ∀ (x : Fin n → ℂ) (y : Fin m → ℂ), star x ⬝ᵥ x = 1 → star y ⬝ᵥ y = 1 →
    (L W x y x y).re ≤ (W (i,j) (i,j)).re

theorem axis_unit (i : Fin n) : star (axis i) ⬝ᵥ axis i = 1 := by
  simp [axis,Pi.single_apply,dotProduct,apply_ite (star : ℂ → ℂ)]

theorem compact_factor : IsCompact {x : Fin n → ℂ | star x ⬝ᵥ x = 1} := by
  have hc : Continuous (fun x : Fin n → ℂ => star x ⬝ᵥ x) := by
    unfold dotProduct
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).star.mul (continuous_apply i)
  apply (isCompact_univ_pi (fun _ : Fin n => isCompact_closedBall (0:ℂ) 1)).of_isClosed_subset
    (isClosed_eq hc continuous_const)
  intro x hx i _
  rw [Metric.mem_closedBall,dist_zero_right]
  change star x ⬝ᵥ x = 1 at hx
  have ht := Bridge.trace_vecMulVec_self_star x
  rw [trace_vecMulVec,dotProduct_comm,hx] at ht
  have h : ∑ j, ‖x j‖^2 = 1 := by exact_mod_cast ht.symm
  have hi := Finset.single_le_sum (s := Finset.univ) (f := fun j => ‖x j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith

theorem maximum (W : State n m) (i : Fin n) (j : Fin m) :
    ∃ a b, star a ⬝ᵥ a = 1 ∧ star b ⬝ᵥ b = 1 ∧
    ∀ x y, star x ⬝ᵥ x = 1 → star y ⬝ᵥ y = 1 →
      (L W x y x y).re ≤ (L W a b a b).re := by
  have hp : Continuous (fun p : (Fin n → ℂ) × (Fin m → ℂ) => Pair.prod p.1 p.2) :=
    continuous_pi fun k => ((continuous_apply k.1).comp continuous_fst).mul
      ((continuous_apply k.2).comp continuous_snd)
  have hc := Complex.continuous_re.comp
    (continuous_dot hp (continuous_vec (continuous_const (y:=W)) hp))
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,he⟩ := (compact_factor.prod compact_factor).exists_isMaxOn
    ⟨(axis i,axis j),axis_unit i,axis_unit j⟩ hc.continuousOn
  exact ⟨a,b,ha,hb,fun x y hx hy => he (show (x,y) ∈ _ from ⟨hx,hy⟩)⟩

theorem moved (U : Matrix (Fin n) (Fin n) ℂ) (V : Matrix (Fin m) (Fin m) ℂ)
    (x y) : (U ⊗ₖ V) *ᵥ Pair.prod x y = Pair.prod (U *ᵥ x) (V *ᵥ y) := by
  funext ⟨i,j⟩
  simp only [Pair.prod,mulVec,dotProduct,kroneckerMap_apply,Fintype.sum_prod_type,
    Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem moved_L (U : Matrix (Fin n) (Fin n) ℂ) (V : Matrix (Fin m) (Fin m) ℂ)
    (W : State n m) (x y) :
    L ((U ⊗ₖ V)ᴴ * W * (U ⊗ₖ V)) x y x y =
      L W (U *ᵥ x) (V *ᵥ y) (U *ᵥ x) (V *ᵥ y) := by
  rw [L,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← star_mulVec,moved]
  rfl

theorem upper_bp {W : State n m} {i : Fin n} {j : Fin m}
    (hw : W.IsHermitian) (hp : Peaked W i j) :
    IsProductPositive (((W (i,j) (i,j)).re:ℂ) • (1 : State n m) - W) := by
  let c := (W (i,j) (i,j)).re
  let D := (c:ℂ) • (1 : State n m) - W
  have hh : D.IsHermitian :=
    (Matrix.isHermitian_one.smul (show IsSelfAdjoint (c:ℂ) by simp [IsSelfAdjoint])).sub hw
  have he (x : Fin n → ℂ) (y : Fin m → ℂ) (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) :
      0 ≤ (L D x y x y).re := by
    have hu : star (Pair.prod x y) ⬝ᵥ Pair.prod x y = 1 := by
      rw [← one_mul (1:ℂ)]
      calc
        _ = (star x ⬝ᵥ x) * (star y ⬝ᵥ y) := by
          simp only [Pair.prod,dotProduct,Fintype.sum_prod_type,Pi.star_apply,star_mul,
            Finset.sum_mul,Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [hx,hy]
    unfold D
    rw [L,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,hu,mul_one,Complex.sub_re,Complex.ofReal_re]
    exact sub_nonneg.mpr (hp x y hx hy)
  refine ⟨hh,fun x y => ?_⟩
  change 0 ≤ (L D x y x y).re
  by_cases hx : x = 0
  · simp [hx,L,Pair.prod,dotProduct,mulVec]
  by_cases hy : y = 0
  · simp [hy,L,Pair.prod,dotProduct,mulVec]
  obtain ⟨s,hs,hx'⟩ := normalize_factor hx
  obtain ⟨t,ht,hy'⟩ := normalize_factor hy
  have ha := he _ _ hx' hy'
  have hg : L D (s • x) (t • y) (s • x) (t • y) =
      star (s*t) * (s*t) * L D x y x y := by
    rw [scale0,scale1,scale2,scale3,star_mul]
    ring
  rw [hg,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.re_ofReal_mul] at ha
  exact nonneg_of_mul_nonneg_right ha (sq_pos_of_pos (norm_pos_iff.mpr (mul_ne_zero hs ht)))

theorem zero_slice {D : State n m} (hd : IsProductPositive D)
    {i : Fin n} {j : Fin m} (hz : D (i,j) (i,j) = 0) (k) :
    D (i,k) (i,j) = 0 := by
  have hh := piece_pos hd i
  have he : star (axis j) ⬝ᵥ piece D i i *ᵥ axis j = 0 := by
    simpa [piece,axis,dotProduct,mulVec,Pi.single_apply,ite_mul,mul_ite,
      apply_ite (star : ℂ → ℂ)] using hz
  have hk := congrFun (hh.dotProduct_mulVec_zero_iff.mp he) k
  simpa [piece,axis,dotProduct,mulVec,Pi.single_apply,mul_ite] using hk

theorem first_order {W : State n m} {i : Fin n} {j : Fin m}
    (hw : W.IsHermitian) (hp : Peaked W i j) :
    (∀ k, k ≠ j → W (i,k) (i,j) = 0) ∧ (∀ l, l ≠ i → W (l,j) (i,j) = 0) := by
  let c := (W (i,j) (i,j)).re
  let D := (c:ℂ) • (1 : State n m) - W
  have hd : IsProductPositive D := upper_bp hw hp
  have hh : W (i,j) (i,j) = (c:ℂ) := by
    have h := congrArg Complex.im (hw.apply (i,j) (i,j))
    simp only [Complex.star_def,Complex.conj_im] at h
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  have hz : D (i,j) (i,j) = 0 := by
    rw [show D = (c:ℂ) • (1 : State n m) - W from rfl,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply_eq,smul_eq_mul,mul_one,hh,sub_self]
  constructor
  · intro k hk
    simpa [D,Matrix.one_apply,hk] using zero_slice hd hz k
  · intro l hl
    have he : (rev D) (j,i) (j,i) = 0 := hz
    simpa [rev,D,Matrix.one_apply,hl] using zero_slice (rev_bp hd) he l

theorem unitary_move {U : Matrix (Fin n) (Fin n) ℂ} (hu : U ∈ unitaryGroup _ ℂ)
    {x} (hx : star x ⬝ᵥ x = 1) : star (U *ᵥ x) ⬝ᵥ (U *ᵥ x) = 1 := by
  rw [GurvitsBarnum.Contr.quad_conjTranspose_mul,show Uᴴ * U = 1 from mem_unitaryGroup_iff'.mp hu,one_mulVec,hx]

theorem pick {W : State n m} (hw : IsProductPositive W) (i : Fin n) (j : Fin m) :
    ∃ T ∈ unitaryGroup (Fin n × Fin m) ℂ, IsProductPositive (T*W*star T) ∧
      Peaked (T*W*star T) i j := by
  obtain ⟨a,b,ha,hb,h⟩ := maximum W i j
  obtain ⟨U,hu,hc⟩ := column i a ha
  obtain ⟨V,hv,hd⟩ := column j b hb
  let T := U ⊗ₖ V
  have ht : Tᴴ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff]
    change Tᴴ * (Tᴴ)ᴴ = 1
    have hu' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
    have hv' : Vᴴ * V = 1 := mem_unitaryGroup_iff'.mp hv
    rw [conjTranspose_conjTranspose]
    unfold T
    rw [conjTranspose_kronecker,← mul_kronecker_mul,hu',hv',one_kronecker_one]
  refine ⟨Tᴴ,ht,?_⟩
  have he : star Tᴴ = T := conjTranspose_conjTranspose _
  rw [he]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      hw.1.eq,Matrix.mul_assoc]
  · intro x y
    change 0 ≤ (L (Tᴴ * W * T) x y x y).re
    unfold T
    rw [moved_L]
    exact hw.2 _ _
  · intro x y hx hy
    have ea : U *ᵥ axis i = a := by
      ext k
      simp [axis,mulVec,dotProduct,Pi.single_apply,mul_ite,hc]
    have eb : V *ᵥ axis j = b := by
      ext k
      simp [axis,mulVec,dotProduct,Pi.single_apply,mul_ite,hd]
    unfold T
    rw [← entry ((U ⊗ₖ V)ᴴ * W * (U ⊗ₖ V)) i j i j,moved_L,moved_L,ea,eb]
    exact h _ _ (unitary_move hu hx) (unitary_move hv hy)

end OpenQuantumProblem15.Maximal
