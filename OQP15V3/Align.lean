module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Blocks

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Schmidt
open PurityContact Blocks
variable {n m : ℕ} {R H : State n m}

theorem col_vec (w u : Fin m → ℂ) :
    vecMulVec w (star w) *ᵥ u = (star w ⬝ᵥ u) • w := by
  ext i
  simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring


theorem flip {x y : Fin m → ℂ} : star x ⬝ᵥ y = star (star y ⬝ᵥ x) := by
  simp only [dotProduct,star_sum,Pi.star_apply,star_mul,star_star]

theorem align_unit {x y : Fin m → ℂ} (hu : star x ⬝ᵥ x = 1) (hv : star y ⬝ᵥ y = 1) :
    ∃ B ∈ unitaryGroup _ ℂ, B *ᵥ x = y ∧
      ∀ z, star x ⬝ᵥ z = 0 → star y ⬝ᵥ z = 0 → B *ᵥ z = z := by
  by_cases he : x=y
  · exact ⟨1,Submonoid.one_mem _,by simpa,by simp⟩
  let r := star x ⬝ᵥ y
  let q := x-y
  let c := (1-star r)⁻¹
  let P := vecMulVec q (star q)
  have he' : star y ⬝ᵥ x = star r := flip
  have hn : star q ⬝ᵥ q = 2-r-star r := by
    unfold q r
    rw [star_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,hu,hv,he']
    unfold r
    ring
  have h0 : 1-r ≠ 0 := by
    intro hz
    have hh := Bridge.trace_vecMulVec_self_star q
    rw [trace_vecMulVec,dotProduct_comm,hn,← sub_eq_zero.mp hz,star_one] at hh
    have hpos := Bridge.sum_norm_sq_pos (show q ≠ 0 from sub_ne_zero.mpr he)
    exact hpos.ne' (Complex.ofReal_eq_zero.mp (by rw [← hh]; norm_num))
  have h1 : 1-star r ≠ 0 := by simpa using star_ne_zero.mpr h0
  have hq : P * P = (2-r-star r) • P := by
    unfold P
    rw [mul_vecMulVec,col_vec,hn]
    ext i j : 2
    simp only [vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
  have hs : star P = P := (posSemidef_vecMulVec_self_star q).isHermitian.eq
  refine ⟨1-c • P,?_,?_,?_⟩
  · have hcc : c * star c * (2-r-star r) = c + star c := by
      simp only [c,star_inv₀,star_sub,star_one,star_star]
      field_simp
      ring
    rw [mem_unitaryGroup_iff,star_sub,star_one,star_smul,hs,
      sub_mul,one_mul,mul_sub,mul_one,Matrix.smul_mul,Matrix.mul_smul,hq,
      smul_smul,smul_smul,hcc,add_smul]
    abel
  · have hh : star q ⬝ᵥ x = 1-star r := by unfold q; rw [star_sub,sub_dotProduct,hu,he']
    unfold P
    rw [sub_mulVec,one_mulVec,smul_mulVec,col_vec,hh,smul_smul,
      show c*(1-star r) = 1 from inv_mul_cancel₀ h1,one_smul]
    exact sub_sub_cancel x y
  · intro z hz hz'
    unfold P q
    rw [sub_mulVec,one_mulVec,smul_mulVec,col_vec,star_sub,sub_dotProduct,hz,hz',
      sub_zero,zero_smul,smul_zero,sub_zero]

theorem isometry {B : Sq m} (hB : B ∈ unitaryGroup _ ℂ) (x y : Fin m → ℂ) :
    star (B *ᵥ x) ⬝ᵥ B *ᵥ y = star x ⬝ᵥ y := by
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,
    show Bᴴ*B = 1 from mem_unitaryGroup_iff'.mp hB,one_mulVec]

theorem align {x y : Fin m → ℂ} (h : star x ⬝ᵥ x = star y ⬝ᵥ y) :
    ∃ B ∈ unitaryGroup _ ℂ, B *ᵥ x = y ∧
      ∀ z, star x ⬝ᵥ z = 0 → star y ⬝ᵥ z = 0 → B *ᵥ z = z := by
  by_cases hz : x = 0
  · rw [hz,star_zero,zero_dotProduct,GurvitsBarnum.Contr.star_dot_self_eq] at h
    have hy : GurvitsBarnum.Contr.vn y = 0 := by
      have hh := Complex.ofReal_eq_zero.mp h.symm
      nlinarith
    have he : y = 0 := by simpa [GurvitsBarnum.Contr.vn] using hy
    exact ⟨1,Submonoid.one_mem _,by simp [hz,he],by simp⟩
  obtain ⟨c,hc,hu⟩ := normalize_factor hz
  have hv : star (c • y) ⬝ᵥ c • y = 1 := by
    rw [star_smul,smul_dotProduct,dotProduct_smul] at hu ⊢
    rwa [← h]
  obtain ⟨B,hB,he,hf⟩ := align_unit hu hv
  rw [Matrix.mulVec_smul] at he
  refine ⟨B,hB,smul_right_injective _ hc he,fun z hx hy => hf z ?_ ?_⟩
  · rw [star_smul,smul_dotProduct,hx,smul_zero]
  · rw [star_smul,smul_dotProduct,hy,smul_zero]

theorem align_all (x y : Fin n → Fin m → ℂ)
    (he : ∀ i j, star (x i) ⬝ᵥ x j = star (y i) ⬝ᵥ y j)
    (ho : ∀ i j, i ≠ j → star (y i) ⬝ᵥ y j = 0) (S : Finset (Fin n)) :
    ∃ B ∈ unitaryGroup _ ℂ, ∀ i ∈ S, B *ᵥ x i = y i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,Submonoid.one_mem _,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨C,hC,hc,hf⟩ := align ((isometry hB (x i) (x i)).trans (he i i))
    refine ⟨C*B,Submonoid.mul_mem _ hC hB,fun j hj => ?_⟩
    rw [← mulVec_mulVec]
    rcases Finset.mem_insert.mp hj with rfl|hs
    · exact hc
    have hne : i ≠ j := by rintro rfl; exact hi hs
    rw [hb j hs]
    exact hf _ (by rw [← hb j hs,isometry hB,he,ho _ _ hne]) (ho _ _ hne)

variable {B : Sq n} {C : Sq m}
noncomputable def conjB (C : Sq m) := (Cᴴ)ᵀ

theorem conjB_unit (hc : C ∈ unitaryGroup _ ℂ) : conjB C ∈ unitaryGroup _ ℂ := by
  apply mem_unitaryGroup_iff.mpr
  ext i j : 2
  have he := congrArg star (congrArg (fun M : Sq m => M i j) (mem_unitaryGroup_iff.mp hc))
  simpa [conjB,Matrix.mul_apply,Matrix.star_apply,conjTranspose_apply,Matrix.one_apply,
    star_sum,star_mul',apply_ite (star : ℂ → ℂ)] using he

theorem tensor_unit (hb : B ∈ unitaryGroup _ ℂ) (hc : C ∈ unitaryGroup _ ℂ) :
    B ⊗ₖ C ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff']
  change (B ⊗ₖ C)ᴴ * _ = _
  rw [conjTranspose_kronecker,← mul_kronecker_mul,
    show Bᴴ*B=1 from mem_unitaryGroup_iff'.mp hb,
    show Cᴴ*C=1 from mem_unitaryGroup_iff'.mp hc,one_kronecker_one]

theorem local_pt (B : Sq n) (C : Sq m) (R : State n m) :
    partialTranspose ((B ⊗ₖ conjB C)*R*star (B ⊗ₖ conjB C)) =
    (B ⊗ₖ C)*partialTranspose R*star (B ⊗ₖ C) := by
  ext ⟨i,a⟩ ⟨j,b⟩ : 2
  simp only [partialTranspose,Matrix.mul_apply,Matrix.star_apply,Fintype.sum_prod_type,
    kroneckerMap_apply,conjB,transpose_apply,conjTranspose_apply,star_mul,star_star,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring


end Schmidt

end OpenQuantumProblem15
