module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Blocks
public import OQP15V3.Design

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Phase
open PurityContact Blocks GurvitsBarnum
variable {n m : ℕ}
abbrev Vec (n m : ℕ) := Fin n × Fin m → ℂ

noncomputable def form (W : State n m) (x y : Vec n m) := star x ⬝ᵥ W.mulVec y

theorem form_sum {ι : Type} [Fintype ι] (W : State n m) (X Y : ι → Vec n m) :
    form W (∑ i, X i) (∑ j, Y j) = ∑ i, ∑ j, form W (X i) (Y j) := by
  simp only [form,star_sum,Matrix.mulVec_sum,sum_dotProduct,dotProduct_sum]
  exact Finset.sum_comm

theorem form_scale (W : State n m) (x y : Vec n m) (a b : ℂ) :
    form W (a • x) (b • y) = star a*b*form W x y := by
  rw [form,form,star_smul,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,smul_eq_mul,mul_assoc]

open Design in
theorem phase_average (W : State n m) (X : Fin m → Fin m → Vec n m)
    (h : ∀ a : Labels (Fin m),
      let v := ∑ i, ∑ j, (star (z a i)*z a j) • X i j
      0 ≤ (form W v v).re) :
    0 ≤ (form W (∑ i, X i i) (∑ i, X i i)).re +
      ∑ i, ∑ j, (form W (X i j) (X i j)).re - ∑ i, (form W (X i i) (X i i)).re := by
  let F (i j k l) := form W (X i j) (X k l)
  let V (a : Labels (Fin m)) := ∑ i, ∑ j, (star (z a i)*z a j) • X i j
  have hex (a) : form W (V a) (V a) =
      ∑ i, ∑ j, ∑ k, ∑ l, mon i j k l a * F i j k l := by
    have hh : V a = ∑ p : Fin m × Fin m, (star (z a p.1)*z a p.2) • X p.1 p.2 := by
      rw [Fintype.sum_prod_type]
    rw [hh,form_sum]
    simp only [Fintype.sum_prod_type,form_scale,star_mul,star_star,mon,F]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have he : (∑ a : Labels (Fin m), ∑ i, ∑ j, ∑ k, ∑ l, mon i j k l a * F i j k l) =
      ∑ i, ∑ j, ∑ k, ∑ l, (∑ a : Labels (Fin m), mon i j k l a) * F i j k l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  have hid : (∑ a, form W (V a) (V a)) =
      (Fintype.card (Labels (Fin m)):ℂ) *
        (form W (∑ i, X i i) (∑ i, X i i) +
        (∑ i, ∑ j, form W (X i j) (X i j)) - ∑ i, form W (X i i) (X i i)) := by
    simp only [hex]
    rw [he,form_sum]
    simp only [Design.flip,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    simp [ite_and,ite_mul,Finset.sum_ite_irrel,← Finset.mul_sum,mul_sub,mul_add,F]
  have hn : 0 ≤ (∑ a, form W (V a) (V a)).re := by
    rw [Complex.re_sum]
    exact Finset.sum_nonneg fun a _ => h a
  rw [hid,← Complex.ofReal_natCast,Complex.re_ofReal_mul] at hn
  simp only [Complex.sub_re,Complex.add_re,Complex.re_sum] at hn
  exact nonneg_of_mul_nonneg_right hn (by positivity : 0 < (Fintype.card (Labels (Fin m)):ℝ))

theorem twirl {W : State n m} (hw : IsProductPositive W)
    (y : Fin m → Fin n → ℂ) (u : Fin m → Fin m → ℂ)
    (s : Fin m → ℝ) (hs : ∀ i, 0 < s i) :
    let v := ∑ i, kroneckerVec (y i) (u i)
    0 ≤ (form W v v).re +
      ∑ i, ∑ j, if i=j then 0 else
        (s i/s j)^2 * (L W (y i) (u j) (y i) (u j)).re := by
  let X := fun i j => ((s i / s j : ℝ) : ℂ) • kroneckerVec (y i) (u j)
  have he (i) : X i i = kroneckerVec (y i) (u i) := by simp [X,(hs i).ne']
  have hh (i j) : (form W (X i j) (X i j)).re =
      (s i/s j)^2 * (L W (y i) (u j) (y i) (u j)).re := by
    unfold X
    rw [form_scale,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.re_ofReal_mul,sq]
    rfl
  have hp := phase_average W X (by
    intro a
    let x := ∑ i, (star (Design.z a i)*(s i:ℂ)) • y i
    let b := ∑ j, (Design.z a j/(s j:ℂ)) • u j
    have hv : (∑ i, ∑ j, (star (Design.z a i)*Design.z a j) • X i j) =
        kroneckerVec x b := by
      funext k
      simp only [kroneckerVec,x,b,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,X,
        Finset.sum_mul,Finset.mul_sum,Complex.ofReal_div]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    dsimp only
    rw [hv]
    exact hw.2 x b)
  have hid (i j) : (if i=j then (0:ℝ) else
      (s i/s j)^2*(L W (y i) (u j) (y i) (u j)).re) =
      (form W (X i j) (X i j)).re -
      (if i=j then (form W (X i i) (X i i)).re else 0) := by
    by_cases h : i=j
    · subst j; simp
    simp [h,hh]
  dsimp only
  simp only [hid,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,← he]
  linarith only [hp]

end Phase
end OpenQuantumProblem15
end
