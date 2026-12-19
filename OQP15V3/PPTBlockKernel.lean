module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.PPTKernel

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace PPTStep
open PurityContact OddSphere

variable {m : ℕ} {R : State 2 m} {a : Qbit} {b : Fin m → ℂ}

noncomputable def piece (R : State 2 m) (b : Fin m → ℂ) (i k : Fin 2) (j : Fin m) :=
  ∑ l, R (i,j) (k,l) * b l

theorem piece_star (hr : R.IsHermitian) (b : Fin m → ℂ) (i k : Fin 2) (j : Fin m) :
    piece (partialTranspose R) (star b) i k j = star (piece R b k i j) := by
  simp only [piece,partialTranspose,Pi.star_apply,star_sum,star_mul]
  exact Finset.sum_congr rfl fun l _ => by rw [hr.apply,mul_comm]

theorem piece_prod (R : State 2 m) (a : Qbit) (b : Fin m → ℂ) (i : Fin 2) (j : Fin m) :
    (R *ᵥ Pair.prod a b) (i,j) = a 0 * piece R b i 0 j + a 1 * piece R b i 1 j := by
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,Pair.prod,piece,Fin.sum_univ_two,
    Finset.mul_sum,mul_left_comm]

theorem piece_left (hr : R.IsHermitian) (hs : IsPPT R) (hk : R *ᵥ Pair.prod a b = 0)
    (k : Fin 2) (j : Fin m) :
    star (a 0) * piece R b 0 k j + star (a 1) * piece R b 1 k j = 0 := by
  have he := congrFun (transfer hs hk) (k,j)
  rw [piece_prod,piece_star hr,piece_star hr,Pi.zero_apply] at he
  simpa only [star_add,star_mul,star_star,star_zero,mul_comm] using congrArg star he

theorem piece_image (R : State 2 m) (b : Fin m → ℂ) (k : Fin 2) :
    (fun p : Fin 2 × Fin m => piece R b p.1 k p.2) ∈ LinearMap.range R.mulVecLin := by
  refine ⟨Pair.prod (Pi.single k 1) b,?_⟩
  funext ⟨i,j⟩
  change (R *ᵥ Pair.prod (Pi.single k 1) b) (i,j) = _
  rw [piece_prod]
  fin_cases k <;> simp

theorem killed_block (hr : R.PosSemidef) (hs : IsPPT R) (hk : R *ᵥ Pair.prod a b = 0)
    (he : ¬Shared R) {k : Fin 2} {d : Qbit} (hd : d k = 1)
    (h : ∀ x : Qbit, star (a 0)*x 0+star (a 1)*x 1=0 → ∀ i, x i=d i*x k) :
    piece R b k k = 0 := by
  by_contra hb
  have ht := transfer hs hk
  have hp : IsPPT (partialTranspose R) := hr
  apply he
  refine ⟨d,piece R b k k,fun h0 => one_ne_zero (α:=ℂ)
    (hd.symm.trans (congrFun h0 k)),hb,?_,?_⟩
  · have hh := piece_image R b k
    convert hh using 1
    funext ⟨i,j⟩
    exact (h (fun l => piece R b l k j) (piece_left hr.isHermitian hs hk k j) i).symm
  · have hh := piece_image (partialTranspose R) (star b) k
    convert hh using 1
    funext ⟨i,j⟩
    change d i * star (piece R b k k j) = _
    rw [← piece_star hr.isHermitian]
    exact (h (fun l => piece (partialTranspose R) (star b) l k j)
      (piece_left hs.isHermitian hp ht k j) i).symm

theorem entire_kernel (hr : R.PosSemidef) (hs : IsPPT R) (hk : R *ᵥ Pair.prod a b = 0)
    (ha : a ≠ 0) (he : ¬Shared R) (u : Qbit) : R *ᵥ Pair.prod u b = 0 := by
  have h0 (i j) : a 0 * piece R b i 0 j + a 1 * piece R b i 1 j = 0 := by
    rw [← piece_prod,hk,Pi.zero_apply]
  by_cases h : a 0 = 0
  · have h1 : a 1 ≠ 0 := by
      intro hx
      exact ha (by funext i; fin_cases i <;> simp [h,hx])
    have hx (x : Qbit) (hh : star (a 0)*x 0+star (a 1)*x 1=0) (i : Fin 2) :
        x i=(![1,0] : Qbit) i*x 0 := by
      rw [h,star_zero,zero_mul,zero_add] at hh
      have hz := (mul_eq_zero.mp hh).resolve_left (star_ne_zero.mpr h1)
      fin_cases i <;> simp [hz]
    have hz := killed_block hr hs hk he (k:=0) (d:=![1,0]) rfl hx
    funext ⟨i,j⟩
    have hu := h0 i j
    rw [h,zero_mul,zero_add] at hu
    have hv := hx (fun l => piece R b l 0 j) (piece_left hr.isHermitian hs hk 0 j) i
    rw [piece_prod,(mul_eq_zero.mp hu).resolve_left h1,hv,hz]
    simp
  · let d : Qbit := ![-star (a 1)/star (a 0),1]
    have hx (x : Qbit) (hh : star (a 0)*x 0+star (a 1)*x 1=0) (i : Fin 2) :
        x i=d i*x 1 := by
      fin_cases i
      · change x 0 = -star (a 1)/star (a 0)*x 1
        rw [div_mul_eq_mul_div]
        apply (eq_div_iff (star_ne_zero.mpr h)).mpr
        linear_combination hh
      · simp [d]
    have hz := killed_block hr hs hk he (k:=1) (d:=d) rfl hx
    funext ⟨i,j⟩
    have hv := hx (fun l => piece R b l 1 j) (piece_left hr.isHermitian hs hk 1 j) i
    rw [hz,Pi.zero_apply,mul_zero] at hv
    have hu := h0 i j
    rw [hv,mul_zero,add_zero] at hu
    rw [piece_prod,(mul_eq_zero.mp hu).resolve_left h,hv,mul_zero,mul_zero,add_zero]
    rfl

end PPTStep
end OpenQuantumProblem15
