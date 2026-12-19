module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.DiagonalPair

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace Budget
open Blocks PurityContact GurvitsBarnum GurvitsBarnum.Contr
variable {n m : ℕ}


noncomputable def inject (i : Fin n) (u : Fin m → ℂ) : Phase.Vec n m :=
  fun p => if p.1=i then u p.2 else 0

theorem inject_vn (i : Fin n) (u : Fin m → ℂ) : vn (inject i u) = vn u := by
  have he : vn (inject i u)^2 = vn u^2 := by
    rw [vn_sq,vn_sq]
    simp [inject,dotProduct,Fintype.sum_prod_type,apply_ite (star : ℂ → ℂ),ite_mul,
      Finset.sum_ite_irrel]
  exact (sq_eq_sq₀ (vn_nonneg _) (vn_nonneg _)).mp he

theorem inject_pair (A : State n m) (i j : Fin n) (u v : Fin m → ℂ) :
    star (inject i u) ⬝ᵥ A *ᵥ inject j v = star u ⬝ᵥ matBlock A i j *ᵥ v := by
  simp [inject,dotProduct,mulVec,Fintype.sum_prod_type,apply_ite (star : ℂ → ℂ),ite_mul,
    mul_ite,Finset.sum_ite_irrel]

theorem bdd_block {A : State n m} (ha : Bdd 1 A) (i j : Fin n) :
    Bdd 1 (matBlock A i j) := by
  intro u v
  simpa only [inject_pair,inject_vn] using ha (inject i u) (inject j v)


theorem reflection {P : Mat n m} (hp : P.IsHermitian) (hi : P*P=P) :
    Bdd 1 ((2:ℝ) • P - 1) := by
  apply bdd_of_psd zero_le_one
  rw [conjTranspose_sub,conjTranspose_smul,star_trivial,hp.eq,conjTranspose_one,
    sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,hi,mul_one,one_mul,one_pow,one_smul]
  convert (PosSemidef.zero : (0 : Mat n m).PosSemidef) using 1
  module

theorem edge {W P : Mat n m} (hm : 0 < m) (hw : IsProductPositive W)
    (hp : P.IsHermitian) (hs : P*P=P) {i j : Fin n} (hne : i ≠ j) :
    (2*(piece W i j * piece P j i).trace.re)^2 ≤ blockTr W i * blockTr W j := by
  have he : matBlock ((2:ℝ) • P - 1) j i = (2:ℝ) • piece P j i := by
    ext a b : 2
    simp [hne.symm,piece]
  have h := choi_pair hm hw (bdd_block (reflection hp hs) j i) hne
  rw [he,Matrix.mul_smul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul] at h
  exact h

theorem piece_mul (W P : Mat n m) (i j : Fin n) :
    piece (W*P) i j = ∑ k, piece W i k * piece P k j := by
  ext a b : 2
  simp [piece,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]

theorem piece_adj {W : Mat n m} (hh : W.IsHermitian) (i j) :
    (piece W i j)ᴴ = piece W j i := by
  ext a b : 2
  exact hh.apply _ _

noncomputable def fee (W P : Mat n m) (i j : Fin n) := (piece W i j * piece P j i).trace.re

theorem fee_sym {W P : Mat n m} (hw : W.IsHermitian) (hp : P.IsHermitian) (i j) :
    fee W P i j = fee W P j i := by
  have h := congrArg Complex.re (trace_conjTranspose (piece W i j * piece P j i))
  rw [conjTranspose_mul,piece_adj hw,piece_adj hp,trace_mul_comm] at h
  simpa [fee] using h.symm

theorem fee_diag {W P : Mat n m} (hw : IsProductPositive W) (hp : P.PosSemidef) (i) :
    0 ≤ fee W P i i := by
  have ha := piece_pos hw i
  have hb : (piece P i i).PosSemidef := hp.submatrix (fun j => (i,j))
  obtain ⟨r,v,hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hb
  rw [fee,hv,Matrix.mul_sum,trace_sum,Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]
  exact (Complex.nonneg_iff.mp (ha.dotProduct_mulVec_nonneg _)).1

theorem fee_total (W P : Mat n m) :
    (W*P).trace.re = ∑ i, ∑ j, fee W P i j := by
  rw [← blockTr_sum]
  simp only [blockTr,piece_mul,trace_sum,Complex.re_sum,fee]

noncomputable def scale (W : Mat n m) (f : Fin n → ℝ) :=
  masked W (fun i => (f i:ℂ)) 1

theorem piece_scale (W : Mat n m) (f : Fin n → ℝ) (i j) :
    piece (scale W f) i j = ((f i * f j:ℝ):ℂ) • piece W i j := by
  ext a b : 2
  simp [scale,masked,kroneckerVec,piece]
  ring

theorem block_scale (W : Mat n m) (f : Fin n → ℝ) (i) :
    blockTr (scale W f) i = f i ^ 2 * blockTr W i := by
  rw [blockTr,blockTr,piece_scale,trace_smul,smul_eq_mul,Complex.re_ofReal_mul,sq]

theorem fee_scale (W P : Mat n m) (f : Fin n → ℝ) (i j) :
    fee (scale W f) P i j = f i * f j * fee W P i j := by
  rw [fee,fee,piece_scale,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul]

theorem row_identity {W P : Mat n m} (hw : IsProductPositive W) (hp : P.IsHermitian)
    (he : (W*P).trace.re = -W.trace.re)
    (hf : ∀ V : Mat n m, IsProductPositive V → 0 ≤ V.trace.re + (V*P).trace.re)
    (i : Fin n) : ∑ j, fee W P i j = -blockTr W i := by
  let g := fun j => if i=j then (1:ℝ) else 0
  have H (t : ℝ) : 0 ≤ (blockTr W i + fee W P i i)*t^2 +
      2*(blockTr W i + ∑ j, fee W P i j)*t := by
    let f := fun j => 1 + t*g j
    have hh := hf (scale W f) (masked_bp hw _ _)
    have h1 : (scale W f).trace.re = W.trace.re + (2*t+t^2)*blockTr W i := by
      rw [← blockTr_sum,← blockTr_sum]
      have h (k) : blockTr (scale W f) k =
          blockTr W k + (if i=k then (2*t+t^2)*blockTr W i else 0) := by
        rw [block_scale]
        by_cases e : i=k
        · subst k; simp [f,g]; ring
        simp [f,g,e]
      simp [h,Finset.sum_add_distrib]
    have h2 : (scale W f*P).trace.re = (W*P).trace.re +
        t*(∑ j, fee W P i j) + t*(∑ j, fee W P j i) + t^2*fee W P i i := by
      have h (k l) : fee (scale W f) P k l = fee W P k l +
          (if i=k then t*fee W P i l else 0) + (if i=l then t*fee W P k i else 0) +
          (if i=k then if i=l then t^2*fee W P i i else 0 else 0) := by
        rw [fee_scale]
        by_cases e : i=k
        · subst k
          by_cases h : i=l
          · subst l; simp [f,g]; ring
          simp [f,g,h]; ring
        by_cases h : i=l
        · subst l; simp [f,g,e]; ring
        simp [f,g,e,h]
      rw [fee_total,fee_total]
      simp [h,Finset.sum_add_distrib,Finset.sum_ite_irrel,Finset.mul_sum]
    rw [h1,h2,he,show (∑ j, fee W P j i) = ∑ j, fee W P i j from
      Finset.sum_congr rfl fun j _ => fee_sym hw.1 hp j i] at hh
    linarith only [hh]
  linarith only [ThreeBudget.stationarity _ _ H]

end Budget
end OpenQuantumProblem15
end
