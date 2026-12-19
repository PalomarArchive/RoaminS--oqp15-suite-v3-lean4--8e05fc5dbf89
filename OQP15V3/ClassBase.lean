module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Design
public import OQP15V3.Compactness

@[expose] public section


namespace OpenQuantumProblem15
namespace Pair
def prod {N M : Type} (x : N → ℂ) (y : M → ℂ) : N × M → ℂ := fun i => x i.1 * y i.2
end Pair
abbrev PurityContact.Vec (n m : ℕ) := Fin n × Fin m → ℂ
end OpenQuantumProblem15
/- OQP15.Compress -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress

open PurityContact Design
variable {n m : ℕ}

noncomputable def piece (W : State n m) (i j : Fin n) : Matrix (Fin m) (Fin m) ℂ :=
  fun a b => W (i,a) (j,b)

noncomputable def rev (W : State n m) : State m n :=
  fun p q => W p.swap q.swap

theorem rev_bp {W : State n m} (hw : IsProductPositive W) : IsProductPositive (rev W) := by
  constructor
  · exact hw.1.submatrix Prod.swap
  intro a b
  have he : Pair.prod a b = (Pair.prod b a) ∘ (Equiv.prodComm _ _) := by
    funext p
    simp [Pair.prod,mul_comm]
  change 0 ≤ (star (Pair.prod a b) ⬝ᵥ rev W *ᵥ Pair.prod a b).re
  rw [he]
  have hh (p) : (rev W *ᵥ (Pair.prod b a ∘ (Equiv.prodComm _ _))) p =
      (W *ᵥ Pair.prod b a) p.swap :=
    (Equiv.prodComm _ _).sum_comp (fun j => W p.swap j * Pair.prod b a j)
  simp only [dotProduct,Pi.star_apply,Function.comp_apply,hh]
  change 0 ≤ (∑ p : Fin m × Fin n, star (Pair.prod b a p.swap) * (W *ᵥ Pair.prod b a) p.swap).re
  rw [show (∑ p : Fin m × Fin n, star (Pair.prod b a p.swap) * (W *ᵥ Pair.prod b a) p.swap) =
      star (Pair.prod b a) ⬝ᵥ W *ᵥ Pair.prod b a from
    (Equiv.prodComm _ _).sum_comp (fun j => star (Pair.prod b a j) * (W *ᵥ Pair.prod b a) j)]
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

end Compress
end OpenQuantumProblem15

end

/- OQP15.CompressMoment -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact Design
variable {n m : ℕ}

noncomputable def total (W : State n m) :=
  (∑ i, ∑ j, defect (piece W i i) (piece W j j)) +
  (∑ i, ∑ j, defect (piece W i j) (piece W j i))

theorem defect_sum {ι : Type} [Fintype ι] (A B : ι → Matrix (Fin m) (Fin m) ℂ) :
    defect (∑ i, A i) (∑ j, B j) = ∑ i, ∑ j, defect (A i) (B j) := by
  unfold defect
  rw [trace_sum,trace_sum,Finset.sum_mul,Matrix.sum_mul,trace_sum]
  simp only [Finset.mul_sum,trace_sum,Finset.sum_sub_distrib]

theorem expand (W : State n m) (a : Labels (Fin n)) :
    defect (eval W (z a)) (eval W (z a)) =
      ∑ i, ∑ j, ∑ k, ∑ l, mon j i k l a * defect (piece W i j) (piece W k l) := by
  let X (i j : Fin n) := (star (z a i) * z a j) • piece W i j
  have hh : eval W (z a) = ∑ p : Fin n × Fin n, X p.1 p.2 := by
    rw [Fintype.sum_prod_type]; rfl
  rw [hh,defect_sum]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [X,defect,trace_smul,Matrix.smul_mul,Matrix.mul_smul,smul_eq_mul,mon]
  ring

theorem integral (W : State n m) :
    (∑ a : Labels (Fin n), defect (eval W (z a)) (eval W (z a))) =
      (Fintype.card (Labels (Fin n)):ℂ) *
        (total W - ∑ i, defect (piece W i i) (piece W i i)) := by
  let F (i j k l) := defect (piece W i j) (piece W k l)
  have he : (∑ a : Labels (Fin n), ∑ i, ∑ j, ∑ k, ∑ l, mon j i k l a * F i j k l) =
      ∑ i, ∑ j, ∑ k, ∑ l, (∑ a : Labels (Fin n), mon j i k l a) * F i j k l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  simp only [expand]
  rw [he]
  simp only [Design.flip,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp [ite_and,ite_mul,Finset.sum_ite_irrel,← Finset.mul_sum,mul_sub,mul_add,total,F]

theorem piece_pos {W : State n m} (hw : IsProductPositive W) (i : Fin n) :
    (piece W i i).PosSemidef := by
  simpa [eval,Pi.single_apply,ite_mul,mul_ite,ite_smul,apply_ite (star : ℂ → ℂ)]
    using psd hw (Pi.single i (1:ℂ))

theorem axes {W : State n m} (hw : IsProductPositive W) :
    ∑ i, (defect (piece W i i) (piece W i i)).re ≤ (total W).re := by
  have h := Finset.sum_nonneg (s:=Finset.univ) fun (a : Labels (Fin n)) _ => pos_defect (psd hw (z a))
  rw [← Complex.re_sum,integral] at h
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
    Complex.sub_re,Complex.re_sum] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by positivity))

end Compress
end OpenQuantumProblem15

end

/- OQP15.CompressPair -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact
variable {n m : ℕ}

noncomputable def marg2 (W : State n m) :=
  ∑ i, ∑ j, (piece W i j).trace * (piece W j i).trace

theorem marg_swap (W : State n m) :
    (∑ i, ∑ j, (piece W i i * piece W j j).trace) = marg2 (rev W) := by
  simp only [marg2,Matrix.trace,Matrix.diag,Matrix.mul_apply,piece,rev,
    Prod.swap_prod_mk,Finset.sum_mul,Finset.mul_sum]
  let F (i j : Fin n) (k l : Fin m) := W (i,k) (i,l) * W (j,l) (j,k)
  change (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = ∑ k, ∑ l, ∑ j, ∑ i, F i j k l
  rw [Finset.sum_comm]
  have he (j) : (∑ i, ∑ k, ∑ l, F i j k l) = ∑ k, ∑ l, ∑ i, F i j k l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp only [he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem square (W : State n m) :
    (∑ i, ∑ j, (piece W i j * piece W j i).trace) = (W*W).trace := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,piece,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem total_eq (W : State n m) :
    total W = W.trace^2 - (W*W).trace + marg2 W - marg2 (rev W) := by
  have ht : (∑ i, (piece W i i).trace) = W.trace := by
    simp [Matrix.trace,piece,Fintype.sum_prod_type]
  simp only [total,defect,Finset.sum_sub_distrib,marg_swap,square]
  have he : (∑ i, ∑ j, (piece W i i).trace * (piece W j j).trace) = W.trace^2 := by
    rw [← ht,pow_two,Finset.sum_mul_sum]
  rw [he]
  change W.trace^2 - _ + (marg2 W - _) = _
  ring

theorem paired (W : State n m) :
    total W + total (rev W) = 2*(W.trace^2 - (W*W).trace) := by
  have ht : (rev W).trace = W.trace :=
    (Equiv.prodComm _ _).sum_comp (fun i => W i i)
  have he : (rev W*rev W).trace = (W*W).trace := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,rev]
    apply Fintype.sum_equiv (Equiv.prodComm _ _)
    intro i
    exact (Equiv.prodComm _ _).sum_comp (fun j => W i.swap j * W j i.swap)
  have hr : rev (rev W) = W := rfl
  rw [total_eq,total_eq,hr,ht,he]
  ring

theorem total_nonneg {W : State n m} (hw : IsProductPositive W) : 0 ≤ (total W).re :=
  (Finset.sum_nonneg fun i _ => pos_defect (piece_pos hw i)).trans (axes hw)

theorem slice_bound {W : State n m} (hw : IsProductPositive W) (ht : W.trace = 1)
    (i : Fin n) :
    (defect (piece W i i) (piece W i i)).re ≤ 2*(1-(W*W).trace.re) := by
  have hh := congrArg Complex.re (paired W)
  rw [ht,one_pow] at hh
  norm_num [Complex.mul_re] at hh
  have h := (Finset.single_le_sum (s:=Finset.univ)
    (f:=fun i => (defect (piece W i i) (piece W i i)).re)
    (fun j _ => pos_defect (piece_pos hw j)) (Finset.mem_univ i)).trans (axes hw)
  linarith only [hh,h,total_nonneg (rev_bp hw)]

end Compress
end OpenQuantumProblem15

end

/- OQP15.LocalUnitary -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem column_of_ne (i : ι) (x : ι → ℂ) (hx : star x ⬝ᵥ x = 1) (hi : x i ≠ 1) :
    ∃ U ∈ Matrix.unitaryGroup ι ℂ, ∀ j, U j i = x j := by
  let e : ι → ℂ := Pi.single i 1
  let v := e-x
  let T := vecMulVec v (star v)
  let c := (1-star (x i))⁻¹
  have he : star e ⬝ᵥ e = 1 := by simp [e,dotProduct,Pi.single_apply,apply_ite (star : ℂ → ℂ)]
  have he' : star e ⬝ᵥ x = x i := by
    simp [e,dotProduct,Pi.single_apply,apply_ite (star : ℂ → ℂ),ite_mul]
  have he'' : star x ⬝ᵥ e = star (x i) := by
    simp [e,dotProduct,Pi.single_apply,mul_ite]
  have hn : star v ⬝ᵥ v = 2 - x i - star (x i) := by
    rw [show v = e-x from rfl,star_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,
      he,he',he'',hx]
    ring
  have ht : T * T = (2 - x i - star (x i)) • T := by
    ext j k : 2
    rw [← hn]
    simp only [Matrix.mul_apply,T,vecMulVec_apply,dotProduct,Matrix.smul_apply,smul_eq_mul,
      Pi.star_apply,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hs : star T = T := (posSemidef_vecMulVec_self_star v).isHermitian.eq
  have h0 := sub_ne_zero.mpr (Ne.symm hi)
  have h1 : 1-star (x i) ≠ 0 := by simpa using star_ne_zero.mpr h0
  have hcc : c * (star c * (2-x i-star (x i))) = c + star c := by
    simp only [c,star_inv₀,star_sub,star_one,star_star]
    field_simp
    ring
  refine ⟨1-c • T,?_,?_⟩
  · rw [Matrix.mem_unitaryGroup_iff,star_sub,star_one,star_smul,hs,
      sub_mul,one_mul,mul_sub,mul_one,Matrix.smul_mul,Matrix.mul_smul,ht,
      smul_smul,smul_smul]
    rw [show c * star c * (2 - x i - star (x i)) = c + star c by rw [mul_assoc,hcc],add_smul]
    abel
  intro j
  have hv : star (v i) = 1-star (x i) := by simp [v,e]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,T,vecMulVec_apply,Pi.star_apply,hv]
  rw [mul_left_comm,show c * (1-star (x i)) = 1 from inv_mul_cancel₀ h1,mul_one]
  rw [show (1 : Matrix ι ι ℂ) j i = e j by simp [e,Matrix.one_apply,Pi.single_apply]]
  change e j - (e j - x j) = x j
  abel

theorem column (i : ι) (x : ι → ℂ) (hx : star x ⬝ᵥ x = 1) :
    ∃ U ∈ Matrix.unitaryGroup ι ℂ, ∀ j, U j i = x j := by
  by_cases hi : x i = 1
  · have hh : star (-x) ⬝ᵥ (-x) = 1 := by simp [hx]
    obtain ⟨U,hu,he⟩ := column_of_ne i (-x) hh (by simp [hi]; norm_num)
    exact ⟨-U,by simpa [mem_unitaryGroup_iff] using hu,fun j => by simp [he]⟩
  exact column_of_ne i x hx hi

end Compress
end OpenQuantumProblem15

end

/- OQP15.CompressRotate -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ}

theorem local_bp {W : State n m} (hw : IsProductPositive W)
    (U : Matrix (Fin n) (Fin n) ℂ) :
    let V := U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
    IsProductPositive (Vᴴ * W * V) := by
  let V := U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  change IsProductPositive (Vᴴ * W * V)
  refine ⟨?_,?_⟩
  · rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,
      hw.1.eq,conjTranspose_conjTranspose,Matrix.mul_assoc]
  intro a b
  let x := Pair.prod a b
  have he : V *ᵥ x = Pair.prod (U *ᵥ a) b := by
    funext ⟨i,j⟩
    simp [V,x,Pair.prod,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,
      mul_ite,ite_mul,Finset.sum_mul,mul_assoc]
  change 0 ≤ (star x ⬝ᵥ ((Vᴴ * W * V) *ᵥ x)).re
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    ← star_mulVec,he]
  exact hw.2 _ _

theorem rotated {W : State n m} (hw : IsProductPositive W) (ht : W.trace = 1)
    (i : Fin n) (x : Fin n → ℂ) (hx : star x ⬝ᵥ x = 1) :
    (defect (eval W x) (eval W x)).re ≤ 2*(1-(W*W).trace.re) := by
  obtain ⟨U,hu,hc⟩ := column i x hx
  let V := U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  have hv : Vᴴ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff]
    change Vᴴ * (Vᴴ)ᴴ = 1
    have hh : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hu
    rw [conjTranspose_conjTranspose]
    unfold V
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,hh,
      Matrix.one_mul,one_kronecker_one]
  let T := Vᴴ * W * V
  have he : T = Vᴴ * W * star Vᴴ := by
    change T = Vᴴ * W * (Vᴴ)ᴴ
    rw [conjTranspose_conjTranspose]
  have ht' : T.trace = 1 := by
    rw [he,trace_mul_cycle,mem_unitaryGroup_iff'.mp hv,one_mul,ht]
  have hs : piece T i i = eval W x := by
    ext a b : 2
    simp [piece,T,V,eval,Matrix.mul_apply,conjTranspose_apply,Fintype.sum_prod_type,
      Matrix.one_apply,hc,mul_ite,ite_mul,apply_ite (star : ℂ → ℂ),Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hh := slice_bound (W:=T) (local_bp hw U) ht' i
  rw [hs,he,Bridge.trace_conj_mul_conj hv] at hh
  exact hh

end Compress
end OpenQuantumProblem15

end
