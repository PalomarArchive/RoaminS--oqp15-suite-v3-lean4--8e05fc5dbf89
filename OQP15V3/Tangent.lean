module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.Classify

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace PurityContact
variable {n m : ℕ}

def bad (n m : ℕ) : Set (State n m × State n m) :=
  {p | IsDensityMatrix p.1 ∧ IsAbsolutelyPPT p.1 ∧ IsProductPositive p.2 ∧
    p.2.trace.re = 1 ∧ (p.2*p.1).trace.re < 0}

theorem compact_bad : IsCompact (closure (bad n m)) := by
  apply (compact_box.prod compact_box).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (compact_box.prod compact_box).isClosed
  exact fun _ h => ⟨density_box h.1,bp_box h.2.2.1 h.2.2.2.1⟩

theorem limits {p : State n m × State n m} (hp : p ∈ closure (bad n m)) :
    IsDensityMatrix p.1 ∧ IsAbsolutelyPPT p.1 ∧ IsProductPositive p.2 ∧
    p.2.trace.re = 1 ∧ (p.2*p.1).trace.re ≤ 0 := by
  have h : IsClosed {q : State n m × State n m | IsDensityMatrix q.1 ∧
      IsAbsolutelyPPT q.1 ∧ IsProductPositive q.2 ∧ q.2.trace.re = 1 ∧
      (q.2*q.1).trace.re ≤ 0} :=
    (closed_density.preimage continuous_fst).inter ((closed_appt.preimage continuous_fst).inter
      ((closed_bp.preimage continuous_snd).inter
        ((isClosed_eq (Complex.continuous_re.comp (cont_trace.comp continuous_snd))
          continuous_const).inter (isClosed_le (Complex.continuous_re.comp
            (cont_trace.comp (continuous_snd.mul continuous_fst))) continuous_const))))
  refine closure_minimal ?_ h hp
  intro q e
  exact ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1,e.2.2.2.2.le⟩

end PurityContact
end OpenQuantumProblem15
/- OQP15.SchurFace -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact
open Compress

variable {n m : ℕ}

noncomputable def form (W : State n m) (v : Vec n m) := star v ⬝ᵥ W *ᵥ v

theorem form_real {W : State n m} (hw : W.IsHermitian) (v : Vec n m) :
    star (W *ᵥ v) ⬝ᵥ v = form W v ∧ form W v = ((form W v).re : ℂ) := by
  have ha : star (W *ᵥ v) ⬝ᵥ v = form W v := by
    rw [star_mulVec,hw.eq,← dotProduct_mulVec]
    rfl
  have hb : star (form W v) = form W v := by
    rw [← ha]
    simp only [dotProduct,star_sum,star_mul,Pi.star_apply,star_star]
    exact ha.symm
  have hi := congrArg Complex.im hb
  simp only [Complex.star_def,Complex.conj_im] at hi
  exact ⟨ha,Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)⟩

noncomputable def cut (W : State n m) (v : Vec n m) :=
  (form W v).re • W - vecMulVec (W *ᵥ v) (star (W *ᵥ v))

theorem dyad_vec (z v : Vec n m) :
    vecMulVec z (star z) *ᵥ v = (star z ⬝ᵥ v) • z := by
  ext i
  simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem cut_properties {W R : State n m} {v : Vec n m}
    (hw : IsProductPositive W) (hr : R.PosSemidef) (hg : (W*R).trace.re < 0)
    (hp : 0 < (form W v).re) :
    (cut W v).IsHermitian ∧ (cut W v) *ᵥ v = 0 ∧ (cut W v * R).trace.re < 0 ∧
    ∀ x y, star (W *ᵥ v) ⬝ᵥ Pair.prod x y = 0 → 0 ≤ (L (cut W v) x y x y).re := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (hw.1.smul (show IsSelfAdjoint (form W v).re from star_trivial _)).sub (posSemidef_vecMulVec_self_star _).isHermitian
  · obtain ⟨ha,hb⟩ := form_real hw.1 v
    rw [cut,sub_mulVec,smul_mulVec,dyad_vec,ha,hb,Complex.ofReal_re,← Complex.coe_smul,sub_self]
  · have hh := (Complex.nonneg_iff.mp (hr.dotProduct_mulVec_nonneg (W *ᵥ v))).1
    rw [cut,Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,
      trace_mul_comm (vecMulVec _ _),mul_vecMulVec,trace_vecMulVec,dotProduct_comm,
      Complex.sub_re,Complex.real_smul,Complex.re_ofReal_mul]
    exact sub_neg.mpr ((mul_neg_of_pos_of_neg hp hg).trans_le hh)
  · intro x y he
    rw [L,cut,sub_mulVec,dyad_vec,he,zero_smul,sub_zero,smul_mulVec,dotProduct_smul,
      Complex.real_smul,Complex.re_ofReal_mul]
    exact mul_nonneg hp.le (hw.2 x y)

end PurityContact
end OpenQuantumProblem15

end

/- OQP15.Tangent -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact
open Compress
variable {n m : ℕ}

noncomputable def skew (z : Vec n m) (x : Fin n → ℂ) (b y : Fin m → ℂ) :=
  (star z ⬝ᵥ Pair.prod x b) • y - (star z ⬝ᵥ Pair.prod x y) • b

theorem skew_zero (z : Vec n m) (x b y) : star z ⬝ᵥ Pair.prod x (skew z x b y) = 0 := by
  have hh : Pair.prod x (skew z x b y) =
      (star z ⬝ᵥ Pair.prod x b) • Pair.prod x y - (star z ⬝ᵥ Pair.prod x y) • Pair.prod x b := by
    ext
    simp only [Pair.prod,skew,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hh,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    mul_comm,sub_self]

def tangentSet (v : Vec n m) : Set ((State n m × State n m) × State n m) :=
  {p | p.2.IsHermitian ∧ p.2 *ᵥ v = 0 ∧ (p.2 * p.1.1).trace.re ≤ 0 ∧
    (∃ i j, ‖p.2 i j‖ = 1) ∧ ∀ x b y,
      0 ≤ (form p.2 (Pair.prod x (skew (p.1.2 *ᵥ v) x b y))).re}

theorem continuous_vec {α : Type*} [TopologicalSpace α]
    {W : α → State n m} {u : α → Vec n m} (hw : Continuous W) (hu : Continuous u) :
    Continuous (fun t => W t *ᵥ u t) := by
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun j _ =>
    (hw.matrix_elem i j).mul ((continuous_apply j).comp hu)

theorem continuous_dot {α : Type*} [TopologicalSpace α]
    {u w : α → Vec n m} (hu : Continuous u) (hw : Continuous w) :
    Continuous (fun t => star (u t) ⬝ᵥ w t) :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hu).star.mul ((continuous_apply i).comp hw)

theorem closed_tangent (v : Vec n m) : IsClosed (tangentSet v) := by
  let T := (State n m × State n m) × State n m
  have hc : Continuous (fun p : T => p.2) := continuous_snd
  have hd : Continuous (fun p : T => p.1.1) := continuous_fst.comp continuous_fst
  have h1 : IsClosed {p : T | p.2 *ᵥ v = 0} :=
    isClosed_eq (continuous_vec hc (continuous_const (y:=v))) continuous_const
  have h2 : IsClosed {p : T | (p.2 * p.1.1).trace.re ≤ 0} :=
    isClosed_le (Complex.continuous_re.comp (cont_trace.comp (hc.mul hd))) continuous_const
  have h3 : IsClosed {p : T | ∃ i j, ‖p.2 i j‖ = 1} := by
    simp only [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
      isClosed_eq (hc.matrix_elem i j).norm continuous_const
  suffices h4 : IsClosed {p : T | ∀ x b y,
      0 ≤ (form p.2 (Pair.prod x (skew (p.1.2 *ᵥ v) x b y))).re} from
    (closed_herm.preimage hc).inter (h1.inter (h2.inter (h3.inter h4)))
  refine closed_all fun x => closed_all fun b => closed_all fun y => ?_
  have hz : Continuous (fun p : T => p.1.2 *ᵥ v) :=
    continuous_vec (continuous_snd.comp continuous_fst) continuous_const
  have hs : Continuous (fun p : T => skew (p.1.2 *ᵥ v) x b y) :=
    ((continuous_dot hz continuous_const).smul continuous_const).sub
      ((continuous_dot hz continuous_const).smul continuous_const)
  have ha : Continuous (fun p : T => Pair.prod x (skew (p.1.2 *ᵥ v) x b y)) :=
    continuous_pi fun i => continuous_const.mul ((continuous_apply i.2).comp hs)
  exact isClosed_le continuous_const (Complex.continuous_re.comp
    (continuous_dot ha (continuous_vec hc ha)))

end PurityContact
end OpenQuantumProblem15

end

/- OQP15.TangentNorm -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact

variable {n m : ℕ}

theorem normalize_entry {H : State n m} (hn : H ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ t • H ∈ box n m ∧ ∃ i j, ‖(t • H) i j‖ = 1 := by
  obtain ⟨i,j,hij⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra! h
    exact hn (Matrix.ext fun i j => h i j)
  let f (p : (Fin n × Fin m) × (Fin n × Fin m)) := ‖H p.1 p.2‖
  obtain ⟨⟨a,b⟩,_,h⟩ := Finset.exists_max_image Finset.univ f
    ⟨(i,j),Finset.mem_univ _⟩
  have hp : 0 < ‖H a b‖ := (norm_pos_iff.mpr hij).trans_le (h _ (Finset.mem_univ (i,j)))
  refine ⟨‖H a b‖⁻¹, inv_pos.mpr hp,?_,a,b,?_⟩
  · intro k _ l _
    rw [Metric.mem_closedBall,dist_zero_right,Matrix.smul_apply,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
    exact (inv_mul_le_iff₀ hp).mpr (by rw [mul_one]; exact h (k,l) (Finset.mem_univ _))
  · rw [Matrix.smul_apply,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_cancel₀ hp.ne']

theorem tangent_exists {W R : State n m} {v : Vec n m}
    (hw : IsProductPositive W) (hr : R.PosSemidef) (hg : (W*R).trace.re < 0)
    (hp : 0 < (form W v).re) :
    ∃ H ∈ box n m, ((R,W),H) ∈ tangentSet v := by
  obtain ⟨hh,hz,hn,hp'⟩ := cut_properties hw hr hg hp
  obtain ⟨t,ht,hb,hs⟩ := normalize_entry (H:=cut W v) (by
    intro he
    simp [he] at hn)
  refine ⟨_,hb,hh.smul (show IsSelfAdjoint t from star_trivial _),?_,?_,hs,?_⟩
  · rw [smul_mulVec,hz,smul_zero]
  · rw [Matrix.smul_mul,trace_smul,Complex.real_smul,Complex.re_ofReal_mul]
    exact (mul_neg_of_pos_of_neg ht hn).le
  · intro x b y
    rw [form,smul_mulVec,dotProduct_smul,Complex.real_smul,Complex.re_ofReal_mul]
    exact mul_nonneg ht.le (hp' _ _ (skew_zero _ _ _ _))

end PurityContact
end OpenQuantumProblem15

end

/- OQP15.TangentLimit -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact

variable {n m : ℕ}

def detected (n m : ℕ) : Set (State n m × State n m) :=
  {p | IsDensityMatrix p.1 ∧ IsProductPositive p.2 ∧
    p.2.trace.re = 1 ∧ (p.2*p.1).trace.re < 0}

theorem tangent_limit {R W : State n m}
    (hp : (R,W) ∈ closure (detected n m)) {v : Vec n m}
    (hv : 0 < (form W v).re) : ∃ H, ((R,W),H) ∈ tangentSet v := by
  let S := (box n m ×ˢ box n m) ×ˢ box n m
  have hc : IsCompact S := (compact_box.prod compact_box).prod compact_box
  let U := {p : State n m × State n m | 0 < (form p.2 v).re}
  have ho : IsOpen U := isOpen_lt continuous_const
    (Complex.continuous_re.comp ((cont_form v).comp continuous_snd))
  have hi : (R,W) ∈ closure (U ∩ detected n m) :=
    ho.inter_closure (show (R,W) ∈ U ∩ closure (detected n m) from ⟨hv,hp⟩)
  have he : closure (U ∩ detected n m) ⊆ Prod.fst '' (S ∩ tangentSet v) := by
    refine closure_minimal ?_ ((hc.inter_right (closed_tangent v)).image continuous_fst).isClosed
    rintro ⟨A,B⟩ ⟨hu,ha,hb,ht,hg⟩
    obtain ⟨H,hh,hh'⟩ := tangent_exists hb ha.1 hg (v:=v) hu
    exact ⟨((A,B),H),⟨⟨⟨density_box ha,bp_box hb ht⟩,hh⟩,hh'⟩,rfl⟩
  obtain ⟨⟨p,H⟩,⟨_,hh⟩,heq⟩ := he hi
  change p = (R,W) at heq
  subst p
  exact ⟨H,hh⟩

end PurityContact
end OpenQuantumProblem15

end

/- OQP15.TangentPT -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact

variable {n m : ℕ}

theorem pt_trace_pair (W R : State n m) :
    (partialTranspose W * partialTranspose R).trace = (W*R).trace := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,partialTranspose,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]

theorem pt_detected {R W : State n m} (hp : (R,W) ∈ closure (bad n m)) :
    (partialTranspose R,partialTranspose W) ∈ closure (detected n m) := by
  let f (p : State n m × State n m) := (partialTranspose p.1,partialTranspose p.2)
  have hc : Continuous f :=
    (cont_pt.comp continuous_fst).prodMk (cont_pt.comp continuous_snd)
  refine (show closure (bad n m) ⊆ f ⁻¹' closure (detected n m) from ?_) hp
  refine closure_minimal ?_ (isClosed_closure.preimage hc)
  rintro ⟨A,B⟩ ⟨ha,hp',hb,ht,hg⟩
  apply subset_closure
  have hpa : IsPPT A := by simpa using hp' 1 (Submonoid.one_mem _)
  have hh : IsProductPositive (partialTranspose B) := by
    refine ⟨?_,fun a b => ?_⟩
    · ext i j : 2
      exact hb.1.apply (i.1,j.2) (j.1,i.2)
    · change 0 ≤ (Compress.L (partialTranspose B) a b a b).re
      rw [Compress.transpose_L]
      exact hb.2 _ _
  refine ⟨⟨hpa,ha.2⟩,hh,ht,?_⟩
  change (partialTranspose B * partialTranspose A).trace.re < 0
  rwa [pt_trace_pair]

end PurityContact
end OpenQuantumProblem15

end

/- OQP15.TangentReduction -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace PurityContact

variable {n m : ℕ}

def FaceSupport (v : Vec n m) (H : State n m) :=
  H.IsHermitian ∧ H *ᵥ v = 0 ∧ H.trace.re ≤ 0 ∧ H ≠ 0 ∧
  ∀ x b y, 0 ≤ (form H (Pair.prod x (skew v x b y))).re


end PurityContact
end OpenQuantumProblem15
end
end
