module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.JointBase
public import OQP15V3.RankTwoBase
public import OQP15V3.Band

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.JointTest
open PurityContact Blocks MinorCost GurvitsBarnum.Contr Finset
variable {n m : ℕ} {R W : State n m} {o : Fin n} {b : Fin m}

noncomputable def reflM (v : Vec n m) (k : ℝ) :=
  (1 : State n m) - k • vecMulVec v (star v)

theorem reflH (v : Vec n m) (k : ℝ) : (reflM v k).IsHermitian :=
  isHermitian_one.sub ((posSemidef_vecMulVec_self_star v).isHermitian.smul
    (show IsSelfAdjoint k from star_trivial _))

theorem reflU (v : Vec n m) (k : ℝ) (hk : k*vn v^2 = 2) :
    reflM v k ∈ unitaryGroup _ ℂ := by
  let P := vecMulVec v (star v)
  have he : P*P = vn v^2 • P := by
    unfold P
    rw [mul_vecMulVec,dy,self_ip,smul_vecMulVec]
    ext i j : 2
    exact Complex.real_smul.symm
  apply mem_unitaryGroup_iff'.mpr
  rw [star_eq_conjTranspose,(reflH v k).eq]
  change (1-k • P)*(1-k • P) = 1
  rw [sub_mul,one_mul,mul_sub,mul_one,Matrix.smul_mul,Matrix.mul_smul,he,smul_smul k (vn v^2),
    hk,two_smul,smul_add]
  abel

theorem reflFix (v : Vec n m) (k : ℝ) (p : Slot n m) (h : v p=0) :
    reflM v k *ᵥ axis p = axis p := by
  rw [reflM,sub_mulVec,one_mulVec,smul_mulVec,dy,flip_ip,axis_ip,h,star_zero,zero_smul,smul_zero,
    sub_zero]

theorem reflection (p : Slot n m) (y : Vec n m) (l : ℝ) (hl : 0 < l)
    (hy : y p=(l:ℂ)) (hn : 0 < vn y) :
    ∃ U ∈ unitaryGroup (Slot n m) ℂ, U *ᵥ axis p = (-(vn y)⁻¹:ℝ) • y ∧
      ∀ q, q ≠ p → y q=0 → U *ᵥ axis q = axis q := by
  let t := vn y
  let v := y + t • axis p
  let k := (t*(l+t))⁻¹
  have ht : 0 < t := hn
  have h0 : ip (axis p) y = (l:ℂ) := (axis_ip p y).trans hy
  have h1 : ip y (axis p) = (l:ℂ) := by
    rw [flip_ip,h0,Complex.star_def,Complex.conj_ofReal]
  have h2 : ip (axis p) (axis p)=1 := (axis_ip _ _).trans (by simp [axis])
  have he : vn v^2 = 2*t*(l+t) := by
    rw [vn_sq]
    unfold v
    unfold ip at h0 h1 h2
    rw [star_add,star_smul,star_trivial t]
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
      h0,h1,h2,Complex.real_smul,Complex.add_re,Complex.re_ofReal_mul,Complex.ofReal_re,
      Complex.one_re,← vn_sq]
    unfold t
    ring
  have h3 : ip v (axis p) = (↑(l+t):ℂ) := by
    unfold ip v
    rw [star_add,star_smul,star_trivial t,add_dotProduct,smul_dotProduct]
    unfold ip at h1 h2
    rw [h1,h2,Complex.real_smul,mul_one,Complex.ofReal_add]
  refine ⟨reflM v k,reflU _ _ ?_,?_,?_⟩
  · rw [he]; unfold k; field_simp
  · rw [reflM,sub_mulVec,one_mulVec,smul_mulVec,dy,h3]
    rw [show (↑(l+t):ℂ) • v = (l+t) • v by
      funext i; exact Complex.real_smul.symm]
    rw [smul_smul,show k*(l+t)=t⁻¹ by unfold k; field_simp]
    unfold v
    rw [smul_add,inv_smul_smul₀ ht.ne',neg_smul]
    abel
  intro q hq h
  exact reflFix _ _ _ (by simp [v,h,axis,hq])

end OpenQuantumProblem15.JointTest
