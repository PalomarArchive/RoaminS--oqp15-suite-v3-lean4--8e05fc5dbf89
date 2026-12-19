module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.JointTarget
public import OQP15V3.JointReflection
public import OQP15V3.RankTwoBase
public import OQP15V3.Band

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15.JointTest
open PurityContact Blocks MinorCost GurvitsBarnum.Contr Finset
variable {n m : ℕ} {R W : State n m} {o : Fin n} {b : Fin m}

theorem change_entry (R U : State n m) (p q : Slot n m) :
    (Uᴴ * R * U) p q = ip (U *ᵥ axis p) (R *ᵥ (U *ᵥ axis q)) := by
  rw [ip,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec]
  change _ = ip (axis p) _
  rw [axis_ip,axis_apply]

theorem house (hr : R.PosSemidef) {H : ℝ} (h : 0 ≤ H) (hR : F2 (err R (o,b)) ≤ H^2) :
    ∃ U ∈ unitaryGroup (Slot n m) ℂ,
      crossed (Uᴴ*R*U) o b = crossed R o b ∧
      (1+H)*val (Uᴴ*R*U) (o,b) ≤ (1+H)*val R (o,b)-vn (ff R o b)^2 := by
  let y := target R o b H
  have he : vn y^2 = (1+H)^2+vn (ff R o b)^2 := target_size R o b H
  have ht : 0 < vn y := by nlinarith [vn_nonneg y,sq_nonneg (vn (ff R o b))]
  obtain ⟨U,hu,hc,hf⟩ := reflection _ y (1+H) (by positivity) (target_head R o b H) ht
  refine ⟨U,hu,?_,?_⟩
  · unfold crossed
    refine congrArg Real.sqrt (sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_)
    have h1 := (mem_erase.mp hi).1
    have h2 := (mem_erase.mp hj).1
    rw [change_entry,hf (o,j) (by simp [h2]) (by simp [y,target,axis,ff,h2]),
      hf (i,b) (by simp [h1]) (by simp [y,target,axis,ff,h1]),axis_ip,axis_apply]
  have hp := target_pay hr h hR
  change (ip y (R *ᵥ y)).re ≤ _ at hp
  have hv := direct_le hr h hR
  have hk : val (Uᴴ*R*U) (o,b) = (vn y^2)⁻¹*(ip y (R *ᵥ y)).re := by
    rw [val,change_entry,hc,ip,star_smul,star_trivial (-(vn y)⁻¹),mulVec_smul,
      smul_dotProduct,dotProduct_smul,Complex.real_smul,Complex.real_smul,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul,← mul_assoc,← sq,neg_sq,inv_pow]
    rfl
  rw [hk]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
  rw [mul_left_comm _ (1+H),← mul_assoc (vn y^2),
    mul_inv_cancel₀ (pow_ne_zero _ ht.ne'),one_mul]
  have hl := mul_nonneg (sq_nonneg (vn (ff R o b))) (sub_nonneg.mpr hv)
  rw [he]
  linarith only [hl,mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+H by positivity)]

theorem joint (hr : R.PosSemidef)
    (ha : ∀ U ∈ unitaryGroup (Slot n m) ℂ, IsPPT (U * R * star U))
    (t D H : ℝ) (hd : (Fintype.card (Slot n m):ℝ)=t+1)
    (ht : R.trace.re=t) (hq : (R*R).trace.re=D+t)
    (hh : 0 ≤ H) (he : D+2*val R (o,b)=H^2) :
    direct R o b ^ 2 + crossed R o b ^ 2 ≤ (1+H)*val R (o,b) := by
  have hR := (norm_err hd hr.isHermitian ht hq (o,b)).trans he
  obtain ⟨U,hu,hc,hp⟩ := house hr hh hR.le
  let T := Uᴴ*R*U
  have hU : Uᴴ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff]
    change Uᴴ * (Uᴴ)ᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact mem_unitaryGroup_iff'.mp hu
  have hT : (partialTranspose T).PosSemidef := by
    have h := ha Uᴴ hU
    rw [star_eq_conjTranspose,conjTranspose_conjTranspose] at h
    exact h
  have ht' : (partialTranspose T).trace.re=t := by
    rw [pt_tr]
    unfold T
    rw [trace_mul_cycle,show U*Uᴴ=1 from mem_unitaryGroup_iff.mp hu,one_mul,ht]
  have hq' : (partialTranspose T*partialTranspose T).trace.re=D+t := by
    rw [pt_trace_pair]
    unfold T
    have e : star Uᴴ = U := conjTranspose_conjTranspose _
    have h : (Uᴴ*R*star Uᴴ*(Uᴴ*R*star Uᴴ)).trace=(R*R).trace := by
      rw [Bridge.trace_conj_mul_conj hU]
    rw [e] at h
    rw [h,hq]
  have hle : val T (o,b) ≤ val R (o,b) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1+H by positivity)
    exact hp.trans (sub_le_self _ (sq_nonneg _))
  have hL : F2 (err (partialTranspose T) (o,b)) ≤ H^2 := by
    rw [norm_err hd hT.isHermitian ht' hq',pt_diag,← he]
    linarith
  have hf := direct_le hT hh hL
  rw [ff_sz hT.isHermitian,direct_pt,pt_diag] at hf
  unfold T at hf
  rw [hc] at hf
  rw [ff_sz hr.isHermitian] at hp
  linarith

end OpenQuantumProblem15.JointTest
