module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.NormalFilter

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15

namespace NormalStep
open PurityContact PPTStep
variable {n : ℕ}

noncomputable def cut (i : Fin (n+1)) : Matrix (Fin n) (Fin (n+1)) ℂ :=
  fun k l => if i.succAbove k=l then 1 else 0

noncomputable def fill (i : Fin (n+1)) (s : Column (n+1)) :
    Matrix (Fin (n+1)) (Fin n) ℂ :=
  fun l k => (if l=i.succAbove k then 1 else 0) - (if l=i then star (s (i.succAbove k)) else 0)

theorem cut_fill (i : Fin (n+1)) (s : Column (n+1)) :
    cut i * fill i s = 1 := by
  ext j k : 2
  simp [Matrix.mul_apply,cut,fill,ite_mul,Fin.succAbove_ne,Matrix.one_apply]

theorem fill_cut (i : Fin (n+1)) (s : Column (n+1)) (hi : s i=1) (j k : Fin (n+1)) :
    (fill i s*cut i)ᴴ j k=(if j=k then 1 else 0)-(if k=i then s j else 0) := by
  by_cases hj : j=i
  · subst j
    by_cases hk : k=i
    · subst k
      simp [Matrix.mul_apply,cut,Fin.succAbove_ne,hi]
    · simp [Matrix.mul_apply,cut,Fin.succAbove_ne,hk,Ne.symm hk]
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
  by_cases hk : k=i <;>
    simp [Matrix.mul_apply,cut,fill,mul_ite,hk,Fin.ne_succAbove,eq_comm]

theorem fix_image {R : State 2 (n+1)} (hr : R.IsHermitian) (i : Fin (n+1))
    (s : Column (n+1)) (hi : s i=1) (h : ∀ a, R *ᵥ Pair.prod a s=0) :
    tensor (fill i s)*tensor (cut i)*R=R := by
  have he (u k v) : piece R s u k v=0 := by
    have hh := congrFun (h (Pi.single k 1)) (u,v)
    rw [piece_prod] at hh
    fin_cases k <;> simpa using hh
  have hg : R*tensor ((fill i s*cut i)ᴴ)=R := by
    ext ⟨u,v⟩ ⟨k,l⟩ : 2
    have hh := he u k v
    unfold piece at hh
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [tensor,kronecker_apply,fill_cut i s hi]
    by_cases hl : l=i <;>
      simp [Matrix.one_apply,
        hl,ite_mul,mul_ite,mul_sub,Finset.sum_sub_distrib,hh]
  have hw := congrArg conjTranspose hg
  rw [conjTranspose_mul,hr.eq,tensor,conjTranspose_kronecker,conjTranspose_one,
    conjTranspose_conjTranspose] at hw
  rw [tensor_mul]
  exact hw

theorem shrink {R : State 2 (n+1)} (hr : R.PosSemidef) (hs : IsPPT R) (hne : R ≠ 0)
    {b : Column (n+1)} (hb : b ≠ 0) (hk : ∀ a, R *ᵥ Pair.prod a b=0)
    (ih : ∀ D : State 2 n, D.PosSemidef → IsPPT D → D ≠ 0 → Shared D) : Shared R := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
  change b i ≠ 0 at hi
  let s := (b i)⁻¹ • b
  have hp : s i=1 := inv_mul_cancel₀ hi
  have hu (a : Fin 2 → ℂ) : R *ᵥ Pair.prod a s=0 := by
    have he : Pair.prod a s=(b i)⁻¹ • Pair.prod a b := by
      funext j
      simp [s,Pair.prod,mul_left_comm]
    rw [he,mulVec_smul,hk,smul_zero]
  have hf := fix_image hr.isHermitian i s hp hu
  have hg : tensor (adj (fill i s))*tensor (adj (cut i))*partialTranspose R =
      partialTranspose R := by
    have he : adj (fill i s)=fill i (star s) := by
      ext l k : 2
      by_cases hl : l=i <;> by_cases hj : l=i.succAbove k <;> simp [fill,adj,hl,hj]
    have he' : adj (cut i)=cut i := by
      ext k l : 2
      by_cases hl : i.succAbove k=l <;> simp [cut,adj,hl]
    rw [he,he']
    exact fix_image hs.isHermitian i (star s) (by simp [hp]) (fun a => transfer hs (hu a))
  apply lift_shared (cut_fill i s) hf hg
  apply ih (filterBy (cut i) R) (hr.mul_mul_conjTranspose_same _)
  · rw [IsPPT,filter_pt]
    exact hs.mul_mul_conjTranspose_same _
  · intro hz
    have he := restore hr.isHermitian hf
    rw [hz,filterBy,Matrix.mul_zero,Matrix.zero_mul] at he
    exact hne he.symm

end NormalStep
end OpenQuantumProblem15
