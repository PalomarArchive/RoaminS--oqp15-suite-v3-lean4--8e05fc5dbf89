module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.RankContact
public import OQP15V3.Pivot

@[expose] public section

/- OQP15.RankAdd -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ}

theorem add0 (W : State n m) (a b x y z) :
    L W (a+z) b x y = L W a b x y + L W z b x y := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Pair.prod,Pi.add_apply,star_add,star_mul,
    add_mul,Finset.sum_add_distrib]

theorem scale0 (W : State n m) (a b x y) (t : ℂ) :
    L W (t • a) b x y = star t * L W a b x y := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Pair.prod,Pi.smul_apply,smul_eq_mul,star_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem add1 (W : State n m) (a b x y z) :
    L W a (b+z) x y = L W a b x y + L W a z x y := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Pair.prod,Pi.add_apply,star_add,star_mul,
    mul_add,add_mul,Finset.sum_add_distrib]

theorem add2 (W : State n m) (a b x y z) :
    L W a b (x+z) y = L W a b x y + L W a b z y := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Pair.prod,Pi.add_apply,
    mul_add,add_mul,Finset.sum_add_distrib]

theorem scale2 (W : State n m) (a b x y) (t : ℂ) :
    L W a b (t • x) y = t * L W a b x y := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Pair.prod,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem add3 (W : State n m) (a b x y z) :
    L W a b x (y+z) = L W a b x y + L W a b x z := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Pair.prod,Pi.add_apply,
    mul_add,Finset.sum_add_distrib]

theorem alternative {X : Type*} [Add X] (P Q : X → Prop)
    (hp : ∀ x y, P (x+y) → P y → P x)
    (hq : ∀ x y, Q (x+y) → Q x → Q y)
    (h : ∀ x, P x ∨ Q x) : (∀ x, P x) ∨ ∀ x, Q x := by
  by_cases ha : ∀ x, P x
  · exact Or.inl ha
  push Not at ha
  obtain ⟨x,hx⟩ := ha
  right
  intro y
  by_contra hy
  exact (h (x+y)).elim (fun e => hx (hp x y e ((h y).resolve_right hy)))
    (fun e => hy (hq x y e ((h x).resolve_left hx)))

theorem uniform_choice {X Y : Type*} [Add X] [Add Y] (A B : X → Y → ℂ)
    (ha : ∀ x z y, A (x+z) y = A x y + A z y)
    (hb : ∀ x z y, B (x+z) y = B x y + B z y)
    (hc : ∀ x y z, A x (y+z) = A x y + A x z)
    (hd : ∀ x y z, B x (y+z) = B x y + B x z)
    (h : ∀ x y, A x y = 0 ∨ B x y = 0) : (∀ x y, A x y = 0) ∨ ∀ x y, B x y = 0 := by
  apply alternative (fun x => ∀ y, A x y = 0) (fun x => ∀ y, B x y = 0)
  · intro x z hx hz y
    simpa only [ha,hz,add_zero] using hx y
  · intro x z hx hz y
    simpa only [hb,hz,zero_add] using hx y
  intro x
  apply alternative _ _ _ _ (h x)
  · intro y z hy hz
    simpa only [hc,hz,add_zero] using hy
  · intro y z hy hz
    simpa only [hd,hz,zero_add] using hy

end Compress
end OpenQuantumProblem15

end

/- OQP15.Centered -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ} {W : State n m} {a x : Fin n → ℂ} {b : Fin m → ℂ}

theorem centered_gram (hw : IsProductPositive W) (ht : W.trace = 1)
    (he : (W*W).trace.re = 1) (hc : L W a b a b ≠ 0) (hx : L W a b x b = 0)
    (y : Fin m → ℂ) :
    ∀ t : ℂ, L W a b a b*(star t*t)* L W (x+t • a) y (x+t • a) y =
      norm2 (star t*L W a b x y+t*L W x b a y+star t*t*L W a b a y) := by
  have hh := gram' hw ht he b a x
  rw [hx,zero_mul] at hh
  have hz := (mul_eq_zero.mp hh).resolve_left hc
  have hh' := gram hw ht he x b y
  rw [hz,zero_mul] at hh'
  have hu : L W x b x y = 0 :=
    (mul_eq_zero.mp hh'.symm).elim id (fun e => star_eq_zero.mp e)
  have hv : L W x b a b = 0 := by rw [← adj hw.1,hx,star_zero]
  intro t
  have hp := gram hw ht he (x+t • a) b y
  have e1 : L W (x+t • a) b (x+t • a) b = L W a b a b*(star t*t) := by
    simp only [add0,add2,scale0,scale2,hx,hv,hz]
    ring
  have e2 : L W (x+t • a) b (x+t • a) y =
      star t*L W a b x y+t*L W x b a y+star t*t*L W a b a y := by
    simp only [add0,add2,scale0,scale2,hu]
    ring
  rw [e1,e2] at hp
  exact hp

theorem centered_split (hw : IsProductPositive W) (ht : W.trace = 1)
    (he : (W*W).trace.re = 1) (hc : L W a b a b ≠ 0) (hx : L W a b x b = 0)
    (y : Fin m → ℂ) :
    (L W a b a b * L W x y x y = norm2 (L W a b x y) ∧ L W x b a y = 0) ∨
    (L W a b a b * L W x y x y = norm2 (L W x b a y) ∧ L W a b x y = 0) := by
  apply scalar_split _ _ _ _ _ (L W x y a y) _ (gram hw ht he a b y)
  intro t
  rw [← centered_gram hw ht he hc hx y t,adj hw.1]
  simp only [add0,add2,scale0,scale2]
  ring

end Compress
end OpenQuantumProblem15

end

/- OQP15.RankExtend -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ} {W : State n m} {a x : Fin n → ℂ} {b : Fin m → ℂ}

theorem extend_gram (hw : IsProductPositive W) (ht : W.trace = 1)
    (he : (W*W).trace.re = 1) (hc : L W a b a b ≠ 0) (hx : L W a b x b = 0)
    (y : Fin m → ℂ) (t : ℂ) :
    (L W x b a y = 0 → L W a b a b * L W (x+t • a) y (x+t • a) y =
      norm2 (L W a b (x+t • a) y)) ∧
    (L W a b x y = 0 → L W a b a b * L W (x+t • a) y (x+t • a) y =
      norm2 (L W (x+t • a) b a y)) := by
  by_cases hz : t = 0
  · rw [hz,zero_smul,add_zero]
    rcases centered_split hw ht he hc hx y with ⟨eq,h⟩|⟨eq,h⟩
    · exact ⟨fun _ => eq, fun hu => by rw [eq,hu,h]⟩
    · exact ⟨fun hu => by rw [eq,hu,h],fun _ => eq⟩
  have hn := mul_ne_zero (star_ne_zero.mpr hz) hz
  have hf := centered_gram hw ht he hc hx y t
  constructor
  · intro hb
    apply mul_left_cancel₀ hn
    rw [add2 W a b,scale2]
    rw [hb] at hf
    simp only [norm2,star_add,star_mul,star_star,star_zero] at hf ⊢
    linear_combination hf
  · intro ha
    apply mul_left_cancel₀ hn
    rw [add0 W x b,scale0]
    rw [ha] at hf
    simp only [norm2,star_add,star_mul,star_star,star_zero] at hf ⊢
    linear_combination hf

theorem dichotomy (hw : IsProductPositive W) (ht : W.trace = 1)
    (he : (W*W).trace.re = 1) (hc : L W a b a b ≠ 0) :
    (∀ x y, L W a b a b * L W x y x y = norm2 (L W a b x y)) ∨
    (∀ x y, L W a b a b * L W x y x y = norm2 (L W x b a y)) := by
  let t (x) := L W a b x b / L W a b a b
  let f (x) := x + (-t x) • a
  have hf (x) : L W a b (f x) b = 0 := by
    unfold f t
    rw [add2,scale2,neg_mul,div_mul_cancel₀ _ hc,add_neg_cancel]
  have hg (x) : f x + t x • a = x := by simp [f,add_assoc]
  have ha (x z) : f (x+z) = f x + f z := by
    unfold f t
    rw [add2,add_div,neg_add,add_smul]
    abel
  have hd := uniform_choice (fun x y => L W (f x) b a y) (fun x y => L W a b (f x) y)
    (by intros; rw [ha,add0]) (by intros; rw [ha,add2]) (by intros; rw [add3])
    (by intros; rw [add3]) (fun x y => (centered_split hw ht he hc (hf x) y).imp And.right And.right)
  rcases hd with h|h
  · left
    intro x y
    simpa only [hg] using (extend_gram hw ht he hc (hf x) y (t x)).1 (h x y)
  · right
    intro x y
    simpa only [hg] using (extend_gram hw ht he hc (hf x) y (t x)).2 (h x y)

end Compress
end OpenQuantumProblem15

end

/- OQP15.RankPolar -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ}

theorem scale1 (W : State n m) (a b x y) (t : ℂ) :
    L W a (t • b) x y = star t * L W a b x y := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Pair.prod,Pi.smul_apply,smul_eq_mul,star_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem scale3 (W : State n m) (a b x y) (t : ℂ) :
    L W a b x (t • y) = t * L W a b x y := by
  simp only [L,dotProduct,mulVec,Pi.star_apply,Pair.prod,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem isolate (u v : ℂ) (h : u+v=0) (g : Complex.I*u+star Complex.I*v=0) : u=0 := by
  rw [Complex.star_def,Complex.conj_I] at g
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2:ℂ) ≠ 0) Complex.I_ne_zero)
  linear_combination Complex.I*h + g

def axis {r : ℕ} (i : Fin r) : Fin r → ℂ := Pi.single i 1

theorem entry (W : State n m) (i j k l) :
    L W (axis i) (axis j) (axis k) (axis l) = W (i,j) (k,l) := by
  simp [L,axis,dotProduct,Matrix.mulVec,Pair.prod,Fintype.sum_prod_type,
    Pi.single_apply,ite_mul,mul_ite,apply_ite (star : ℂ → ℂ)]

theorem determined {W : State n m} (h : ∀ x y, L W x y x y = 0) : W = 0 := by
  have hp (a x y) : L W a y x y = 0 := by
    apply isolate _ (L W x y a y)
    · simpa only [add0,add2,h a y,h x y,zero_add,add_zero,add_comm] using h (a+x) y
    · simpa only [add0,add2,scale0,scale2,h a y,h x y,mul_zero,zero_add,add_zero,add_comm] using
        h (a + Complex.I • x) y
  have hq (a b x y) : L W a b x y = 0 := by
    apply isolate _ (L W a y x b)
    · simpa only [add1,add3,hp a x b,hp a x y,zero_add,add_zero,add_comm] using hp a x (b+y)
    · simpa only [add1,add3,scale1,scale3,hp a x b,hp a x y,mul_zero,zero_add,add_zero,add_comm] using
        hp a x (b + Complex.I • y)
  ext ⟨i,j⟩ ⟨k,l⟩ : 2
  exact (entry W i j k l).symm.trans (hq _ _ _ _)

theorem transpose_L (W : State n m) (a b x y) :
    L (partialTranspose W) a b x y = L W a (star y) x (star b) := by
  simp only [L,Pair.prod,partialTranspose,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Pi.star_apply,star_mul,star_star,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

end Compress
end OpenQuantumProblem15

end

/- OQP15.RankClassify -/
section

open scoped Matrix Kronecker ComplexOrder
open Matrix
namespace OpenQuantumProblem15
namespace Compress
open PurityContact

variable {n m : ℕ}

theorem dyad_L (z : Vec n m) (x y) :
    L (vecMulVec z (star z)) x y x y = norm2 (star (Pair.prod x y) ⬝ᵥ z) := by
  simp only [L,norm2,Matrix.mulVec,dotProduct,Pi.star_apply,vecMulVec_apply,
    star_sum,star_mul,star_star,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem recover {W : State n m} {a : Fin n → ℂ} {b : Fin m → ℂ} {c : ℂ}
    (hc : 0 ≤ c) (hn : c ≠ 0)
    (h : ∀ x y, c * L W x y x y = norm2 (L W x y a b)) : ∃ v : Vec n m, W = vecMulVec v (star v) := by
  let z := W *ᵥ Pair.prod a b
  have eq : c • W = vecMulVec z (star z) := by
    apply sub_eq_zero.mp
    apply determined
    intro x y
    have e : L (c • W - vecMulVec z (star z)) x y x y =
        c * L W x y x y - L (vecMulVec z (star z)) x y x y := by
      simp only [L,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    rw [e,dyad_L,h]
    exact sub_self _
  have hi := (Complex.nonneg_iff.mp hc).2
  have ee : c = (c.re:ℂ) := Complex.ext rfl hi.symm
  let r : ℂ := (Real.sqrt c.re : ℂ)⁻¹
  have er : r * star r = c⁻¹ := by
    simp only [r,star_inv₀,Complex.star_def,Complex.conj_ofReal,← sq,inv_pow,
      ← Complex.ofReal_pow,Real.sq_sqrt (Complex.nonneg_iff.mp hc).1,← ee]
  refine ⟨r • z,?_⟩
  have hw : W = c⁻¹ • vecMulVec z (star z) := by
    rw [← eq,smul_smul,inv_mul_cancel₀ hn,one_smul]
  rw [hw,← er]
  ext i j : 2
  simp only [vecMulVec_apply,Matrix.smul_apply,Pi.star_apply,Pi.smul_apply,smul_eq_mul,star_mul]
  ring

theorem classify {W : State n m} (hw : IsProductPositive W) (ht : W.trace = 1)
    (he : (W*W).trace.re = 1) : (∃ v : Vec n m, W = vecMulVec v (star v)) ∨
    ∃ v : Vec n m, partialTranspose W = vecMulVec v (star v) := by
  obtain ⟨⟨i,j⟩,hij⟩ : ∃ k, W k k ≠ 0 := by
    by_contra! h
    simp [Matrix.trace,Matrix.diag,h] at ht
  let a := axis i
  let b := axis j
  have hn : L W a b a b ≠ 0 := by rwa [show L W a b a b = _ from entry W i j i j]
  have hc : 0 ≤ L W a b a b := by
    refine Complex.nonneg_iff.mpr ⟨hw.2 a b,?_⟩
    have hi := congrArg Complex.im (adj hw.1 a b a b)
    simp only [Complex.star_def,Complex.conj_im] at hi
    linarith
  rcases dichotomy hw ht he hn with h|h
  · left
    apply recover (a:=a) (b:=b) hc hn
    intro x y
    rw [h,← adj hw.1 a b x y,norm2,norm2,star_star,mul_comm]
  · right
    apply recover (a:=a) (b:=star b) hc hn
    intro x y
    rw [transpose_L,transpose_L,star_star,h]

end Compress
end OpenQuantumProblem15

end
