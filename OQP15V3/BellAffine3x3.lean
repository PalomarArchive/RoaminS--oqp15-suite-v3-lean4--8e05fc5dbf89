module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3.BellWeyl3x3

@[expose] public section

open scoped Matrix Kronecker ComplexOrder
open Matrix

namespace OpenQuantumProblem15.Bell3

/-! ### Explicit Algebraic `SL(2, 3)` Action & Affine Plane Combinatorics on `𝔽_3^2` -/

/-- The 4 affine directions in `𝔽_3^2`: `(0,1), (1,0), (1,1), (1,2)`. -/
def dirVec : Fin 4 → Fin 3 × Fin 3 := ![(0, 1), (1, 0), (1, 1), (1, 2)]

/-- Affine line `L(d, c) = {q ∈ 𝔽_3^2 | d.1 * q.1 + d.2 * q.2 = c}`. -/
def affLine (d : Fin 4) (c : Fin 3) : Finset (Fin 3 × Fin 3) :=
  Finset.univ.filter fun q => (dirVec d).1 * q.1 + (dirVec d).2 * q.2 = c

/-- The 8 linear maps in `SL(2, 3)` sending `(1, 0)` to all 8 nonzero vectors of `𝔽_3^2`. -/
def linOp (k : Fin 8) : Equiv.Perm (Fin 3 × Fin 3) :=
  match k with
  | 0 => Equiv.refl _
  | 1 => fourierEquiv
  | 2 => fourierEquiv.trans shearEquiv
  | 3 => (fourierEquiv.trans shearEquiv).trans shearEquiv
  | 4 => fourierEquiv.trans fourierEquiv
  | 5 => (fourierEquiv.trans fourierEquiv).trans fourierEquiv
  | 6 => ((fourierEquiv.trans fourierEquiv).trans fourierEquiv).trans shearEquiv
  | 7 => (((fourierEquiv.trans fourierEquiv).trans fourierEquiv).trans shearEquiv).trans shearEquiv

theorem bellDiagSep_linOp (k : Fin 8) {c : Fin 3 × Fin 3 → ℝ} (h : bellDiagSep c) :
    bellDiagSep (fun q => c ((linOp k).symm q)) := by
  fin_cases k
  · exact h
  · exact bellDiagSep_fourier h
  · simpa only [linOp, Equiv.symm_trans_apply] using
      bellDiagSep_shear (bellDiagSep_fourier h)
  · simpa only [linOp, Equiv.symm_trans_apply] using
      bellDiagSep_shear (bellDiagSep_shear (bellDiagSep_fourier h))
  · simpa only [linOp, Equiv.symm_trans_apply] using
      bellDiagSep_fourier (bellDiagSep_fourier h)
  · simpa only [linOp, Equiv.symm_trans_apply] using
      bellDiagSep_fourier (bellDiagSep_fourier (bellDiagSep_fourier h))
  · simpa only [linOp, Equiv.symm_trans_apply] using
      bellDiagSep_shear
        (bellDiagSep_fourier (bellDiagSep_fourier (bellDiagSep_fourier h)))
  · simpa only [linOp, Equiv.symm_trans_apply] using
      bellDiagSep_shear (bellDiagSep_shear
        (bellDiagSep_fourier (bellDiagSep_fourier (bellDiagSep_fourier h))))

/-- Full `ASL(2, 3)` element `q ↦ linOp k (S^r q) + (da, db)`. -/
def affOp (da db : Fin 3) (k : Fin 8) (r : Fin 3) : Equiv.Perm (Fin 3 × Fin 3) :=
  let s : Equiv.Perm (Fin 3 × Fin 3) :=
    match r with
    | 0 => Equiv.refl _
    | 1 => shearEquiv
    | 2 => shearEquiv.trans shearEquiv
  (s.trans (linOp k)).trans (transEquiv da db)

theorem bellDiagSep_affOp (da db : Fin 3) (k : Fin 8) (r : Fin 3)
    {c : Fin 3 × Fin 3 → ℝ} (h : bellDiagSep c) :
    bellDiagSep (fun q => c ((affOp da db k r).symm q)) := by
  have hs : bellDiagSep (fun q => c (((match r with
      | 0 => Equiv.refl _
      | 1 => shearEquiv
      | 2 => shearEquiv.trans shearEquiv : Equiv.Perm (Fin 3 × Fin 3))).symm q)) := by
    fin_cases r
    · exact h
    · exact bellDiagSep_shear h
    · simpa only [Equiv.symm_trans_apply] using bellDiagSep_shear (bellDiagSep_shear h)
  have hl := bellDiagSep_linOp k hs
  have ht := bellDiagSep_trans da db hl
  simpa only [affOp, Equiv.symm_trans_apply] using ht

def lineAffDa (d : Fin 4) (c : Fin 3) : Fin 3 := if d = 0 then 0 else c
def lineAffDb (d : Fin 4) (c : Fin 3) : Fin 3 := if d = 0 then c else 0
def lineAffK (d : Fin 4) : Fin 8 := ⟨d.val, by omega⟩

private theorem line_affOp_spec (d : Fin 4) (c : Fin 3) (q : Fin 3 × Fin 3) :
    ((affOp (lineAffDa d c) (lineAffDb d c) (lineAffK d) 0).symm q).2 = 0 ↔
      q ∈ affLine d c := by
  revert d c q; decide

/-- Every affine line sum of `bellWeights W` is nonnegative. -/
theorem line_sum_nonneg {W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ}
    (hW : IsProductPositive W) (d : Fin 4) (c : Fin 3) :
    0 ≤ ∑ q ∈ affLine d c, bellWeights W q := by
  let e := affOp (lineAffDa d c) (lineAffDb d c) (lineAffK d) 0
  have hsep := bellDiagSep_affOp (lineAffDa d c) (lineAffDb d c) (lineAffK d) 0 bellDiagSep_line0
  have hnn := bellDiagSep_nonneg hW hsep
  have hEq : ∑ q : Fin 3 × Fin 3, (if (e.symm q).2 = 0 then (3 : ℝ) else 0) * bellWeights W q =
      3 * ∑ q ∈ affLine d c, bellWeights W q := by
    calc ∑ q : Fin 3 × Fin 3, (if (e.symm q).2 = 0 then (3 : ℝ) else 0) * bellWeights W q
        = ∑ q : Fin 3 × Fin 3, if q ∈ affLine d c then 3 * bellWeights W q else 0 :=
          Finset.sum_congr rfl fun q _ => by
            by_cases hq : q ∈ affLine d c
            · simp [e, (line_affOp_spec d c q).mpr hq, hq]
            · simp [e, (line_affOp_spec d c q).not.mpr hq, hq]
      _ = ∑ q ∈ Finset.univ.filter (· ∈ affLine d c), 3 * bellWeights W q :=
          (Finset.sum_filter _ _).symm
      _ = ∑ q ∈ affLine d c, 3 * bellWeights W q := by
          congr 1; ext q; simp
      _ = 3 * ∑ q ∈ affLine d c, bellWeights W q := (Finset.mul_sum _ _ _).symm
  linarith

/-- Explicit index `k : Fin 8` such that `linOp k (1, 0) = v` for any nonzero `v ∈ 𝔽_3^2`. -/
def linIdxOfVec : Fin 3 × Fin 3 → Fin 8
  | (1, 0) => 0
  | (0, 1) => 1
  | (2, 1) => 2
  | (1, 1) => 3
  | (2, 0) => 4
  | (0, 2) => 5
  | (1, 2) => 6
  | (2, 2) => 7
  | (0, 0) => 0

/-- Direction of the line `affOp da db k 0` applied to `b = 0`. -/
def lineDirOfLin : Fin 8 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 0
  | 5 => 1
  | 6 => 2
  | 7 => 3

/-- Every pair `q1 ≠ q2` is the image of `{(1,0), (2,0)}` under an explicit `affOp`. -/
private theorem pair_affOp_spec (q1 q2 : Fin 3 × Fin 3) (hne : q1 ≠ q2) :
    let q3 : Fin 3 × Fin 3 := (-(q1.1 + q2.1), -(q1.2 + q2.2))
    let v : Fin 3 × Fin 3 := (q1.1 - q3.1, q1.2 - q3.2)
    let k : Fin 8 := linIdxOfVec v
    let d : Fin 4 := lineDirOfLin k
    let c : Fin 3 := (dirVec d).1 * q3.1 + (dirVec d).2 * q3.2
    let e := affOp q3.1 q3.2 k 0
    e (1, 0) = q1 ∧ e (2, 0) = q2 ∧
      ∀ q : Fin 3 × Fin 3, (e.symm q).2 = 0 ↔ q ∈ affLine d c := by
  revert q1 q2 hne; decide

/-- Every pair of distinct Bell labels has weight sum `≥ -1/3` (`PROOF_v76 §1`). -/
theorem pair_sum_ge_neg_third {W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ}
    (hW : IsProductPositive W) (hWtr : W.trace.re = 1)
    {q1 q2 : Fin 3 × Fin 3} (hne : q1 ≠ q2) :
    -(1 / 3 : ℝ) ≤ bellWeights W q1 + bellWeights W q2 := by
  let q3 : Fin 3 × Fin 3 := (-(q1.1 + q2.1), -(q1.2 + q2.2))
  let v : Fin 3 × Fin 3 := (q1.1 - q3.1, q1.2 - q3.2)
  let k : Fin 8 := linIdxOfVec v
  let d : Fin 4 := lineDirOfLin k
  let c : Fin 3 := (dirVec d).1 * q3.1 + (dirVec d).2 * q3.2
  let e := affOp q3.1 q3.2 k 0
  obtain ⟨h1, h2, hline⟩ := pair_affOp_spec q1 q2 hne
  have hsep := bellDiagSep_affOp q3.1 q3.2 k 0 bellDiagSep_pair0
  have hnn := bellDiagSep_nonneg hW hsep
  have hL := line_sum_nonneg hW d c
  have htot := bellWeights_sum hWtr
  have hEq :
      ∑ q : Fin 3 × Fin 3,
        (if (e.symm q).2 = 0 then (if (e.symm q).1 = 0 then (0 : ℝ) else 3) else 1) *
          bellWeights W q =
      3 * (bellWeights W q1 + bellWeights W q2) +
        (∑ q : Fin 3 × Fin 3, bellWeights W q) -
        ∑ q ∈ affLine d c, bellWeights W q := by
    have he1 : e.symm q1 = (1, 0) := (Equiv.symm_apply_eq e).mpr h1.symm
    have he2 : e.symm q2 = (2, 0) := (Equiv.symm_apply_eq e).mpr h2.symm
    have hq1 : q1 ∈ affLine d c := (hline q1).mp (by rw [he1])
    have hq2 : q2 ∈ affLine d c := (hline q2).mp (by rw [he2])
    have hsplit :
        (∑ q : Fin 3 × Fin 3, bellWeights W q) - ∑ q ∈ affLine d c, bellWeights W q =
          ∑ q : Fin 3 × Fin 3, (if q ∈ affLine d c then (0 : ℝ) else 1) * bellWeights W q := by
      have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun q => q ∈ affLine d c)
        (fun q => bellWeights W q)
      have h1' : Finset.univ.filter (fun q => q ∈ affLine d c) = affLine d c := by ext q; simp
      rw [h1'] at h
      have h2' : ∑ q ∈ Finset.univ.filter (fun q => q ∉ affLine d c), bellWeights W q =
          ∑ q : Fin 3 × Fin 3, (if q ∈ affLine d c then (0 : ℝ) else 1) * bellWeights W q := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
      linarith
    have hpair_eq : 3 * (bellWeights W q1 + bellWeights W q2) =
        ∑ q : Fin 3 × Fin 3, (if q = q1 ∨ q = q2 then (3 : ℝ) else 0) * bellWeights W q := by
      calc 3 * (bellWeights W q1 + bellWeights W q2)
          = 3 * ∑ q ∈ ({q1, q2} : Finset _), bellWeights W q := by rw [Finset.sum_pair hne]
        _ = ∑ q ∈ ({q1, q2} : Finset _), 3 * bellWeights W q := Finset.mul_sum _ _ _
        _ = ∑ q ∈ Finset.univ.filter (fun q => q = q1 ∨ q = q2), 3 * bellWeights W q := by
            congr 1; ext q; simp
        _ = ∑ q : Fin 3 × Fin 3, if q = q1 ∨ q = q2 then 3 * bellWeights W q else 0 :=
            Finset.sum_filter _ _
        _ = ∑ q : Fin 3 × Fin 3, (if q = q1 ∨ q = q2 then (3 : ℝ) else 0) * bellWeights W q :=
            Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    rw [add_sub_assoc, hsplit, hpair_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← add_mul]
    congr 1
    by_cases hq : q ∈ affLine d c
    · have hb0 : (e.symm q).2 = 0 := (hline q).mpr hq
      have hcase : q = q1 ∨ q = q2 ↔ (e.symm q).1 ≠ 0 := by
        constructor
        · rintro (hq1' | hq2')
          · have he1 : e.symm q1 = (1, 0) := (Equiv.symm_apply_eq e).mpr h1.symm
            rw [hq1', he1]; decide
          · have he2 : e.symm q2 = (2, 0) := (Equiv.symm_apply_eq e).mpr h2.symm
            rw [hq2', he2]; decide
        · intro ha
          have hpair : e.symm q = (1, 0) ∨ e.symm q = (2, 0) := by
            rcases h : e.symm q with ⟨x, y⟩
            rw [h] at hb0 ha; dsimp at hb0 ha; subst hb0
            fin_cases x
            · exact absurd rfl ha
            · exact Or.inl rfl
            · exact Or.inr rfl
          rcases hpair with hp | hp
          · left; exact ((Equiv.symm_apply_eq e).mp hp).trans h1
          · right; exact ((Equiv.symm_apply_eq e).mp hp).trans h2
      by_cases ha : (e.symm q).1 = 0
      · have hnot : ¬(q = q1 ∨ q = q2) := fun h => (hcase.mp h) ha
        simp [hb0, ha, hq, hnot]
      · have hyes : q = q1 ∨ q = q2 := hcase.mpr ha
        simp [hb0, ha, hq, hyes]
    · have hbn0 : (e.symm q).2 ≠ 0 := (hline q).not.mpr hq
      have hnot : ¬(q = q1 ∨ q = q2) := by rintro (rfl | rfl) <;> exact hq (by assumption)
      simp [hbn0, hq, hnot]
  linarith

/-- Explicit `SL(2, 3)` linear index `(k, r)` such that `affOp 0 0 k r` maps `(1, 0) ↦ v` and
`(0, 1) ↦ w` whenever `v.1 * w.2 - v.2 * w.1 = 1` in `Fin 3`. -/
private theorem sl23_basis (v w : Fin 3 × Fin 3) (hdet : v.1 * w.2 - v.2 * w.1 = 1) :
    ∃ (k : Fin 8) (r : Fin 3),
      affOp 0 0 k r (1, 0) = v ∧ affOp 0 0 k r (0, 1) = w ∧
      (∀ q : Fin 3 × Fin 3,
        affOp 0 0 k r q = (q.1 * v.1 + q.2 * w.1, q.1 * v.2 + q.2 * w.2)) := by
  revert v w hdet; decide

/-- Explicit linear map `k : Fin 8` mapping the line `b = 1` to any non-origin affine line `L(d, c)`. -/
def linIdxOfLine (d : Fin 4) (c : Fin 3) : Fin 8 :=
  match d, c with
  | 0, 1 => 0 | 0, 2 => 4
  | 1, 1 => 5 | 1, 2 => 1
  | 2, 1 => 6 | 2, 2 => 2
  | 3, 1 => 7 | 3, 2 => 3
  | _, _ => 0

/-- Explicit images of the 4 coordinate lines `b = 1, a = 0, a + b = 0, a + 2b = 0` under `linOp k`. -/
def tripleLineD2 (k : Fin 8) : Fin 4 :=
  match k with | 0 => 1 | 4 => 1 | _ => 0

def tripleLineD3 (k : Fin 8) : Fin 4 :=
  match k with | 0 => 2 | 4 => 2 | 1 => 3 | 5 => 3 | 2 => 1 | 6 => 1 | _ => 2

def tripleLineD4 (k : Fin 8) : Fin 4 :=
  match k with | 0 => 3 | 4 => 3 | 1 => 2 | 5 => 2 | 2 => 3 | 6 => 3 | _ => 1

/-- For any `(da, db)` and any non-origin shifted line `L(d, c)` (`c ≠ 0`), `affOp da db k 0`
maps the 4 coordinate lines to explicit affine lines. -/
private theorem triple_affOp_spec (da db : Fin 3) (d : Fin 4) (c : Fin 3) (hc : c ≠ 0) :
    let k := linIdxOfLine d c
    let e := affOp da db k 0
    let c1 := c + (dirVec d).1 * da + (dirVec d).2 * db
    let d2 := tripleLineD2 k
    let c2 := (dirVec d2).1 * da + (dirVec d2).2 * db
    let d3 := tripleLineD3 k
    let c3 := (dirVec d3).1 * da + (dirVec d3).2 * db
    let d4 := tripleLineD4 k
    let c4 := (dirVec d4).1 * da + (dirVec d4).2 * db
    (∀ q : Fin 3 × Fin 3, (e.symm q).2 = 1 ↔ q ∈ affLine d c1) ∧
    (∀ q : Fin 3 × Fin 3, (e.symm q).1 = 0 ↔ q ∈ affLine d2 c2) ∧
    (∀ q : Fin 3 × Fin 3, (e.symm q).1 + (e.symm q).2 = 0 ↔ q ∈ affLine d3 c3) ∧
    (∀ q : Fin 3 × Fin 3, (e.symm q).1 + 2 * (e.symm q).2 = 0 ↔ q ∈ affLine d4 c4) := by
  revert da db d c hc; decide

def capOriginQ (u v w : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (u.1 + v.1 + w.1, u.2 + v.2 + w.2)

def capOriginV (u v w : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  let q := capOriginQ u v w
  (-q.1, -q.2)

def capOriginW0 (u v w : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  let q := capOriginQ u v w
  let vv := capOriginV u v w
  if (u.1 - q.1, u.2 - q.2) ≠ (-vv.1, -vv.2) then (u.1 - q.1, u.2 - q.2)
  else (v.1 - q.1, v.2 - q.2)

def capOriginW (u v w : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  let vv := capOriginV u v w
  let w0 := capOriginW0 u v w
  if vv.1 * w0.2 - vv.2 * w0.1 = 1 then w0 else (-w0.1, -w0.2)

def isOriginCap (u v w : Fin 3 × Fin 3) : Bool :=
  u != (0, 0) && v != (0, 0) && w != (0, 0) &&
  u != v && u != w && v != w &&
  (u.1 + v.1, u.2 + v.2) != (0, 0) &&
  (u.1 + w.1, u.2 + w.2) != (0, 0) &&
  (v.1 + w.1, v.2 + w.2) != (0, 0) &&
  (u.1 + v.1 + w.1, u.2 + v.2 + w.2) != (0, 0)

def memQuadB (x q vv ww : Fin 3 × Fin 3) : Bool :=
  x == (q.1 + vv.1, q.2 + vv.2) || x == (q.1 - vv.1, q.2 - vv.2) ||
  x == (q.1 + ww.1, q.2 + ww.2) || x == (q.1 - ww.1, q.2 - ww.2)

def memFourB (x u v w : Fin 3 × Fin 3) : Bool :=
  x == (0, 0) || x == u || x == v || x == w

private theorem cap_origin_det (u v w : Fin 3 × Fin 3)
    (h : isOriginCap u v w = true) :
    (capOriginV u v w).1 * (capOriginW u v w).2 -
      (capOriginV u v w).2 * (capOriginW u v w).1 = 1 := by
  revert u v w h; decide

private theorem cap_origin_mem (u v w x : Fin 3 × Fin 3)
    (h : isOriginCap u v w = true) :
    memFourB x u v w = memQuadB x (capOriginQ u v w) (capOriginV u v w) (capOriginW u v w) := by
  revert u v w x h; decide

/-- Purely algebraic classification of 4-element caps in `𝔽_3^2`: if `S` has cardinality 4 and
contains no affine line, then with center `q0 = ∑ p ∈ S, p`, `S` equals `q0 + {±v, ±w}` for some
`v, w` with `det(v, w) = 1`. -/
private theorem cap_decomposition {S : Finset (Fin 3 × Fin 3)} (hS : S.card = 4)
    (hno : ∀ (d : Fin 4) (c : Fin 3), ¬ affLine d c ⊆ S) :
    ∃ (q0 v w : Fin 3 × Fin 3),
      v.1 * w.2 - v.2 * w.1 = 1 ∧
      S = {(q0.1 + v.1, q0.2 + v.2), (q0.1 - v.1, q0.2 - v.2),
           (q0.1 + w.1, q0.2 + w.2), (q0.1 - w.1, q0.2 - w.2)} := by
  -- Extract 4 distinct elements of `S`: `p1, p2, p3, p4`
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p1, hp1⟩ := hne
  have hc1 : (S.erase p1).card = 3 := by rw [Finset.card_erase_of_mem hp1, hS]
  obtain ⟨p2, hp2⟩ := Finset.card_pos.mp (show 0 < (S.erase p1).card by omega)
  have hc2 : ((S.erase p1).erase p2).card = 2 := by rw [Finset.card_erase_of_mem hp2, hc1]
  obtain ⟨p3, hp3⟩ := Finset.card_pos.mp (show 0 < ((S.erase p1).erase p2).card by omega)
  have hc3 : (((S.erase p1).erase p2).erase p3).card = 1 := by
    rw [Finset.card_erase_of_mem hp3, hc2]
  obtain ⟨p4, hp4_eq⟩ := Finset.card_eq_one.mp hc3
  have hS_eq : S = {p1, p2, p3, p4} := by
    ext x
    constructor
    · intro hx
      by_cases h1 : x = p1
      · simp [h1]
      · by_cases h2 : x = p2
        · simp [h2]
        · by_cases h3 : x = p3
          · simp [h3]
          · have h4 : x ∈ ({p4} : Finset _) := by
              rw [← hp4_eq]
              exact Finset.mem_erase.mpr ⟨h3, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩⟩
            simp [Finset.mem_singleton.mp h4]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h | h
      · rw [h]; exact hp1
      · rw [h]; exact (Finset.mem_erase.mp hp2).2
      · rw [h]; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hp3).2).2
      · rw [h]
        have hmem : p4 ∈ (((S.erase p1).erase p2).erase p3) := by rw [hp4_eq]; simp
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).2).2
  have h12 : p1 ≠ p2 := (Finset.mem_erase.mp hp2).1.symm
  have h13 : p1 ≠ p3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp3).2).1.symm
  have h23 : p2 ≠ p3 := (Finset.mem_erase.mp hp3).1.symm
  have hmem4 : p4 ∈ (((S.erase p1).erase p2).erase p3) := by rw [hp4_eq]; simp
  have h34 : p3 ≠ p4 := (Finset.mem_erase.mp hmem4).1.symm
  have h24 : p2 ≠ p4 := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem4).2).1.symm
  have h14 : p1 ≠ p4 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hmem4).2).2).1.symm
  rw [hS_eq] at hno ⊢
  have hthird (x y z : Fin 3 × Fin 3) (hxy : x ≠ y)
      (hcol : (x.1 + y.1 + z.1, x.2 + y.2 + z.2) = (0, 0)) :
      ∃ (dir : Fin 4) (k : Fin 3), affLine dir k = {x, y, z} := by
    have h0 : ∀ (u v : Fin 3 × Fin 3), v ≠ (0, 0) →
        ∃ (dir : Fin 4) (k : Fin 3),
          affLine dir k = {u, (u.1 + v.1, u.2 + v.2), (u.1 - v.1, u.2 - v.2)} := by decide
    obtain ⟨dir, k, hk⟩ := h0 x (y.1 - x.1, y.2 - x.2) (by
      intro h; apply hxy
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext (sub_eq_zero.mp h1).symm (sub_eq_zero.mp h2).symm)
    refine ⟨dir, k, ?_⟩
    rw [hk]
    have h1_eq : (x.1 + (y.1 - x.1), x.2 + (y.2 - x.2)) = y := by
      have h : ∀ a b : Fin 3, a + (b - a) = b := by decide
      exact Prod.ext (h _ _) (h _ _)
    have h2_eq : (x.1 - (y.1 - x.1), x.2 - (y.2 - x.2)) = z := by
      rcases Prod.mk.inj hcol with ⟨h1, h2⟩
      have h : ∀ a b c : Fin 3, a + b + c = 0 → a - (b - a) = c := by decide
      exact Prod.ext (h _ _ _ h1) (h _ _ _ h2)
    rw [h1_eq, h2_eq]
  have hne_123 : (p1.1 + p2.1 + p3.1, p1.2 + p2.2 + p3.2) ≠ (0, 0) := fun h => by
    obtain ⟨dir, k, hk⟩ := hthird p1 p2 p3 h12 h
    exact hno dir k (by rw [hk]; intro x hx; simp at hx ⊢; tauto)
  have hne_124 : (p1.1 + p2.1 + p4.1, p1.2 + p2.2 + p4.2) ≠ (0, 0) := fun h => by
    obtain ⟨dir, k, hk⟩ := hthird p1 p2 p4 h12 h
    exact hno dir k (by rw [hk]; intro x hx; simp at hx ⊢; tauto)
  have hne_134 : (p1.1 + p3.1 + p4.1, p1.2 + p3.2 + p4.2) ≠ (0, 0) := fun h => by
    obtain ⟨dir, k, hk⟩ := hthird p1 p3 p4 h13 h
    exact hno dir k (by rw [hk]; intro x hx; simp at hx ⊢; tauto)
  have hne_234 : (p2.1 + p3.1 + p4.1, p2.2 + p3.2 + p4.2) ≠ (0, 0) := fun h => by
    obtain ⟨dir, k, hk⟩ := hthird p2 p3 p4 h23 h
    exact hno dir k (by rw [hk]; intro x hx; simp at hx ⊢; tauto)
  let b' : Fin 3 × Fin 3 := (p2.1 - p1.1, p2.2 - p1.2)
  let c' : Fin 3 × Fin 3 := (p3.1 - p1.1, p3.2 - p1.2)
  let d' : Fin 3 × Fin 3 := (p4.1 - p1.1, p4.2 - p1.2)
  have hsub0 : ∀ x y : Fin 3, x - y = 0 → y = x := by decide
  have hsubinj : ∀ x y z : Fin 3, x - z = y - z → x = y := by decide
  have hb0 : b' ≠ (0, 0) := fun h => h12 (Prod.ext (hsub0 _ _ (Prod.mk.inj h).1)
    (hsub0 _ _ (Prod.mk.inj h).2))
  have hc0 : c' ≠ (0, 0) := fun h => h13 (Prod.ext (hsub0 _ _ (Prod.mk.inj h).1)
    (hsub0 _ _ (Prod.mk.inj h).2))
  have hd0 : d' ≠ (0, 0) := fun h => h14 (Prod.ext (hsub0 _ _ (Prod.mk.inj h).1)
    (hsub0 _ _ (Prod.mk.inj h).2))
  have hbc' : b' ≠ c' := fun h => h23 (Prod.ext (hsubinj _ _ _ (Prod.mk.inj h).1)
    (hsubinj _ _ _ (Prod.mk.inj h).2))
  have hbd' : b' ≠ d' := fun h => h24 (Prod.ext (hsubinj _ _ _ (Prod.mk.inj h).1)
    (hsubinj _ _ _ (Prod.mk.inj h).2))
  have hcd' : c' ≠ d' := fun h => h34 (Prod.ext (hsubinj _ _ _ (Prod.mk.inj h).1)
    (hsubinj _ _ _ (Prod.mk.inj h).2))
  have h3fin : ∀ x y z : Fin 3, x + y + z = (y - x) + (z - x) := by decide
  have h4fin : ∀ x y z w : Fin 3, y + z + w = (y - x) + (z - x) + (w - x) := by decide
  have hbc0 : (b'.1 + c'.1, b'.2 + c'.2) ≠ (0, 0) := by
    intro h; apply hne_123
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext ((h3fin p1.1 p2.1 p3.1).trans h1) ((h3fin p1.2 p2.2 p3.2).trans h2)
  have hbd0 : (b'.1 + d'.1, b'.2 + d'.2) ≠ (0, 0) := by
    intro h; apply hne_124
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext ((h3fin p1.1 p2.1 p4.1).trans h1) ((h3fin p1.2 p2.2 p4.2).trans h2)
  have hcd0 : (c'.1 + d'.1, c'.2 + d'.2) ≠ (0, 0) := by
    intro h; apply hne_134
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext ((h3fin p1.1 p3.1 p4.1).trans h1) ((h3fin p1.2 p3.2 p4.2).trans h2)
  have hbcd0 : (b'.1 + c'.1 + d'.1, b'.2 + c'.2 + d'.2) ≠ (0, 0) := by
    intro h; apply hne_234
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    exact Prod.ext ((h4fin p1.1 p2.1 p3.1 p4.1).trans h1) ((h4fin p1.2 p2.2 p3.2 p4.2).trans h2)
  have hvalid : isOriginCap b' c' d' = true := by
    simp [isOriginCap, hb0, hc0, hd0, hbc', hbd', hcd', hbc0, hbd0, hcd0, hbcd0]
  set q' := capOriginQ b' c' d'
  set vv := capOriginV b' c' d'
  set ww := capOriginW b' c' d'
  set q0 : Fin 3 × Fin 3 := (p1.1 + q'.1, p1.2 + q'.2)
  refine ⟨q0, vv, ww, cap_origin_det b' c' d' hvalid, ?_⟩
  ext x
  let x' : Fin 3 × Fin 3 := (x.1 - p1.1, x.2 - p1.2)
  have hshift_eq : ∀ y : Fin 3 × Fin 3, x = (p1.1 + y.1, p1.2 + y.2) ↔ x' = y := by
    intro y
    have hf : ∀ a b c : Fin 3, a = b + c ↔ a - b = c := by decide
    constructor
    · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext ((hf _ _ _).mp h1) ((hf _ _ _).mp h2)
    · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext ((hf _ _ _).mpr h1) ((hf _ _ _).mpr h2)
  have hshift_sub : ∀ y : Fin 3 × Fin 3, x = y ↔ x' = (y.1 - p1.1, y.2 - p1.2) := by
    intro y
    have hf : ∀ a b c : Fin 3, a = b ↔ a - c = b - c := by decide
    constructor
    · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext ((hf _ _ _).mp h1) ((hf _ _ _).mp h2)
    · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact Prod.ext ((hf _ _ _).mpr h1) ((hf _ _ _).mpr h2)
  have hp1_0 : (p1.1 - p1.1, p1.2 - p1.2) = (0, 0) := by
    have hf : ∀ a : Fin 3, a - a = 0 := by decide
    exact Prod.ext (hf _) (hf _)
  have hadd_p : ∀ (s : Fin 3 × Fin 3),
      (q0.1 + s.1, q0.2 + s.2) = (p1.1 + (q'.1 + s.1), p1.2 + (q'.2 + s.2)) := by
    intro s
    have hf : ∀ x y z : Fin 3, x + y + z = x + (y + z) := by decide
    exact Prod.ext (hf _ _ _) (hf _ _ _)
  have hsub_p : ∀ (s : Fin 3 × Fin 3),
      (q0.1 - s.1, q0.2 - s.2) = (p1.1 + (q'.1 - s.1), p1.2 + (q'.2 - s.2)) := by
    intro s
    have hf : ∀ x y z : Fin 3, x + y - z = x + (y - z) := by decide
    exact Prod.ext (hf _ _ _) (hf _ _ _)
  rw [hadd_p vv, hsub_p vv, hadd_p ww, hsub_p ww]
  simp only [Finset.mem_insert, Finset.mem_singleton, hshift_sub p1, hp1_0,
    hshift_sub p2, hshift_sub p3, hshift_sub p4,
    hshift_eq (q'.1 + vv.1, q'.2 + vv.2), hshift_eq (q'.1 - vv.1, q'.2 - vv.2),
    hshift_eq (q'.1 + ww.1, q'.2 + ww.2), hshift_eq (q'.1 - ww.1, q'.2 - ww.2)]
  have hmem := cap_origin_mem b' c' d' x' hvalid
  have hiff : memFourB x' b' c' d' = true ↔ memQuadB x' q' vv ww = true := by rw [hmem]
  simpa only [memFourB, memQuadB, Bool.or_eq_true, beq_iff_eq, or_assoc] using hiff

/-- Every 4-element subset `S ⊆ 𝔽_3^2` has weight sum `≥ -1/4` (`PROOF_v25 §7`). -/
theorem quad_sum_ge_neg_quarter {W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ}
    (hW : IsProductPositive W) (hWtr : W.trace.re = 1)
    {S : Finset (Fin 3 × Fin 3)} (hS : S.card = 4) :
    -(1 / 4 : ℝ) ≤ ∑ q ∈ S, bellWeights W q := by
  have htot := bellWeights_sum hWtr
  by_cases hline : ∃ (d : Fin 4) (c : Fin 3), affLine d c ⊆ S
  · -- Triple + singleton case!
    obtain ⟨d, c, hsub⟩ := hline
    have hLcard_all : ∀ (d : Fin 4) (c : Fin 3), (affLine d c).card = 3 := by decide
    have hLcard : (affLine d c).card = 3 := hLcard_all d c
    have hdiff_card : (S \ affLine d c).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hS, hLcard]
    obtain ⟨q0, hq0_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have hq0_in : q0 ∈ S \ affLine d c := by rw [hq0_eq]; simp
    have hq0_S : q0 ∈ S := (Finset.mem_sdiff.mp hq0_in).1
    have hq0_notL : q0 ∉ affLine d c := (Finset.mem_sdiff.mp hq0_in).2
    let c' : Fin 3 := c - (dirVec d).1 * q0.1 - (dirVec d).2 * q0.2
    have hc'_ne : c' ≠ 0 := by
      intro h0
      apply hq0_notL
      simp only [affLine, Finset.mem_filter, Finset.mem_univ, true_and]
      have hfin : ∀ a b c : Fin 3, c - a - b = 0 → a + b = c := by decide
      exact hfin _ _ _ h0
    let k := linIdxOfLine d c'
    let e := affOp q0.1 q0.2 k 0
    obtain ⟨hL1, hL2, hL3, hL4⟩ := triple_affOp_spec q0.1 q0.2 d c' hc'_ne
    have hc_back : c' + (dirVec d).1 * q0.1 + (dirVec d).2 * q0.2 = c := by
      have hfin : ∀ a b c : Fin 3, c - a - b + a + b = c := by decide
      exact hfin _ _ _
    rw [hc_back] at hL1
    let d1 := d; let c1 := c
    let d2 := tripleLineD2 k; let c2 := (dirVec d2).1 * q0.1 + (dirVec d2).2 * q0.2
    let d3 := tripleLineD3 k; let c3 := (dirVec d3).1 * q0.1 + (dirVec d3).2 * q0.2
    let d4 := tripleLineD4 k; let c4 := (dirVec d4).1 * q0.1 + (dirVec d4).2 * q0.2
    have htri (q : Fin 3 × Fin 3) : q ∈ S ↔ e.symm q = (0, 0) ∨ (e.symm q).2 = 1 := by
      have he0 : e.symm q = (0, 0) ↔ q = q0 := by
        rw [Equiv.symm_apply_eq]
        have : e (0, 0) = q0 := by
          have : ∀ (da db : Fin 3) (k : Fin 8), affOp da db k 0 (0, 0) = (da, db) := by decide
          exact this q0.1 q0.2 k
        rw [this, eq_comm]
      rw [he0, hL1]
      constructor
      · intro hq
        by_cases hL : q ∈ affLine d c
        · exact Or.inr hL
        · left
          have hm : q ∈ S \ affLine d c := Finset.mem_sdiff.mpr ⟨hq, hL⟩
          rw [hq0_eq] at hm
          exact Finset.mem_singleton.mp hm
      · rintro (rfl | hL)
        · exact hq0_S
        · exact hsub hL
    have hsep := bellDiagSep_affOp q0.1 q0.2 k 0 bellDiagSep_triple0
    have hnn := bellDiagSep_nonneg hW hsep
    have h1 := line_sum_nonneg hW d1 c1
    have h2 := line_sum_nonneg hW d2 c2
    have h3 := line_sum_nonneg hW d3 c3
    have h4 := line_sum_nonneg hW d4 c4
    have hEq :
        (∑ q : Fin 3 × Fin 3,
          (if (e.symm q).2 = 0 then (if (e.symm q).1 = 0 then (100 : ℝ) else 25)
            else if (e.symm q).2 = 1 then 126 else 10) * bellWeights W q) +
        15 * (∑ q ∈ affLine d2 c2, bellWeights W q) +
        15 * (∑ q ∈ affLine d3 c3, bellWeights W q) +
        15 * (∑ q ∈ affLine d4 c4, bellWeights W q) =
        120 * (∑ q ∈ S, bellWeights W q) +
        25 * (∑ q : Fin 3 × Fin 3, bellWeights W q) -
        4 * (∑ q ∈ affLine d1 c1, bellWeights W q) := by
      have hconv (T : Finset (Fin 3 × Fin 3)) (w0 : ℝ) :
          w0 * ∑ q ∈ T, bellWeights W q =
            ∑ q : Fin 3 × Fin 3, (if q ∈ T then w0 else 0) * bellWeights W q := by
        calc w0 * ∑ q ∈ T, bellWeights W q
            = ∑ q ∈ T, w0 * bellWeights W q := Finset.mul_sum _ _ _
          _ = ∑ q ∈ Finset.univ.filter (· ∈ T), w0 * bellWeights W q := by
              congr 1; ext q; simp
          _ = ∑ q : Fin 3 × Fin 3, if q ∈ T then w0 * bellWeights W q else 0 :=
              Finset.sum_filter _ _
          _ = ∑ q : Fin 3 × Fin 3, (if q ∈ T then w0 else 0) * bellWeights W q :=
              Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
      rw [hconv (affLine d2 c2) 15, hconv (affLine d3 c3) 15, hconv (affLine d4 c4) 15,
        hconv S 120, hconv (affLine d1 c1) 4, Finset.mul_sum]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hS_q := htri q
      have h1_q := hL1 q
      have h2_q := hL2 q
      have h3_q := hL3 q
      have h4_q := hL4 q
      dsimp only [d1, c1, d2, c2, d3, c3, d4, c4, e, k]
      simp only [hS_q, ← h1_q, ← h2_q, ← h3_q, ← h4_q, e, k]
      rcases (affOp q0.1 q0.2 (linIdxOfLine d c') 0).symm q with ⟨a, b⟩
      dsimp only
      fin_cases a <;> fin_cases b
      all_goals norm_num
      all_goals ring
    linarith
  · -- Cap case: no 3 points collinear!
    push Not at hline
    obtain ⟨q0, v, w, hdet, hS_eq⟩ := cap_decomposition hS hline
    obtain ⟨k, r, _, _, hlin⟩ := sl23_basis v w hdet
    let e := affOp q0.1 q0.2 k r
    have he_apply (p : Fin 3 × Fin 3) :
        e p = (q0.1 + (p.1 * v.1 + p.2 * w.1), q0.2 + (p.1 * v.2 + p.2 * w.2)) := by
      have hcomp : affOp q0.1 q0.2 k r p =
          ((affOp 0 0 k r p).1 + q0.1, (affOp 0 0 k r p).2 + q0.2) := by
        simp [affOp, transEquiv]
      change affOp q0.1 q0.2 k r p = _
      rw [hcomp, hlin p]
      have hcomm : ∀ x y : Fin 3, x + y = y + x := by decide
      exact Prod.ext (hcomm _ _) (hcomm _ _)
    have hcap (q : Fin 3 × Fin 3) : q ∈ S ↔
        ((e.symm q).1 = 0 ∧ (e.symm q).2 ≠ 0) ∨ ((e.symm q).2 = 0 ∧ (e.symm q).1 ≠ 0) := by
      rw [hS_eq]
      have hmem :
          q ∈ ({(q0.1 + v.1, q0.2 + v.2), (q0.1 - v.1, q0.2 - v.2),
                (q0.1 + w.1, q0.2 + w.2), (q0.1 - w.1, q0.2 - w.2)} : Finset _) ↔
          e.symm q = (1, 0) ∨ e.symm q = (2, 0) ∨ e.symm q = (0, 1) ∨ e.symm q = (0, 2) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, Equiv.symm_apply_eq, he_apply]
        have h10 : ∀ a x y : Fin 3, a + (1 * x + 0 * y) = a + x := by decide
        have h20 : ∀ a x y : Fin 3, a + (2 * x + 0 * y) = a - x := by decide
        have h01 : ∀ a x y : Fin 3, a + (0 * x + 1 * y) = a + y := by decide
        have h02 : ∀ a x y : Fin 3, a + (0 * x + 2 * y) = a - y := by decide
        have he10 : (q0.1 + (1 * v.1 + 0 * w.1), q0.2 + (1 * v.2 + 0 * w.2)) =
            (q0.1 + v.1, q0.2 + v.2) := Prod.ext (h10 _ _ _) (h10 _ _ _)
        have he20 : (q0.1 + (2 * v.1 + 0 * w.1), q0.2 + (2 * v.2 + 0 * w.2)) =
            (q0.1 - v.1, q0.2 - v.2) := Prod.ext (h20 _ _ _) (h20 _ _ _)
        have he01 : (q0.1 + (0 * v.1 + 1 * w.1), q0.2 + (0 * v.2 + 1 * w.2)) =
            (q0.1 + w.1, q0.2 + w.2) := Prod.ext (h01 _ _ _) (h01 _ _ _)
        have he02 : (q0.1 + (0 * v.1 + 2 * w.1), q0.2 + (0 * v.2 + 2 * w.2)) =
            (q0.1 - w.1, q0.2 - w.2) := Prod.ext (h02 _ _ _) (h02 _ _ _)
        rw [he10, he20, he01, he02]
      rw [hmem]
      rcases e.symm q with ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> decide
    have hsep := bellDiagSep_affOp q0.1 q0.2 k r bellDiagSep_cap0
    have hnn := bellDiagSep_nonneg hW hsep
    have hEq :
        ∑ q : Fin 3 × Fin 3,
          (if ((e.symm q).1 = 0 ∧ (e.symm q).2 ≠ 0) ∨ ((e.symm q).2 = 0 ∧ (e.symm q).1 ≠ 0)
            then (5 : ℝ) else 1) * bellWeights W q =
        4 * (∑ q ∈ S, bellWeights W q) + ∑ q : Fin 3 × Fin 3, bellWeights W q := by
      have hS_sum : 4 * ∑ q ∈ S, bellWeights W q =
          ∑ q : Fin 3 × Fin 3, (if q ∈ S then (4 : ℝ) else 0) * bellWeights W q := by
        calc 4 * ∑ q ∈ S, bellWeights W q
            = ∑ q ∈ S, 4 * bellWeights W q := Finset.mul_sum _ _ _
          _ = ∑ q ∈ Finset.univ.filter (· ∈ S), 4 * bellWeights W q := by
              congr 1; ext q; simp
          _ = ∑ q : Fin 3 × Fin 3, if q ∈ S then 4 * bellWeights W q else 0 :=
              Finset.sum_filter _ _
          _ = ∑ q : Fin 3 × Fin 3, (if q ∈ S then (4 : ℝ) else 0) * bellWeights W q :=
              Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
      rw [hS_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : q ∈ S
      · simp [(hcap q).mp hq, hq]; ring
      · simp [(hcap q).not.mp hq, hq]
    linarith

/-! ### 81-Line-Choice Average and Raw Prefix Profile (`PROOF_v75 §2`) -/

/-- Choice of one line per direction (`Fin 4 → Fin 3`), 81 choices total. -/
abbrev LineChoice := Fin 4 → Fin 3

/-- Multiplicity of a point `q ∈ 𝔽_3^2` across the 4 chosen lines. -/
def hitCount (ch : LineChoice) (q : Fin 3 × Fin 3) : ℕ :=
  (Finset.univ.filter fun d : Fin 4 => q ∈ affLine d (ch d)).card

/-- Raw prefix coefficient `rawCoef j` (`0, -1, -2, -2, -2, -2, -1, 0, 1` for `j = 0..8`). -/
def rawCoef (j : Fin 9) : ℤ :=
  match j with
  | 0 => 0
  | 1 => -1
  | 2 => -2
  | 3 => -2
  | 4 => -2
  | 5 => -2
  | 6 => -1
  | 7 => 0
  | 8 => 1

/-- Histogram of `hitCount ch` over the 9 points of `𝔽_3^2` for all 81 choices `ch` (instant `decide`!). -/
private theorem hitCount_histogram (ch : LineChoice) :
    ((∃ q0 : Fin 3 × Fin 3, hitCount ch q0 = 4) ∧ ∀ q : Fin 3 × Fin 3, 1 ≤ hitCount ch q) ∨
    ((¬ ∃ q0 : Fin 3 × Fin 3, hitCount ch q0 = 4) ∧
      (Finset.univ.filter fun q : Fin 3 × Fin 3 => hitCount ch q = 0).card = 2 ∧
      (Finset.univ.filter fun q : Fin 3 × Fin 3 => hitCount ch q = 1).card = 3 ∧
      (Finset.univ.filter fun q : Fin 3 × Fin 3 => hitCount ch q = 2).card = 3 ∧
      (Finset.univ.filter fun q : Fin 3 × Fin 3 => hitCount ch q = 3).card = 1 ∧
      ∀ q : Fin 3 × Fin 3, hitCount ch q ≤ 3) := by
  revert ch; decide

/-- Combinatorial lower bound on subset sums of `hitCount ch q - 1` (`0ms` algebraic proof from the
4-bin histogram!). -/
theorem hitCount_subset_lower (ch : LineChoice) (T : Finset (Fin 3 × Fin 3))
    (hT : T.card < 9) :
    (if ∃ q0 : Fin 3 × Fin 3, hitCount ch q0 = 4 then (0 : ℤ)
     else rawCoef ⟨T.card, hT⟩) ≤
      ∑ q ∈ T, ((hitCount ch q : ℤ) - 1) := by
  rcases hitCount_histogram ch with ⟨hconc, hge1⟩ | ⟨hnon, hc0, hc1, hc2, hc3, hle3⟩
  · simp only [hconc, ↓reduceIte]
    exact Finset.sum_nonneg fun q _ => by have := hge1 q; omega
  · simp only [hnon, ↓reduceIte]
    let T0 := T.filter fun q => hitCount ch q = 0
    let T1 := T.filter fun q => hitCount ch q = 1
    let T2 := T.filter fun q => hitCount ch q = 2
    let T3 := T.filter fun q => hitCount ch q = 3
    have ha : T0.card ≤ 2 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans_eq hc0
    have hb : T1.card ≤ 3 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans_eq hc1
    have hc : T2.card ≤ 3 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans_eq hc2
    have hd : T3.card ≤ 1 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans_eq hc3
    have hcard_sum : T.card = T0.card + T1.card + T2.card + T3.card := by
      have h1 : T.card = ∑ _q ∈ T, (1 : ℕ) := by simp
      rw [h1]
      have hpt (q : Fin 3 × Fin 3) : (1 : ℕ) =
          (if hitCount ch q = 0 then 1 else 0) + (if hitCount ch q = 1 then 1 else 0) +
          (if hitCount ch q = 2 then 1 else 0) + (if hitCount ch q = 3 then 1 else 0) := by
        have := hle3 q; split_ifs <;> omega
      rw [Finset.sum_congr rfl fun q _ => hpt q]
      simp only [Finset.sum_add_distrib, ← Finset.card_filter, T0, T1, T2, T3]
    have hsum_eq : ∑ q ∈ T, ((hitCount ch q : ℤ) - 1) =
        -(T0.card : ℤ) + (T2.card : ℤ) + 2 * (T3.card : ℤ) := by
      have hpt (q : Fin 3 × Fin 3) : ((hitCount ch q : ℤ) - 1) =
          (if hitCount ch q = 0 then (-1 : ℤ) else 0) +
          (if hitCount ch q = 2 then (1 : ℤ) else 0) +
          (if hitCount ch q = 3 then (2 : ℤ) else 0) := by
        have := hle3 q; split_ifs <;> omega
      rw [Finset.sum_congr rfl fun q _ => hpt q]
      simp only [Finset.sum_add_distrib]
      have h0 : ∑ q ∈ T, (if hitCount ch q = 0 then (-1 : ℤ) else 0) = -(T0.card : ℤ) := by
        rw [← Finset.sum_filter]; simp [T0]
      have h2 : ∑ q ∈ T, (if hitCount ch q = 2 then (1 : ℤ) else 0) = (T2.card : ℤ) := by
        rw [← Finset.sum_filter]; simp [T2]
      have h3 : ∑ q ∈ T, (if hitCount ch q = 3 then (2 : ℤ) else 0) = 2 * (T3.card : ℤ) := by
        rw [← Finset.sum_filter]; simp [T3]; ring
      rw [h0, h2, h3]
    rw [hsum_eq]
    rcases hk : (⟨T.card, hT⟩ : Fin 9) with ⟨m, hm⟩
    have hm_eq : T.card = m := by simpa using congrArg Fin.val hk
    interval_cases m <;> dsimp [rawCoef] <;> omega

/-- Partition sum for affine lines of a fixed direction `d`. -/
private theorem sum_affLine_dir (f : Fin 3 × Fin 3 → ℝ) (d : Fin 4) :
    ∑ c : Fin 3, ∑ r ∈ affLine d c, f r = ∑ r : Fin 3 × Fin 3, f r := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨(dirVec d).1 * r.1 + (dirVec d).2 * r.2, by simp [affLine]⟩
  · intro c1 _ c2 _ hne
    change Disjoint (affLine d c1) (affLine d c2)
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp [affLine] at h1 h2
    exact hne (h1.symm.trans h2)

/-- Exact 81-choice expectation: `∑_{ch} (∏_d L_d(ch d)) * ((hitCount ch q - 1)/3) = w q`. -/
theorem line_product_expectation {W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ}
    (hWtr : W.trace.re = 1) (q : Fin 3 × Fin 3) :
    ∑ ch : LineChoice,
      (∏ d : Fin 4, ∑ r ∈ affLine d (ch d), bellWeights W r) *
        (((hitCount ch q : ℝ) - 1) / 3) =
      bellWeights W q := by
  let L (d : Fin 4) (c : Fin 3) : ℝ := ∑ r ∈ affLine d c, bellWeights W r
  have hLsum (d : Fin 4) : ∑ c : Fin 3, L d c = 1 := by
    rw [show ∑ c : Fin 3, L d c = ∑ r : Fin 3 × Fin 3, bellWeights W r from
      sum_affLine_dir (bellWeights W) d, bellWeights_sum hWtr]
  have hhit (ch : LineChoice) :
      ((hitCount ch q : ℝ) - 1) / 3 =
        (∑ d : Fin 4, if q ∈ affLine d (ch d) then (1 / 3 : ℝ) else 0) - 1 / 3 := by
    unfold hitCount
    rw [Finset.card_filter, sub_div, Nat.cast_sum, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun d _ => by split_ifs <;> norm_num
  have hprod_sum : ∑ ch : LineChoice, ∏ d : Fin 4, L d (ch d) = 1 := by
    rw [← Fintype.prod_sum L]
    exact Finset.prod_eq_one fun d _ => hLsum d
  have hdir_sum (d0 : Fin 4) :
      ∑ ch : LineChoice, (∏ d : Fin 4, L d (ch d)) *
        (if q ∈ affLine d0 (ch d0) then (1 : ℝ) else 0) =
      L d0 ((dirVec d0).1 * q.1 + (dirVec d0).2 * q.2) := by
    let g (d : Fin 4) (c : Fin 3) : ℝ :=
      if d = d0 then (if q ∈ affLine d0 c then L d c else 0) else L d c
    have hterm (ch : LineChoice) :
        (∏ d : Fin 4, L d (ch d)) * (if q ∈ affLine d0 (ch d0) then (1 : ℝ) else 0) =
          ∏ d : Fin 4, g d (ch d) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d0),
        ← Finset.mul_prod_erase Finset.univ (fun d => g d (ch d)) (Finset.mem_univ d0)]
      have hrest :
          ∏ d ∈ Finset.univ.erase d0, g d (ch d) =
            ∏ d ∈ Finset.univ.erase d0, L d (ch d) :=
        Finset.prod_congr rfl fun d hd => by simp [g, (Finset.mem_erase.mp hd).1]
      rw [hrest]
      simp only [g, ↓reduceIte]
      split_ifs <;> ring
    simp_rw [hterm]
    rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ d0)]
    have hrest : ∏ d ∈ Finset.univ.erase d0, ∑ c : Fin 3, g d c = 1 :=
      Finset.prod_eq_one fun d hd => by
        have hne := (Finset.mem_erase.mp hd).1
        simp only [g, hne, ↓reduceIte]
        exact hLsum d
    rw [hrest, mul_one]
    simp only [g, ↓reduceIte]
    let c0 : Fin 3 := (dirVec d0).1 * q.1 + (dirVec d0).2 * q.2
    rw [Finset.sum_eq_single c0]
    · simp [affLine, c0]
    · intro c _ hc
      have hnot : q ∉ affLine d0 c := by simp [affLine]; exact fun h => hc h.symm
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ c0) h
  have h4lines : ∑ d0 : Fin 4, L d0 ((dirVec d0).1 * q.1 + (dirVec d0).2 * q.2) =
      3 * bellWeights W q + 1 := by
    have hcount_all : ∀ (q r : Fin 3 × Fin 3),
        (Finset.univ.filter fun d0 : Fin 4 =>
          r ∈ affLine d0 ((dirVec d0).1 * q.1 + (dirVec d0).2 * q.2)).card =
        if r = q then 4 else 1 := by decide
    have hcount (r : Fin 3 × Fin 3) :
        (Finset.univ.filter fun d0 : Fin 4 =>
          r ∈ affLine d0 ((dirVec d0).1 * q.1 + (dirVec d0).2 * q.2)).card =
        if r = q then 4 else 1 := hcount_all q r
    have hsum :
        ∑ d0 : Fin 4, L d0 ((dirVec d0).1 * q.1 + (dirVec d0).2 * q.2) =
          ∑ r : Fin 3 × Fin 3, (if r = q then (4 : ℝ) else 1) * bellWeights W r := by
      simp only [L]
      have h1 (d0 : Fin 4) :
          ∑ r ∈ affLine d0 ((dirVec d0).1 * q.1 + (dirVec d0).2 * q.2), bellWeights W r =
            ∑ r : Fin 3 × Fin 3,
              (if r ∈ affLine d0 ((dirVec d0).1 * q.1 + (dirVec d0).2 * q.2) then (1 : ℝ) else 0) *
                bellWeights W r := by
        simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext r; simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      have hc := hcount r
      rw [Finset.card_filter] at hc
      have hcast : ∑ d0 : Fin 4, (if r ∈ affLine d0 ((dirVec d0).1 * q.1 + (dirVec d0).2 * q.2)
          then (1 : ℝ) else 0) = ((if r = q then 4 else 1 : ℕ) : ℝ) := by
        rw [← hc]; push_cast; refine Finset.sum_congr rfl fun d0 _ => by split_ifs <;> simp
      rw [hcast]
      split_ifs <;> norm_num
    rw [hsum]
    have hsplit : ∑ r : Fin 3 × Fin 3, (if r = q then (4 : ℝ) else 1) * bellWeights W r =
        3 * bellWeights W q + ∑ r : Fin 3 × Fin 3, bellWeights W r := by
      have h3 : 3 * bellWeights W q =
          ∑ r : Fin 3 × Fin 3, (if r = q then (3 : ℝ) else 0) * bellWeights W r := by
        rw [Finset.sum_eq_single q]
        · simp
        · intro r _ hr; simp [hr]
        · intro h; exact absurd (Finset.mem_univ q) h
      rw [h3, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
    rw [hsplit, bellWeights_sum hWtr]
  calc ∑ ch : LineChoice, (∏ d : Fin 4, L d (ch d)) * (((hitCount ch q : ℝ) - 1) / 3)
      = ∑ ch : LineChoice, (∏ d : Fin 4, L d (ch d)) *
          ((∑ d0 : Fin 4, if q ∈ affLine d0 (ch d0) then (1 / 3 : ℝ) else 0) - 1 / 3) := by
        refine Finset.sum_congr rfl fun ch _ => by rw [hhit ch]
    _ = (∑ d0 : Fin 4, (1 / 3 : ℝ) *
          ∑ ch : LineChoice, (∏ d : Fin 4, L d (ch d)) *
            (if q ∈ affLine d0 (ch d0) then (1 : ℝ) else 0)) -
        (1 / 3 : ℝ) * ∑ ch : LineChoice, ∏ d : Fin 4, L d (ch d) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d0 _ => Finset.sum_congr rfl fun ch _ => by
            split_ifs <;> ring
        · refine Finset.sum_congr rfl fun ch _ => by ring
    _ = (1 / 3 : ℝ) * (∑ d0 : Fin 4, L d0 ((dirVec d0).1 * q.1 + (dirVec d0).2 * q.2)) - 1 / 3 := by
        simp_rw [hdir_sum, ← Finset.mul_sum, hprod_sum, mul_one]
    _ = bellWeights W q := by
        rw [h4lines]; ring

/-- Raw prefix lower bound on ALL subset sums (`|T| = j ∈ {1..8}`) from the 81-choice average. -/
theorem raw_prefix_from_lines {W : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ}
    (hW : IsProductPositive W) (hWtr : W.trace.re = 1) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 / 3 ∧
      ∀ (T : Finset (Fin 3 × Fin 3)) (hT : T.card < 9),
        (rawCoef ⟨T.card, hT⟩ : ℝ) * x ≤ ∑ q ∈ T, bellWeights W q := by
  let L (d : Fin 4) (c : Fin 3) : ℝ := ∑ r ∈ affLine d c, bellWeights W r
  let prob (ch : LineChoice) : ℝ := ∏ d : Fin 4, L d (ch d)
  have hprob_nn (ch : LineChoice) : 0 ≤ prob ch :=
    Finset.prod_nonneg fun d _ => line_sum_nonneg hW d (ch d)
  have hprob_sum : ∑ ch : LineChoice, prob ch = 1 := by
    rw [← Fintype.prod_sum L]
    refine Finset.prod_eq_one fun d _ => ?_
    rw [show ∑ c : Fin 3, L d c = ∑ r : Fin 3 × Fin 3, bellWeights W r from
      sum_affLine_dir (bellWeights W) d, bellWeights_sum hWtr]
  let nonConc : Finset LineChoice :=
    Finset.univ.filter fun ch => ¬ ∃ q0 : Fin 3 × Fin 3, hitCount ch q0 = 4
  let α : ℝ := ∑ ch ∈ nonConc, prob ch
  have hα0 : 0 ≤ α := Finset.sum_nonneg fun ch _ => hprob_nn ch
  have hα1 : α ≤ 1 := by
    calc α ≤ ∑ ch : LineChoice, prob ch :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ch _ _ => hprob_nn ch
      _ = 1 := hprob_sum
  refine ⟨α / 3, by linarith, by linarith, fun T hT => ?_⟩
  have hsum_eq : ∑ q ∈ T, bellWeights W q =
      ∑ ch : LineChoice, prob ch *
        ((∑ q ∈ T, ((hitCount ch q : ℝ) - 1)) / 3) := by
    have h1 : ∑ q ∈ T, bellWeights W q =
        ∑ q ∈ T, ∑ ch : LineChoice, prob ch * (((hitCount ch q : ℝ) - 1) / 3) :=
      Finset.sum_congr rfl fun q _ => (line_product_expectation hWtr q).symm
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ch _ => ?_
    rw [← Finset.mul_sum, Finset.sum_div]
  rw [hsum_eq]
  have hterm (ch : LineChoice) :
      (if ch ∈ nonConc then prob ch * ((rawCoef ⟨T.card, hT⟩ : ℝ) / 3) else 0) ≤
        prob ch * ((∑ q ∈ T, ((hitCount ch q : ℝ) - 1)) / 3) := by
    have hcomb := hitCount_subset_lower ch T hT
    have hcast :
        ((if ∃ q0 : Fin 3 × Fin 3, hitCount ch q0 = 4 then (0 : ℤ)
          else rawCoef ⟨T.card, hT⟩ : ℤ) : ℝ) ≤
          ∑ q ∈ T, ((hitCount ch q : ℝ) - 1) := by
      have h' : ((if ∃ q0 : Fin 3 × Fin 3, hitCount ch q0 = 4 then (0 : ℤ)
          else rawCoef ⟨T.card, hT⟩ : ℤ) : ℝ) ≤
          ((∑ q ∈ T, ((hitCount ch q : ℤ) - 1) : ℤ) : ℝ) := by exact_mod_cast hcomb
      simpa using h'
    by_cases hch : ch ∈ nonConc
    · have hnot : ¬ ∃ q0 : Fin 3 × Fin 3, hitCount ch q0 = 4 := (Finset.mem_filter.mp hch).2
      simp only [hch, ↓reduceIte]
      simp only [hnot, ↓reduceIte] at hcast
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcast (by norm_num)) (hprob_nn ch)
    · have hyes : ∃ q0 : Fin 3 × Fin 3, hitCount ch q0 = 4 := by simpa [nonConc] using hch
      simp only [hch, ↓reduceIte]
      simp only [hyes, ↓reduceIte, Int.cast_zero] at hcast
      exact mul_nonneg (hprob_nn ch) (div_nonneg hcast (by norm_num))
  calc (rawCoef ⟨T.card, hT⟩ : ℝ) * (α / 3)
      = ((rawCoef ⟨T.card, hT⟩ : ℝ) / 3) * ∑ ch ∈ nonConc, prob ch := by unfold α; ring
    _ = ∑ ch ∈ nonConc, prob ch * ((rawCoef ⟨T.card, hT⟩ : ℝ) / 3) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ch _ => mul_comm _ _
    _ = ∑ ch : LineChoice, if ch ∈ nonConc then prob ch * ((rawCoef ⟨T.card, hT⟩ : ℝ) / 3) else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ ≤ ∑ ch : LineChoice, prob ch * ((∑ q ∈ T, ((hitCount ch q : ℝ) - 1)) / 3) :=
        Finset.sum_le_sum fun ch _ => hterm ch

end OpenQuantumProblem15.Bell3
end
