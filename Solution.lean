module
/- Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com>
SPDX-License-Identifier: Apache-2.0 -/
public import OQP15V3

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem15

/-! ## Flagship Matrix-Level Theorems (OQP 15 v40–v158 Suite v3 · 10 Sealed Comparator Targets) -/

/-- 1. Universal 1,600x Wider APPT Purity Collar Beyond Gurvits–Barnum. -/
theorem purity_beyond_gurvits_barnum_1600x
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hρ : IsDensityMatrix ρ) (hAPPT : IsAbsolutelyPPT ρ)
    (hpur : (ρ * ρ).trace.re ≤
      1 / ((N : ℝ) * M - 1) +
      1 / (25 * (((min N M : ℕ) : ℝ) ^ 2) * ((N : ℝ) * M - 1) ^ 2)) :
    IsAbsolutelySeparable ρ :=
  purity_beyond_gurvits_barnum_1600x_proof N M hN hM ρ hρ hAPPT hpur

/-- 2. Universal Upper Bound on the Sum of the Two Largest Eigenvalues of Any Block-Positive
Operator (Comparator checks the upper bound; any sharpness discussion is separate). -/
theorem bp_two_largest_eig_sum_all_dims
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (W : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hW : IsProductPositive W) (hWtr : W.trace.re = 1)
    (P : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hPherm : P.IsHermitian) (hPidem : P * P = P) (hPtr : P.trace = 2) :
    (W * P).trace.re ≤ (1 + Real.sqrt 2) / 2 :=
  TwoLargestAllDims.bp_two_largest_eig_sum_all_dims_proof N M hN hM W hW hWtr P hPherm hPidem hPtr

/-- 3. Universal Two-Dip Absolute Separability in All Bipartite Dimensions. -/
theorem two_dip_appt_as_all_dims
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (u : ℝ) (hu : 0 < u)
    (w : Fin N × Fin M → ℝ)
    (hw : ∃ (i₁ i₂ : Fin N × Fin M), i₁ ≠ i₂ ∧
      0 ≤ w i₁ ∧ w i₁ ≤ u ∧ 0 ≤ w i₂ ∧ w i₂ ≤ u ∧
      ∀ i : Fin N × Fin M, i ≠ i₁ → i ≠ i₂ → w i = u)
    (hAPPT : IsAbsolutelyPPT
      (((∑ i : Fin N × Fin M, w i : ℝ)⁻¹ : ℂ) •
        Matrix.diagonal (fun i : Fin N × Fin M => (w i : ℂ)))) :
    IsAbsolutelySeparable
      (((∑ i : Fin N × Fin M, w i : ℝ)⁻¹ : ℂ) •
        Matrix.diagonal (fun i : Fin N × Fin M => (w i : ℂ))) :=
  TwoDipAllDims.two_dip_appt_as_all_dims_proof N M hN hM u hu w hw hAPPT

/-- 4. Universal Spectral Coupling Bound for Block-Positive Operators With At Most One Negative
Eigenvalue. -/
theorem single_neg_bp_spectral_bound_all_dims
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (W : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hW : IsProductPositive W) (hWtr : W.trace.re = 1)
    (n_neg : ℝ) (hn0 : 0 ≤ n_neg)
    (z : Fin N × Fin M → ℂ) (hz : (star z ⬝ᵥ z).re = 1)
    (hWshift : (W + (n_neg : ℂ) • Matrix.vecMulVec z (star z)).PosSemidef)
    (hWeig : n_neg = 0 ∨ W.mulVec z = (-(n_neg : ℂ)) • z)
    (P : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hPherm : P.IsHermitian) (hPidem : P * P = P) (hPtr : P.trace = 2)
    (t : ℝ) (htlo : Real.sqrt 2 - 1 ≤ t) (hthi : t ≤ 1) :
    (1 - t ^ 2) * (W * P).trace.re + (2 * t + t ^ 2 - 1) * n_neg ≤ 1 :=
  SingleNegAllDims.single_neg_bp_spectral_bound_all_dims_proof
    N M hN hM W hW hWtr n_neg hn0 z hz hWshift hWeig P hPherm hPidem hPtr t htlo hthi

/-- 5. Universal Exclusion of All Single-Negative-Eigenvalue Entanglement Witnesses on APPT States
in All Dimensions and Arbitrary Schmidt Rank. -/
theorem single_neg_bp_nonneg_on_appt_all_dims
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (W : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) (hW : IsProductPositive W)
    (hOneNeg : ∃ (n_neg : ℝ) (z : Fin N × Fin M → ℂ),
      0 ≤ n_neg ∧ (W + (n_neg : ℂ) • Matrix.vecMulVec z (star z)).PosSemidef)
    (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hρ : IsDensityMatrix ρ) (hAPPT : IsAbsolutelyPPT ρ) :
    0 ≤ (W * ρ).trace.re :=
  SingleNegAllDims.single_neg_bp_nonneg_on_appt_all_dims_proof N M hN hM W hW hOneNeg ρ hρ hAPPT

/-- 6. Universal Conditional Purity Inequality in All Rectangular Dimensions. -/
theorem conditional_purity_all_dims
    (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M)
    (psi : Fin N × Fin M → ℂ) (hpsi : (star psi ⬝ᵥ psi).re = 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hschmidt : ∀ (a : Fin N → ℂ) (b : Fin M → ℂ),
      (star a ⬝ᵥ a).re = 1 → (star b ⬝ᵥ b).re = 1 →
      Complex.normSq (star (fun q : Fin N × Fin M => a q.1 * b q.2) ⬝ᵥ psi) ≤ p)
    (Z : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ)
    (hZherm : Z.IsHermitian) (hZpsi : Z.mulVec psi = 0)
    (hZcond : ∀ (a : Fin N → ℂ) (b : Fin M → ℂ),
      (star (fun q : Fin N × Fin M => a q.1 * b q.2) ⬝ᵥ psi) = 0 →
      0 ≤ (star (fun q : Fin N × Fin M => a q.1 * b q.2) ⬝ᵥ
            Z.mulVec (fun q => a q.1 * b q.2)).re) :
    (1 - p ^ 2) * (Z * Z).trace.re ≤ 12 * (Z.trace.re) ^ 2 :=
  CondPurityAllDims.conditional_purity_all_dims_proof
    N M hN hM psi hpsi p hp0 hp1 hschmidt Z hZherm hZpsi hZcond

/-- 7. Strengthened Conditional Purity Upper Bound for the Maximally Entangled Vector in All Square
Dimensions `d ≥ 3` (evaluating to `11/4` at `d = 3`; upper bound only, optimality not asserted). -/
theorem conditional_purity_max_entangled_square
    (d : ℕ) (hd : 3 ≤ d)
    (Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hZherm : Z.IsHermitian) (hZpsi : Z.mulVec (maxEntVec d) = 0)
    (hZcond : ∀ (a b : Fin d → ℂ),
      (star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ maxEntVec d) = 0 →
      0 ≤ (star (fun q : Fin d × Fin d => a q.1 * b q.2) ⬝ᵥ
            Z.mulVec (fun q => a q.1 * b q.2)).re) :
    (Z * Z).trace.re ≤
      (((d : ℝ) + 1) / ((d : ℝ) - 1) + (d : ℝ) / ((d : ℝ) - 1) ^ 2) * (Z.trace.re) ^ 2 :=
  CondPuritySquare.conditional_purity_max_entangled_square_proof d hd Z hZherm hZpsi hZcond

/-- 8. Uniform Frobenius Separability Lower-Bound Radii Around Standard Weyl–Heisenberg Bell-Basis
APPT States in `3 × 3` (sharpness established at `bellSharpState3` by T9). -/
theorem bell_basis_separable_radii_3x3
    (p : Fin 3 × Fin 3 → ℝ) (p_min : ℝ)
    (hpmin0 : 0 ≤ p_min) (hpmin : ∀ i, p_min ≤ p i)
    (hK : IsDensityMatrix (bellDiagOp3 p)) (hAPPT : IsAbsolutelyPPT (bellDiagOp3 p)) :
    (∀ E : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      E.IsHermitian → (E * E).trace.re ≤ (p_min / 3) ^ 2 →
      IsSeparableCone (bellDiagOp3 p + E)) ∧
    (∀ E : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      E.IsHermitian → E.trace = 0 → (E * E).trace.re ≤ p_min ^ 2 / 8 →
      IsSeparable (bellDiagOp3 p + E)) :=
  bell_basis_separable_radii_3x3_proof p p_min hpmin0 hpmin hK hAPPT

/-- 9. Sharpness of Both Bell-Basis Radii `p_min / 3` and `p_min / √8` at `bellSharpState3` in `3 × 3`. -/
theorem bell_basis_radii_sharp_3x3 :
    IsDensityMatrix bellSharpState3 ∧
    IsAbsolutelyPPT bellSharpState3 ∧
    (∀ r : ℝ, (1 / 33 : ℝ) < r → r < (1 / 11 : ℝ) →
      ∃ E : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
        E.IsHermitian ∧ (E * E).trace.re = r ^ 2 ∧
        (bellSharpState3 + E).PosSemidef ∧ ¬ IsSeparableCone (bellSharpState3 + E)) ∧
    (∀ r : ℝ, (1 / (11 * Real.sqrt 8) : ℝ) < r → r < (1 / 11 : ℝ) →
      ∃ E : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
        E.IsHermitian ∧ E.trace = 0 ∧ (E * E).trace.re = r ^ 2 ∧
        IsDensityMatrix (bellSharpState3 + E) ∧ ¬ IsSeparable (bellSharpState3 + E)) :=
  bell_basis_radii_sharp_3x3_proof

/-- 10. Universal Quadratic Strictly-PPT Entanglement Obstruction in All Square Dimensions `d ≥ 3`. -/
theorem cyclic_strict_ppt_obstruction_all_dims
    (d : ℕ) (hd : 3 ≤ d) :
    let rho := cyclicObstructionState d
    IsDensityMatrix rho ∧
    rho.PosDef ∧
    (partialTranspose rho).PosDef ∧
    IsProductPositive (cyclicTanahashiWitness d) ∧
    (cyclicTanahashiWitness d * rho).trace.re < 0 ∧
    ¬ IsSeparable rho ∧
    (∀ V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      IsProductPositive V → (V * rho).trace.re < 0 →
      (∀ v : Fin d × Fin d → ℂ, v ≠ 0 → V.mulVec v ≠ 0) ∧
      ∃ f : Fin (d * (d - 1) / 2) → (Fin d × Fin d → ℂ),
        LinearIndependent ℂ f ∧
        ∀ c : Fin (d * (d - 1) / 2) → ℂ, c ≠ 0 →
          (star (∑ i, c i • f i) ⬝ᵥ V.mulVec (∑ i, c i • f i)).re < 0) ∧
    (∀ (P_A P_B : Matrix (Fin d) (Fin d) ℂ),
      P_A.IsHermitian → P_A * P_A = P_A →
      P_B.IsHermitian → P_B * P_B = P_B →
      (P_A.trace.re < (d : ℝ) ∨ P_B.trace.re < (d : ℝ)) →
      IsSeparableCone ((P_A ⊗ₖ P_B) * rho * (P_A ⊗ₖ P_B))) :=
  Cyclic143.cyclic_strict_ppt_obstruction_all_dims_proof d hd

end OpenQuantumProblem15
end
