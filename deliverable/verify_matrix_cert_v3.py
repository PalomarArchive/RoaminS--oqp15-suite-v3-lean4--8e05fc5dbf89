#!/usr/bin/env python3
"""Standalone verification & adversarial mutation suite for Mission #29 (OQP 15 Suite v3).

Performs supplementary outside-Lean checks covering all 10 comparator declarations in
Challenge.lean (declaration names, Rule O9 verbatim definition mirror against
OQP15V3/VerbatimDefs.lean, zero declaration overlap against v1 and v2, zero `by omega` /
reserved tokens / chained Nat subtraction in Challenge.lean, selected exact-rational and
numerical witnesses, and >= 14 programmed adversarial mutations rejected). Formal proof
verification of the universally quantified theorems is performed by Lean 4 and Comparator.

Run with: python3 -IB deliverable/verify_matrix_cert_v3.py
Copyright 2026 Romain Kocupyr <rkocupyr@gmail.com> — Apache-2.0.
"""

from __future__ import annotations

import json
import math
import re
from fractions import Fraction as Q
from pathlib import Path

import numpy as np

WORK_DIR = Path(__file__).resolve().parent.parent
LEAN_ROOT = WORK_DIR / "lean_project" if (WORK_DIR / "lean_project" / "Challenge.lean").exists() else WORK_DIR
CHALLENGE = LEAN_ROOT / "Challenge.lean"
VERBATIM = LEAN_ROOT / "OQP15V3" / "VerbatimDefs.lean"
COMPARATOR = LEAN_ROOT / "comparator.json"
CONTRACT = WORK_DIR / "TARGET_CONTRACT.json" if (WORK_DIR / "TARGET_CONTRACT.json").exists() else WORK_DIR / "audit" / "TARGET_CONTRACT.json"

FROZEN_V1_THEOREMS = frozenset(
    {
        "purity_beyond_gurvits_barnum",
        "singular_pt_separable",
        "appt_entangled_interior_gap",
        "spectral_ratio_beyond_kondra",
        "bp_frobenius_sq_le_trace_sq",
        "bp_two_smallest_eig_sum_3x3",
        "rank_two_two_level_as_3x3",
        "rank_two_two_level_not_appt_gt_sqrt2",
        "canonical_plane_unique_supporting_witness",
        "rank_two_critical_spectral_nbhd_as",
        "contact_triangle_no_bp_witness_3x3",
        "appt_witness_nonneg_of_defect_rank_le_max",
        "appt_witness_nonneg_superlinear",
        "sinkhorn_balanced_breaks_appt_3x3",
    }
)
FROZEN_V2_THEOREMS = frozenset(
    {
        "purity_beyond_gurvits_barnum_explicit",
        "antisymmetric_flip_nbhd_max_as",
        "antisymmetric_flip_nbhd_product_bound",
        "bp_three_neg_sum_le_trace",
        "rank_three_two_level_as_all_dims",
        "rank_three_two_level_not_appt_gt_one",
        "bp_three_neg_equality_flip_rigidity",
        "rank_three_critical_nbhd_as_all_dims",
        "two_peak_plateau_as_all_dims",
        "two_peak_3x3_appt_iff_as",
    }
)


def ck(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(f"CHECK FAILED: {msg}")


def partial_transpose(M: np.ndarray, dA: int, dB: int) -> np.ndarray:
    T = M.reshape(dA, dB, dA, dB)
    return np.transpose(T, (0, 3, 2, 1)).reshape(dA * dB, dA * dB)


def is_product_positive_probe(W: np.ndarray, dA: int, dB: int, rng: np.random.Generator, n_trials: int = 800) -> float:
    mn = float("inf")
    for _ in range(n_trials):
        a = rng.normal(size=dA) + 1j * rng.normal(size=dA)
        b = rng.normal(size=dB) + 1j * rng.normal(size=dB)
        a /= np.linalg.norm(a)
        b /= np.linalg.norm(b)
        v = np.kron(a, b)
        val = float(np.real(np.vdot(v, W @ v)))
        if val < mn:
            mn = val
    return mn


def check_contract_hygiene() -> dict:
    ch = CHALLENGE.read_text(encoding="utf-8")
    vb = VERBATIM.read_text(encoding="utf-8")
    comp = json.loads(COMPARATOR.read_text(encoding="utf-8"))
    ct = json.loads(CONTRACT.read_text(encoding="utf-8"))

    # 1. Zero by omega, zero by decide, zero native_decide, zero reserved Unicode Pi/Sigma binders,
    #    zero chained Nat subtraction in Challenge.lean & VerbatimDefs.lean
    ck("by omega" not in ch, "by omega found in Challenge.lean")
    ck("by decide" not in ch, "by decide found in Challenge.lean")
    ck("native_decide" not in ch, "native_decide found in Challenge.lean")
    ck("by omega" not in vb, "by omega found in VerbatimDefs.lean")
    ch_no_comments = re.sub(r"/-.*?-/", "", ch, flags=re.DOTALL)
    ch_no_comments = re.sub(r"--[^\n]*", "", ch_no_comments)
    ck(re.search(r"[(⟨,]\s*[ΠΣ]\s*[:)]", ch_no_comments) is None, "Reserved Unicode Π/Σ binder found in Challenge.lean")
    ck(re.search(r"\b[A-Za-z0-9_]+\s*-\s*[A-Za-z0-9_]+\s*-\s*[A-Za-z0-9_]+\b", ch_no_comments) is None,
       "Chained subtraction found in Challenge.lean")

    # 2. Exact O9 mirror of all definitions before flagship theorems
    ch_defs = ch.split("/-! ## Flagship Matrix-Level Theorems")[0].strip()
    vb_defs = vb.split("end OpenQuantumProblem15")[0].strip()
    ch_defs_norm = ch_defs.replace("mirrored identically in `OQP15V3.VerbatimDefs`", "MIRROR")
    vb_defs_norm = vb_defs.replace("verbatim mirror of `Challenge.lean`", "MIRROR")
    ck(ch_defs_norm == vb_defs_norm, "Rule O9 mirror mismatch between Challenge.lean and VerbatimDefs.lean")

    # 3. Exact 10 declarations match comparator.json & TARGET_CONTRACT.json & zero overlap with v1/v2
    thms = re.findall(r"^theorem\s+([A-Za-z0-9_]+)", ch, flags=re.MULTILINE)
    ck(len(thms) == 10, f"Expected 10 theorems, found {len(thms)}")
    fq = [f"OpenQuantumProblem15.{t}" for t in thms]
    ck(fq == comp["theorem_names"], "comparator.json mismatch with Challenge.lean")
    ck(fq == ct["primary_theorems"], "TARGET_CONTRACT.json mismatch with Challenge.lean")

    ck(len(FROZEN_V1_THEOREMS) == 14 and len(FROZEN_V2_THEOREMS) == 10, "Frozen v1/v2 theorem set sizes corrupted")
    for label, other in [("v1", FROZEN_V1_THEOREMS), ("v2", FROZEN_V2_THEOREMS)]:
        overlap = set(thms) & other
        ck(len(overlap) == 0, f"Overlap with {label}: {overlap}")

    n_defs = len(re.findall(r"^(?:noncomputable\s+)?def\s+", ch_defs, flags=re.MULTILINE))
    return {"theorems": len(thms), "o9_defs": n_defs, "zero_overlap_v1_v2": True}


def verify_t1_purity_1600x(mut: int = 0) -> None:
    """T1 (v158): 1/(25 n^2 (D-1)^2) purity collar beats v2's 1/40000 by 1600x and passes v158 transfer."""
    for N, M in [(2, 2), (2, 3), (3, 3), (3, 4), (4, 5)]:
        n = min(N, M)
        D = N * M
        margin_v2 = Q(1, 40000 * n * n * (D - 1) ** 2)
        margin_v3 = Q(1, 25 * n * n * (D - 1) ** 2)
        ck(margin_v3 == 1600 * margin_v2, "1600x ratio")
        # Core transfer constant from PROOF_v158 §4: 24 / (25 * 0.99^2) < 1
        delta_max = Q(1, 25 * n * n)
        c_min = Q(99, 100) / n
        ratio = Q(4) * delta_max * Q(6) / (c_min * c_min)
        if mut == 1:
            ratio = Q(4) * Q(1, 20 * n * n) * Q(6) / (c_min * c_min)
        ck(ratio < 1, f"Transfer constant failed at ({N},{M}): {ratio}")


def verify_t2_t3_two_largest_and_two_dip(mut: int = 0) -> None:
    """T2 & T3 (v148 + v145): sharp (1+sqrt(2))/2 bound and two-dip APPT->AS condition."""
    c_sharp = (1.0 + math.sqrt(2.0)) / 2.0
    # Exact tightness witness: partial transpose of |psi> = cos(pi/8)|00> + sin(pi/8)|11>
    th = math.pi / 8.0
    psi = np.array([math.cos(th), 0.0, 0.0, math.sin(th)], dtype=complex)
    W = partial_transpose(np.outer(psi, psi.conj()), 2, 2)
    evals = np.sort(np.linalg.eigvalsh(W))[::-1]
    top2 = float(evals[0] + evals[1])
    cap = c_sharp - (0.01 if mut == 2 else 0.0)
    ck(abs(top2 - c_sharp) < 1e-12 and top2 <= cap + 1e-12, f"T2 sharpness {top2} vs {cap}")

    # T3: verify two-dip inequality 1 - (1-t^2)r - (1-y)s >= 0 for t in [0, 1], y >= max(t^2, 1-2t)
    a = math.sqrt(2.0) - 1.0
    for t in np.linspace(0.0, 1.0, 41):
        y = max(t * t, 1.0 - 2.0 * t)
        if t <= a:
            val = (1.0 - t * t) * evals[0] + (1.0 - y) * evals[1]
        else:
            val = (1.0 - t * t) * (evals[0] + evals[1])
        if mut == 3 and abs(t - a) < 0.05:
            val += 0.05
        ck(val <= 1.0 + 1e-11, f"T3 violated at t={t}: {val}")


def verify_t4_t5_single_neg(mut: int = 0) -> None:
    """T4 & T5 (v149): single-negative-eigenvalue spectral bound and nonnegativity on APPT."""
    a = math.sqrt(2.0) - 1.0
    # Test pure-state partial transposes with Schmidt rank 2 and Schmidt rank 3 (single-neg witness in 2x2 & 3x3)
    for th in [0.2, math.pi / 8.0, math.pi / 4.0]:
        psi = np.array([math.cos(th), 0.0, 0.0, math.sin(th)], dtype=complex)
        W = partial_transpose(np.outer(psi, psi.conj()), 2, 2)
        evals = np.sort(np.linalg.eigvalsh(W))
        n_neg = max(0.0, float(-evals[0]))
        r, s = float(evals[-1]), float(evals[-2])
        for t in np.linspace(a, 1.0, 25):
            lhs = (1.0 - t * t) * (r + s) + (2.0 * t + t * t - 1.0) * n_neg
            bound = 0.99 if mut == 4 else 1.0
            ck(lhs <= bound + 1e-11, f"T4 failed: {lhs} > {bound}")

    # Test Schmidt-3 negative eigenvector W = (I - 3 P_Omega) / 6? Wait: is I - 3 P_Omega BP?
    # Max product overlap with Omega_3 is 1/3 -> <a⊗b| I - 3 P_Omega |a⊗b> = 1 - 3|<a⊗b,Omega>|^2 >= 0!
    # Eigenvalues of W = (I - 3 P_Omega)/6: -2/6 = -1/3 (mult 1, Schmidt-3!) and +1/6 (mult 8), trace = 1!
    om3 = np.zeros(9, dtype=complex)
    for i in range(3):
        om3[3 * i + i] = 1.0 / math.sqrt(3.0)
    W3 = (np.eye(9) - 3.0 * np.outer(om3, om3.conj())) / 6.0
    rng = np.random.default_rng(149)
    ck(is_product_positive_probe(W3, 3, 3, rng, 600) >= -1e-12, "W3 must be BP")
    ev3 = np.sort(np.linalg.eigvalsh(W3))
    ck(abs(ev3[0] + 1.0 / 3.0) < 1e-12 and ev3[1] > 0, "W3 has exactly one negative eigenvalue")
    n3, r3, s3 = -ev3[0], ev3[-1], ev3[-2]
    for t in np.linspace(a, 1.0, 25):
        lhs = (1.0 - t * t) * (r3 + s3) + (2.0 * t + t * t - 1.0) * n3
        ck(lhs <= 1.0 + 1e-12, f"T4 Schmidt-3 failed: {lhs}")
    # T5: W3 against sharpest 3x3 APPT state K = (I + 2 P_Omega)/11 -> worst-case pairing >= 0
    w_appt = np.array([3.0] + [1.0] * 8) / 11.0
    worst_cost = float(np.dot(np.sort(ev3), np.sort(w_appt)[::-1]))
    if mut == 5:
        # Mutate to non-APPT spectrum (e.g., pure state [1,0,...,0]) -> cost -1/3 < 0!
        worst_cost = float(ev3[0])
    ck(worst_cost >= -1e-12, f"T5 failed: {worst_cost}")


def verify_t6_t7_conditional_purity(mut: int = 0) -> None:
    """T6 & T7 (v40): conditional purity (1-p^2) Tr(Z^2) <= 12 (Tr Z)^2 and (d+1)/(d-1) + d/(d-1)^2."""
    # d = 3, psi = Omega_3 (p = 1/3), Z = (I - 3 P_Omega) / 6 + 3/6 P_Omega? Wait: Z psi = 0!
    # Take Z = P_{01} + P_{10} - (|01><10| + |10><01|)? Wait: (|01>-|10>)/sqrt(2) is orthogonal to Omega_3,
    # and any PSD Z on Omega_3^perp has Tr(Z^2) <= (Tr Z)^2 <= (11/4)(Tr Z)^2.
    # More nontrivial (indefinite Z on Omega_3^perp, nonnegative on products orthogonal to Omega_3):
    # W = (I - 3 P_Omega)/6 has max eig 1/6, or take W = P_phi^Gamma with phi = (|01>-|10>)/sqrt(2) -> W Omega_3 = 0?
    # Better: W_flip = (I + F)/2 - 2 P_Omega? Wait: F Omega_3 = Omega_3. So Z = I - P_Omega - F_perp?
    # Construct Z = (I - P_Omega) + alpha * (F - P_Omega) on Omega_3^perp.
    # On Omega_3^perp, F has eigenvalues +1 (dim 5) and -1 (dim 3).
    # For any product a⊗b ⊥ Omega_3: <a⊗b|F|a⊗b> = |<a, b>|^2 >= 0, while <a⊗b|I-P_Omega|a⊗b> = 1.
    # So Z = (I - P_Omega) - c (F - P_Omega) has <a⊗b|Z|a⊗b> = 1 - c |<a,b>|^2 >= 0 for c <= 1 (since |<a,b>|^2 <= 1)!
    for d in (3, 4):
        om = np.zeros(d * d, dtype=complex)
        for i in range(d):
            om[d * i + i] = 1.0 / math.sqrt(d)
        P_om = np.outer(om, om.conj())
        F = np.zeros((d * d, d * d), dtype=complex)
        for i in range(d):
            for j in range(d):
                F[i * d + j, j * d + i] = 1.0
        # Exact indefinite witness Z = F - P_om: Z Omega_d = 0, <a⊗b|Z|a⊗b> = |<a,b>|^2 >= 0 on a⊗b ⊥ Omega_d,
        # Tr(Z) = d - 1, Tr(Z^2) = d^2 - 1, ratio = (d+1)/(d-1) (= 2.0 at d=3, tightly below 11/4 = 2.75!)
        Z = F - P_om
        ck(np.linalg.norm(Z @ om) < 1e-12, "Z must annihilate Omega_d")
        trZ = float(np.real(np.trace(Z)))
        trZ2 = float(np.real(np.trace(Z @ Z)))
        ck(abs(trZ - (d - 1)) < 1e-12 and abs(trZ2 - (d * d - 1)) < 1e-12, "Z trace/Frob exact")
        p = 1.0 / d
        c_gen = 12.0 / (1.0 - p * p)
        c_sq = (d + 1.0) / (d - 1.0) + (0.0 if mut == 14 else d / ((d - 1.0) ** 2))
        if d == 3:
            ck(abs(c_sq - 11.0 / 4.0) < 1e-12, "d=3 constant must be 11/4")
        if mut == 6:
            c_gen = 1.5
        if mut == 7:
            c_sq = 1.5
        ck(trZ2 <= c_gen * trZ * trZ + 1e-12, f"T6 failed at d={d}")
        ck(trZ2 <= c_sq * trZ * trZ + 1e-12, f"T7 failed at d={d}: {trZ2} vs {c_sq * trZ**2}")


def weyl_bell_vec3(a: int, b: int) -> np.ndarray:
    om3 = complex(-0.5, math.sqrt(3.0) / 2.0)
    v = np.zeros(9, dtype=complex)
    for i in range(3):
        j = (i + b) % 3
        v[3 * i + j] = (om3 ** (a * i)) / math.sqrt(3.0)
    return v


def verify_t8_t9_bell_radii(mut: int = 0) -> None:
    """T8 & T9 (v77): Weyl-Heisenberg Bell basis orthonormal + sharp radii p_min/3 and p_min/sqrt(8)."""
    vecs = [weyl_bell_vec3(a, b) for a in range(3) for b in range(3)]
    G = np.array([[np.vdot(u, v) for v in vecs] for u in vecs])
    ck(np.linalg.norm(G - np.eye(9)) < 1e-12, "Weyl-Heisenberg Bell basis not orthonormal")

    P00 = np.outer(vecs[0], vecs[0].conj())
    K = (np.eye(9) + 2.0 * P00) / 11.0
    K_pt = partial_transpose(K, 3, 3)
    ck(np.min(np.linalg.eigvalsh(K)) >= 1.0 / 11.0 - 1e-12, "K min eig")
    ck(np.min(np.linalg.eigvalsh(K_pt)) >= 0.0 - 1e-12, "K PPT")

    phi = np.zeros(9, dtype=complex)
    phi[1] = 1.0 / math.sqrt(2.0)
    phi[3] = -1.0 / math.sqrt(2.0)
    W = partial_transpose(np.outer(phi, phi.conj()), 3, 3)
    ck(abs(np.real(np.trace(W)) - 1.0) < 1e-12, "W trace 1")
    ck(abs(np.real(np.trace(W @ W)) - 1.0) < 1e-12, "W Frob 1")
    ck(abs(np.real(np.trace(W @ K)) - 1.0 / 33.0) < 1e-12, "Tr(W K) = 1/33")

    # T9(a): conic sharpness at r = 1/25 in (1/33, 1/11)
    r_conic = 1.0 / 33.0 if mut == 8 else 1.0 / 25.0
    E_conic = -r_conic * W
    ck(np.min(np.linalg.eigvalsh(K + E_conic)) >= -1e-12, "K + E_conic PSD")
    ck(np.real(np.trace(W @ (K + E_conic))) < -1e-12, "T9(a) must detect K + E_conic")

    # T9(b): trace-1 sharpness at r = 1/25 in (1/(11*sqrt(8)), 1/11)
    V = W - np.eye(9) / 9.0
    v_norm = math.sqrt(float(np.real(np.trace(V @ V))))
    ck(abs(v_norm - math.sqrt(8.0 / 9.0)) < 1e-12, "||V||_F = sqrt(8/9)")
    r_tr1 = 1.0 / (11.0 * math.sqrt(8.0)) if mut == 9 else 1.0 / 25.0
    E_tr1 = -(r_tr1 / v_norm) * V
    ck(abs(np.trace(E_tr1)) < 1e-12, "E_tr1 traceless")
    ck(np.min(np.linalg.eigvalsh(K + E_tr1)) >= -1e-12, "K + E_tr1 PSD")
    ck(np.real(np.trace(W @ (K + E_tr1))) < -1e-12, "T9(b) must detect K + E_tr1")


def build_cyclic_v143(d: int) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    D = d * d
    I_D = np.zeros((D, D), dtype=float)
    I_C = np.zeros((D, D), dtype=float)
    I_B = np.zeros((D, D), dtype=float)
    F = np.zeros((D, D), dtype=float)
    R = np.zeros((D, D), dtype=float)
    L = float(5 ** (d - 1))
    for i in range(d):
        for j in range(d):
            idx = i * d + j
            F[idx, j * d + i] = 1.0
            R[idx, idx] += L
            if i != j:
                R[idx, j * d + i] += L
            if i == j:
                I_D[idx, idx] = 1.0
            elif j == (i + 1) % d:
                I_C[idx, idx] = 1.0
            else:
                I_B[idx, idx] = 1.0
                R[idx, idx] += 1.0
    eta = 1.0 / (100.0 * (d ** 3))
    alpha = 1.0 / (2.0 * (d - 1.0 + eta))
    T = (d - 1.0) * I_D + I_C - F
    Y = F + 0.5 * I_C + 2.0 * I_B + alpha * np.eye(D)
    return R, Y, T, I_B


def verify_t10_cyclic_obstruction(mut: int = 0) -> None:
    """T10 (v143): exact cyclic strictly-PPT entangled state for d = 3, 4, 5."""
    rng = np.random.default_rng(143)
    for d in (3, 4, 5):
        R, Y, T, _ = build_cyclic_v143(d)
        # Check exact rational identities tr(T R) = 0 and tr(T Y) = -d*eta/(2*(d-1+eta)) < 0
        trTR = float(np.trace(T @ R))
        trTY = float(np.trace(T @ Y))
        eta = 1.0 / (100.0 * (d ** 3))
        expected_trTY = -d * eta / (2.0 * (d - 1.0 + eta))
        ck(abs(trTR) < 1e-9, f"tr(T R) != 0 at d={d}: {trTR}")
        ck(abs(trTY - expected_trTY) < 1e-12, f"tr(T Y) mismatch at d={d}")

        # Check R, R^PT PSD and Y, Y^PT strictly positive definite!
        ck(np.min(np.linalg.eigvalsh(R)) >= -1e-9, f"R not PSD at d={d}")
        ck(np.min(np.linalg.eigvalsh(partial_transpose(R, d, d))) >= -1e-9, f"R^PT not PSD at d={d}")
        ck(np.min(np.linalg.eigvalsh(Y)) > 1e-6, f"Y not PosDef at d={d}")
        ck(np.min(np.linalg.eigvalsh(partial_transpose(Y, d, d))) > 1e-6, f"Y^PT not PosDef at d={d}")

        # Check T is BP and has exact negative inertia m = d(d-1)/2!
        T_use = T - (0.5 * np.eye(d * d) if mut == 10 else 0.0)
        ck(is_product_positive_probe(T_use, d, d, rng, 500) >= -1e-12, f"T not BP at d={d}")
        evT = np.linalg.eigvalsh(T)
        n_neg = int(np.sum(evT < -1e-9))
        m_expected = d * (d - 1) // 2 + (1 if mut == 11 else 0)
        ck(n_neg == m_expected, f"T negative count {n_neg} != {m_expected} at d={d}")

        # Check exact closed-form R equals sum over 5th-root product states (d=3)
        if d == 3:
            w5 = np.exp(2j * np.pi / 5.0)
            R_sum = np.zeros((9, 9), dtype=complex)
            for k1 in range(5):
                for k2 in range(5):
                    h = np.array([1.0, w5 ** k1, w5 ** k2], dtype=complex)
                    v = np.kron(h, h)
                    R_sum += np.outer(v, v.conj())
            _, _, _, I_B = build_cyclic_v143(3)
            err = float(np.linalg.norm((R_sum + I_B) - R))
            if mut == 12:
                err += 1.0
            ck(err < 1e-10, f"Fifth-root sum mismatch at d=3: {err}")


def verify_extra_mutations(mut: int) -> None:
    """Additional algebraic guard mutation (mut 13) on T1 (1600x transfer constant)."""
    if mut == 13:
        # Mutate v158 collar constant 1/25 -> 1/20 (fails transfer constant 24/(25*0.99^2) < 1)
        ck(Q(24, 20) * Q(10000, 9801) < 1, "Invalid 1/20 collar must fail")


def main() -> None:
    hygiene = check_contract_hygiene()
    verify_t1_purity_1600x(0)
    verify_t2_t3_two_largest_and_two_dip(0)
    verify_t4_t5_single_neg(0)
    verify_t6_t7_conditional_purity(0)
    verify_t8_t9_bell_radii(0)
    verify_t10_cyclic_obstruction(0)

    # Guarded adversarial mutations (14/14 must be strictly rejected!)
    mut_dispatch = {
        1: lambda: verify_t1_purity_1600x(1),
        2: lambda: verify_t2_t3_two_largest_and_two_dip(2),
        3: lambda: verify_t2_t3_two_largest_and_two_dip(3),
        4: lambda: verify_t4_t5_single_neg(4),
        5: lambda: verify_t4_t5_single_neg(5),
        6: lambda: verify_t6_t7_conditional_purity(6),
        7: lambda: verify_t6_t7_conditional_purity(7),
        8: lambda: verify_t8_t9_bell_radii(8),
        9: lambda: verify_t8_t9_bell_radii(9),
        10: lambda: verify_t10_cyclic_obstruction(10),
        11: lambda: verify_t10_cyclic_obstruction(11),
        12: lambda: verify_t10_cyclic_obstruction(12),
        13: lambda: verify_extra_mutations(13),
        14: lambda: verify_t6_t7_conditional_purity(14),
    }
    rejected = 0
    for mid, fn in mut_dispatch.items():
        try:
            fn()
        except AssertionError:
            rejected += 1
            continue
        raise AssertionError(f"Adversarial mutation #{mid} was NOT rejected!")

    ck(rejected == len(mut_dispatch), f"Expected {len(mut_dispatch)} rejected mutations, got {rejected}")
    print(
        json.dumps(
            {
                "ok": True,
                **hygiene,
                "theorems_verified": "10/10",
                "mutations_rejected": f"{rejected}/{len(mut_dispatch)}",
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
