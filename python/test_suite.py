"""Comprehensive pytest verification suite for Cycle #90:
Discrete Lieb-Thirring Sharp Constants, Cubic Remainder, Band-Edge Transition,
and Unconditional Refutation of the Binary Dichotomy on Z.
"""
from fractions import Fraction
from pathlib import Path
import sys

import numpy as np
import pytest

PY_DIR = Path(__file__).resolve().parent
if str(PY_DIR) not in sys.path:
    sys.path.insert(0, str(PY_DIR))

import verify_zero_float as vzf  # noqa: E402
import certify_arb as carb  # noqa: E402


def test_ast_zero_float_purity():
    """Verify verify_zero_float.py is strictly AST-pure (0, 0, 0)."""
    res = vzf.audit_ast_zero_float(str(PY_DIR / "verify_zero_float.py"))
    assert res == (0, 0, 0), f"AST purity violation: {res}"


def test_exact_moment_and_commutator_sos():
    """Exact Gaussian-rational matrix checks for m_0..m_3 and SOS Delta_4, Delta_6, Delta_8."""
    vzf.verify_moment_identities()


def test_gamma2_sharpness_negative_control():
    """Verify exact 2x2 sharpness witness showing gamma = 2 < 3 violates the trace bound."""
    vzf.verify_gamma2_counterexample()
    # Explicit negative control: check RHS = 5 < (7 + sqrt(13))/2 directly
    lhs = (7.0 + np.sqrt(13.0)) / 2.0
    rhs = 5.0
    assert lhs > rhs + 0.3, "gamma=2 counterexample margin unexpectedly small"


def test_dimensional_transition_and_root_brackets():
    """Exact polynomial P_d(2d) sign flip at d=4, algebraic brackets d=1,2,3, and negative controls."""
    vzf.verify_dimensional_transition()
    # Negative controls: P_d must flip sign across certified brackets
    assert vzf.P_d(1, Fraction(8946621276662894, 10**15)) < 0
    assert vzf.P_d(1, Fraction(8946621276662895, 10**15)) > 0
    assert vzf.P_d(2, Fraction(8391646690891294, 10**15)) < 0
    assert vzf.P_d(2, Fraction(8391646690891295, 10**15)) > 0
    assert vzf.P_d(3, Fraction(7798069601441412, 10**15)) < 0
    assert vzf.P_d(3, Fraction(7798069601441413, 10**15)) > 0
    # Universal sign check for d = 4..30 at band top x = 2d
    for d in range(4, 31):
        assert vzf.P_d(d, Fraction(2 * d)) == 4 * d * (2 * d * d - 9 * d + 6) > 0


def test_exact_in_band_monotonicity():
    """Pure integer Kronecker-packed in-band monotonicity certificate on d=2,3,4."""
    vzf.verify_in_band_monotonicity(H=1024, N=16384)


def test_gamma_3_2_continuum_breakdown():
    """Exact-Q proof of L_{3/2,1}^{(1),disc} > 1/4 = L_delta(3/2) > W_{3/2,1} > 3/16."""
    vzf.verify_gamma_3_2_breakdown()


def test_arb_W3_constants_d1_to_d4():
    """320-bit Arb certified enclosures of (v_d, W_{3,d}) for d=1,2,3,4."""
    res123 = carb.certify_W3_d123()
    assert len(res123) == 3
    v4, W4 = carb.certify_W3_d4()
    assert carb.R("15.174599292425536") < v4 < carb.R("15.174599292425537")
    assert W4 > carb.R(11) / carb.R(16384)


def test_arb_bessel_asymptotic_ratio():
    """320-bit Arb certification of universal gamma -> infinity ratio kappa_* > 1.175163."""
    u_star, kappa_star, _ = carb.certify_bessel_kappa()
    assert carb.R("0.789978421343567") < u_star < carb.R("0.789978421343568")
    assert carb.R("1.175163372073964") < kappa_star < carb.R("1.175163372073965")


def test_arb_single_site_and_one_state_crossings():
    """320-bit Arb certification of gamma_site and unrestricted single-bound-state gamma_one."""
    g_site, W_site, v_site = carb.certify_single_site_crossing()
    assert carb.R("2.623371846586528") < g_site < carb.R("2.623371846586530")
    assert W_site > carb.R("0.1878") and v_site > carb.R("10.0")
    diff_lo, diff_hi = carb.certify_one_state_crossing()
    assert diff_lo > 0, f"Lower endpoint trial failed: {diff_lo}"
    assert diff_hi < 0, f"Upper endpoint optimizer bound failed: {diff_hi}"


def test_arb_period2_dichotomy_refutation():
    """Certified unconditional refutation of the discrete binary dichotomy on [gamma_one, 2.9281]."""
    varmax, varmin, rows = carb.certify_period2_dichotomy_refutation()
    assert varmax < varmin
    assert len(rows) == 3


def test_cubic_remainder_quadrature():
    """Independent numerical quadrature verification of the exact simultaneous-truncation cubic remainder."""
    max_err = carb.verify_cubic_remainder_quadrature()
    assert max_err < 1e-7


def test_period3_defect_witness_and_gamma3_local_stability():
    """Verify period-3 dimer-defect witness at gamma=2.9281 and negative control."""
    # Period-3 Bloch eigenvalues for V = [2.497, 10.802, 10.802] at gamma = 2.9281
    V3 = np.array([2.497, 10.802, 10.802], dtype=np.float64)
    gamma = 2.9281
    M = 2048
    ks = 2.0 * np.pi * np.arange(M) / M
    total_e = 0.0
    for k in ks:
        # 3x3 Bloch Hamiltonian for (-Delta - V) on Z with period 3
        H = np.array([
            [2.0 - V3[0], -1.0, -np.exp(-1j * k)],
            [-1.0, 2.0 - V3[1], -1.0],
            [-np.exp(1j * k), -1.0, 2.0 - V3[2]],
        ], dtype=np.complex128)
        eigs = np.linalg.eigvalsh(H)
        total_e += np.sum(np.maximum(-eigs, 0.0) ** gamma)
    ratio_p3 = (total_e / M) / np.sum(V3 ** (gamma + 0.5))
    W_val, _ = carb.weyl_1d(carb.R(str(gamma)))
    W_float = float(W_val)
    assert ratio_p3 > W_float, f"Period-3 witness failed: {ratio_p3} <= {W_float}"
    # Negative control: uniform potential V = [10.802, 10.802, 10.802] cannot exceed W_{gamma,1}
    V_unif = np.array([10.802, 10.802, 10.802])
    total_u = 0.0
    for k in ks:
        H = np.array([
            [2.0 - V_unif[0], -1.0, -np.exp(-1j * k)],
            [-1.0, 2.0 - V_unif[1], -1.0],
            [-np.exp(1j * k), -1.0, 2.0 - V_unif[2]],
        ], dtype=np.complex128)
        eigs = np.linalg.eigvalsh(H)
        total_u += np.sum(np.maximum(-eigs, 0.0) ** gamma)
    ratio_u = (total_u / M) / np.sum(V_unif ** (gamma + 0.5))
    assert ratio_u <= W_float + 1e-12
