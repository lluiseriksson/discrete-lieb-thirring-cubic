# Sharp Discrete Lieb–Thirring Constants for $\gamma \ge 3$, Exact Cubic Trace Remainder, Band-Edge Dimensional Transition, and Refutation of the Discrete Binary Dichotomy on $\mathbb{Z}$

[![AIRR Record](https://img.shields.io/badge/AIRR-ARR--2026--CHEQPWD7ZF86W042-1f6feb)](https://airr.science/papers/ARR-2026-CHEQPWD7ZF86W042/)
[![License: MIT](https://img.shields.io/badge/Code%20License-MIT-green.svg)](LICENSE)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20pure--Init-blueviolet.svg)](lean/DiscreteLT.lean)

Companion verification repository for:

> **Lluis Eriksson**, *Sharp Discrete Lieb–Thirring Constants for $\gamma \ge 3$, Exact Cubic Trace Remainder, Band-Edge Dimensional Transition at $d=4$, and Unconditional Refutation of the Discrete Binary Dichotomy on $\mathbb{Z}$*, AIRR Working Paper [`ARR-2026-CHEQPWD7ZF86W042`](https://airr.science/papers/ARR-2026-CHEQPWD7ZF86W042/) (2026).

## Summary of Main Results

1. **Exact Simultaneous-Truncation Cubic Remainder & All-Dimension Commutator SOS Identities (Theorem 1):**
   Building on the convex-second-derivative matrix trace inequality $\operatorname{Tr} f(A+B) \le \sum_{i,j} W_{ij} f(a_i+b_j)$ of Kumar and Meka (arXiv:2611.33774, Nov 2026), we establish an independent exact nonnegative Frobenius-squared integral identity for $f(t)=t_+^3$:
   $$\sum_{i,j} W_{ij}(a_i+b_j)_+^3 - \operatorname{Tr}(A+B)_+^3 = 3\int_{\mathbb{R}} \Bigl(\|(Z_s)_- P_s\|_F^2 + \|(Z_s)_+ Q_s\|_F^2\Bigr)\,ds,$$
   together with its exact equality characterization, second-variation sharpness of $\gamma=3$, and explicit all-dimension commutator sum-of-squares identities for $\Delta_4, \Delta_6, \Delta_8$ (with $\Delta_4$ and $\Delta_6$ formally proved for all $n \ge 1$ in pure-`Init` Lean 4.36.0).
2. **Exact Sharp All-Dimension Discrete Lieb–Thirring Constants for $\gamma \ge 3$ & Exponential Dimensional Divergence (Theorem 2):**
   For every $d \ge 1$ and every $\gamma \ge 3$, $L_{\gamma,d}^{\mathrm{disc}} = W_{\gamma,d} := \sup_{v>0} \mathbb{E}[(v-S_d)_+^\gamma]/v^{\gamma+d/2}$ is exact and sharp, with universal $\gamma \to \infty$ ratio
   $$\lim_{\gamma\to\infty}\frac{L_{\gamma,d}^{\mathrm{disc}}}{L_{\gamma,d}^{\mathrm{cl}}} = \kappa_*^d, \qquad \kappa_* = \sup_{u>0}\sqrt{2\pi u}\,e^{-u}I_0(u) = 1.175163372073964564\ldots$$
3. **Algebraic Constants in $d=1,2,3$ and Universal Band-Edge Dimensional Transition at $d=4$ for $\gamma=3$ (Theorem 3):**
   The band-top sign polynomial $P_d(2d) = 4d(2d^2 - 9d + 6)$ flips sign between $d=3$ ($-36$) and $d=4$ ($+32$). For $d \in \{1,2,3\}$, the unique maximizer $v_d > 4d$ is algebraic; for **every $d \ge 4$**, $v_d < 4d$ lies strictly inside the Brillouin band $[0, 4d]$.
4. **Exact 1D Crossovers and Breakdown of the Continuum Threshold $\gamma_c=3/2$ (Theorem 4):**
   Legendre duality with the discrete Gagliardo–Nirenberg inequality yields exact crossovers $\gamma_{\mathrm{site}} = 2.623371846586528900\ldots$ and $\gamma_{\mathrm{one}} = 2.82593292038749319\ldots$, and exact-$\mathbb{Q}$ proof of $L_{3/2,1}^{(1),\mathrm{disc}} > 1/4 = L_\delta(3/2) > W_{3/2,1} > 3/16 = L_{3/2,1}^{\mathrm{cl}}$.
5. **Unconditional Refutation of the Discrete Binary Dichotomy on $\mathbb{Z}$ (Theorem 5):**
   An explicit finite period-2 alternating potential $(a=10.837,\, b=2.498)$ beats $\max(L_{\gamma,1}^{(1),\mathrm{disc}}, W_{\gamma,1})$ across the entire continuous interval $\gamma \in [\gamma_{\mathrm{one}}, 2.9281]$ via certified log-concavity, refuting the single-bound-state-or-Weyl dichotomy on $\mathbb{Z}$.

## Certified Key Constants

| Quantity | Certified Value | Method |
|---|---|---|
| $v_1,\; W_{3,1}$ ($d=1$) | $v_1 = 10.946621276662894401\ldots$, $W_{3,1} = 0.177373766298412232\ldots$ | Exact-$\mathbb{Q}$ + 320-bit Arb |
| $v_2,\; W_{3,2}$ ($d=2$) | $v_2 = 12.391646690891294306\ldots$, $W_{3,2} = 0.029333393668406573\ldots$ | Exact-$\mathbb{Q}$ + 320-bit Arb |
| $v_3,\; W_{3,3}$ ($d=3$) | $v_3 = 13.798069601441412882\ldots$, $W_{3,3} = 0.004564417216647044\ldots$ | Exact-$\mathbb{Q}$ + 320-bit Arb |
| $v_4,\; W_{3,4}$ ($d=4$, in-band) | $v_4 = 15.174599292425536542\ldots < 16$, $W_{3,4} = 0.000672998343152965\ldots > \frac{11}{16384}$ | Simplex series + 320-bit Arb |
| $\kappa_*$ ($\gamma\to\infty$ Bessel ratio) | $1.175163372073964564\ldots$ at $u_* = 0.789978421343567958\ldots$ | 320-bit Arb |
| $\gamma_{\mathrm{site}}$ (1D single-site crossing) | $2.623371846586528900\ldots$ | 320-bit Arb |
| $\gamma_{\mathrm{one}}$ (1D unrestricted 1-state crossing) | $2.82593292038749319\ldots \in (2.82593292038749319, 2.82593292038749320)$ | 320-bit Arb ($L \ge 20$ uniform) |

## Reproducing All Verifications

### 1. AST-Pure Exact-$\mathbb{Q}$ Zero-Float Verification
```bash
python3 python/verify_zero_float.py
```
Uses Python standard library only (`ast`, `fractions`, `math` forbidden; `AST_PURITY: (0, 0, 0)`).

### 2. Hardened 320-Bit Arb Interval Certification & Full Pytest Suite
```bash
pip install -r requirements.txt
python3 python/certify_arb.py
pytest -W error python/test_suite.py
```

### 3. Standalone Pure-`Init` Lean 4.36.0 Formalization & Axiom Audit
```bash
cd lean
lake build
lake env lean -DwarningAsError=true DiscreteLT.lean
lake env lean -DwarningAsError=true AuditAxioms.lean
```
All 11 theorems compile with **0 warnings, 0 `sorryAx`, 0 `Classical.choice`, 0 `native_decide`, 0 `trustCompiler`** (axioms strictly in `[]` or `[propext, Quot.sound]`).

## Repository Structure

- `python/verify_zero_float.py`: AST-pure exact-$\mathbb{Q}$ zero-float verifier (moment/SOS identities, $\gamma=2$ counterexample, $P_d(2d)$ dimensional transition, Kronecker-packed in-band monotonicity, $\gamma=3/2$ breakdown).
- `python/certify_arb.py`: 320-bit Arb (`python-flint`) interval-arithmetic certifier for $W_{3,d}$ ($d=1..4$), $\kappa_*$, $\gamma_{\mathrm{site}}$, $\gamma_{\mathrm{one}}$, period-2 dichotomy refutation on $[2.62, 2.9281]$, and cubic remainder quadrature.
- `python/test_suite.py`: End-to-end `pytest -W error` test suite including negative controls and period-3 defect check.
- `lean/DiscreteLT.lean` & `lean/AuditAxioms.lean`: Standalone pure-`Init` Lean 4.36.0 formalization of `CyclicTraceRing` ($\Delta_4$, $\Delta_6$ SOS for all matrix dimensions), universal $d \ge 4$ band-edge transition, rational root brackets, $\gamma=3/2$ polynomial positivity, and $\gamma=2$ witness.
- `paper/paper.tex`: Complete LaTeX source of the manuscript (`CC-BY-4.0`).

## Attribution & Transparency

- **Prior Work Attribution:** The general matrix trace inequality $\operatorname{Tr} f(A+B) \le \sum_{i,j} W_{ij} f(a_i+b_j)$ for functions with convex second derivative was established by R. Kumar and R. Meka (*A Non-Commutative Binomial Theorem, Extensions, and Applications*, arXiv:2611.33774, Nov 2026, Theorems 4 & 9). No priority claim is made on that base matrix inequality; our contributions are the independent exact nonnegative simultaneous-truncation Frobenius-squared integral remainder and commutator SOS identities (Theorem 1) and the discrete Lieb–Thirring results on $\mathbb{Z}^d$ (Theorems 2–5).
- **AI Assistance:** Directed by Lluis Eriksson using Google Antigravity and GPT-6.3 Astra (Phase 1 exploratory verification), with independent blind dual-provider screening (Gemini + Claude Opus 5.5) prior to publication.
