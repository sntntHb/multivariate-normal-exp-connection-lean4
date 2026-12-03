# Multivariate Normal Statistical Lie Groups: Non-Existence of Left-Invariant Semi-Riemannian Metrics for Exponential and $\alpha$-Connections (`ARXC-30086`, Inoguchi Problem 3)

[![Verify Lean 4](https://github.com/sntntHb/multivariate-normal-exp-connection-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/multivariate-normal-exp-connection-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24776967.svg)](https://doi.org/10.5281/zenodo.24776967)
[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24776966.svg)](https://doi.org/10.5281/zenodo.24776966)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4153](https://img.shields.io/badge/unsolved--science-PR%20%234153-purple.svg)](https://github.com/Okidoki9903/unsolved-science/pull/4153)

This repository resolves **Problem 3** of **Section 1** (Jun-ichi Inoguchi, communicated by Hiroshi Matsuzoe) in *Open problems in information geometry: a discussion at FDIG 2025* ([arXiv:2509.06989v1](https://arxiv.org/abs/2509.06989v1)):

> **Problem 3 (Jun-ichi Inoguchi):** Let $\mathcal{N}$ be the statistical Lie group of multivariate normal distributions. Are there any left invariant semi-Riemannian metrics on $\mathcal{N}$ whose Levi-Civita connection is the exponential connection?

---

## Main Results

| Scope | Answer | Obstruction Mechanism |
|---|---|---|
| **Exponential connection $\nabla^{(e)} = \nabla^{(1)}$** (`no_left_invariant_metric_for_exp_connection`) | **NO** for every $n \ge 1$ | Along scaling generator $X_0 = (0, I_n) \neq 0$, $\nabla^{(e)}$ acts as $(v, M) \mapsto (-v, -2M)$ with nonzero trace $-n(n+2)$, forcing $h \equiv 0$. |
| **All $\alpha$-connections ($\alpha \neq 0$, including $\nabla^{(m)} = \nabla^{(-1)}$)** (`no_left_invariant_metric_for_alpha_connection`) | **NO** for every $n \ge 1$ | Since $\nabla^{(0)}$ vanishes along $X_0$, $\nabla^{(\alpha)}$ acts along $X_0$ as $(-\alpha v, -2\alpha M)$, forcing $-2\alpha h = -3\alpha h = -4\alpha h = 0$. |
| **All Cholesky realizations** | **NO** for every $n \ge 1$ | Holds identically for lower-triangular covariance ($\Sigma = L L^\top$), upper-triangular covariance ($\Sigma = U U^\top$), and lower-triangular precision ($\Sigma^{-1} = L L^\top$). |

---

## Proof Summary

### 1. Statistical Lie Group Structure

Parameterizing $\Sigma = L L^\top$ identifies $\mathcal{N}_n$ with the solvable Lie group $\mathbb{R}^n \rtimes L_n^+$ having bracket $[(v_1, M_1), (v_2, M_2)] = (M_1 v_2 - M_2 v_1, [M_1, M_2])$. Gaussian score moments give the Fisher metric $g^F$, the totally symmetric Amari–Chentsov tensor $C$, and (with $S_i = M_i + M_i^\top$) the exponential connection:

$$\nabla^{(e)}_{X_1} X_2 = \bigl(-M_1^\top v_2 - S_2 v_1,\; -\pi_t(M_1^\top S_2 + S_2 M_1)\bigr).$$

### 2. Vanishing of $\nabla^{(0)}$ along $X_0$ (`koszul_levi_civita_at_X0`)

For the scaling generator $X_0 = (0, I_n) \neq 0$, Koszul's identity vanishes identically:

$$2 g^F\bigl(\nabla^{(0)}_{X_0} Y, Z\bigr) = g^F([X_0, Y], Z) + g^F([Z, X_0], Y) - g^F([Y, Z], X_0) = \langle v_2, v_3\rangle - \langle v_3, v_2\rangle - 2\mathrm{tr}([M_2, M_3]) = 0.$$

### 3. Metric Compatibility Obstruction (`no_left_invariant_metric_for_alpha_connection`)

Since $\nabla^{(\alpha)}$ acts along $X_0$ via $(v, M) \mapsto (-\alpha v, -2\alpha M)$, the left-invariant metric-compatibility identity

$$h\bigl(\nabla^{(\alpha)}_{X_0} Y, Z\bigr) + h\bigl(Y, \nabla^{(\alpha)}_{X_0} Z\bigr) = 0$$

multiplies the $(v,v)$, $(v,M)$, $(M,v)$, and $(M,M)$ blocks of $h$ by $-2\alpha$, $-3\alpha$, $-3\alpha$, and $-4\alpha$. For $\alpha \neq 0$, bilinearity forces $h(X_0, Z) = 0$ for all $Z$, contradicting non-degeneracy.

---

## Repository Contents

* [MultivariateNormalNoLeftInvariantMetric.lean](MultivariateNormalNoLeftInvariantMetric.lean) — Pure Lean 4 (`v4.36.0`) formalization (2,499 lines, zero external imports, all 9 checked declarations depend strictly on `[propext, Quot.sound]`, including an instantiated $\mathbb{Q}$ model).
* [verify_all.py](verify_all.py) — Independent pure-stdlib Python rational verifier across $n = 1..4$ and three Cholesky conventions (exit code `0`).
* [paper/multivariate_normal_exp_connection.tex](paper/multivariate_normal_exp_connection.tex) — Standalone LaTeX manuscript with complete proofs and 2024–2026 prior-art audit.
* `lean-toolchain`, `CITATION.cff`, `.zenodo.json`, `LICENSE` — Reproducibility and archival metadata.

## Reproducibility

```bash
lean MultivariateNormalNoLeftInvariantMetric.lean
python verify_all.py
```
