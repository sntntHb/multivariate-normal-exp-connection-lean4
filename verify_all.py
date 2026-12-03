#!/usr/bin/env python3
"""
Independent pure-stdlib (exact rational Fraction) verification of the resolution of
Inoguchi's Problem 3 (arXiv:2509.06989v1, Section 1, Problem 3):
  There exists NO left-invariant semi-Riemannian metric on the statistical Lie group N_n
  of n-variate normal distributions whose Levi-Civita connection is the exponential
  connection nabla^(e) (nor any alpha-connection nabla^(alpha) with alpha != 0).

Zero external dependencies (Python stdlib only: fractions, itertools, sys).
"""

from fractions import Fraction
import itertools
import sys


# ---------------------------------------------------------------------------
# Exact rational linear algebra helpers
# ---------------------------------------------------------------------------

def zeros(r, c):
    return [[Fraction(0) for _ in range(c)] for _ in range(r)]


def eye(n):
    M = zeros(n, n)
    for i in range(n):
        M[i][i] = Fraction(1)
    return M


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub(A, B):
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(c, A):
    return [[c * A[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_mul(A, B):
    r, k, c = len(A), len(B), len(B[0])
    out = zeros(r, c)
    for i in range(r):
        for j in range(c):
            s = Fraction(0)
            for t in range(k):
                s += A[i][t] * B[t][j]
            out[i][j] = s
    return out


def mat_vec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def mat_T(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def vec_add(u, v):
    return [u[i] + v[i] for i in range(len(u))]


def vec_sub(u, v):
    return [u[i] - v[i] for i in range(len(u))]


def vec_scale(c, u):
    return [c * u[i] for i in range(len(u))]


def dot(u, v):
    return sum(u[i] * v[i] for i in range(len(u)))


def mat_inv(A):
    n = len(A)
    aug = [A[i][:] + eye(n)[i][:] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("Singular matrix")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = Fraction(1) / aug[col][col]
        aug[col] = [x * inv_p for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                f = aug[r][col]
                aug[r] = [aug[r][j] - f * aug[col][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def nullspace_dim(rows, n_vars):
    """Exact rank-nullity over Q via RREF."""
    M = [r[:] for r in rows]
    m = len(M)
    piv_col = 0
    rank = 0
    for r in range(m):
        while piv_col < n_vars:
            piv = None
            for rr in range(r, m):
                if M[rr][piv_col] != 0:
                    piv = rr
                    break
            if piv is not None:
                break
            piv_col += 1
        if piv_col >= n_vars:
            break
        M[r], M[piv] = M[piv], M[r]
        inv_p = Fraction(1) / M[r][piv_col]
        M[r] = [x * inv_p for x in M[r]]
        for rr in range(m):
            if rr != r and M[rr][piv_col] != 0:
                f = M[rr][piv_col]
                M[rr] = [M[rr][j] - f * M[r][j] for j in range(n_vars)]
        rank += 1
        piv_col += 1
    return n_vars - rank


# ---------------------------------------------------------------------------
# Dual-jet arithmetic for exact first derivatives at arbitrary points (mu, L)
# ---------------------------------------------------------------------------

class Dual:
    """Exact first-order jet a + b*eps (eps^2 = 0) over Q."""
    __slots__ = ("val", "der")

    def __init__(self, val, der=0):
        self.val = Fraction(val)
        self.der = Fraction(der)

    def __add__(self, other):
        o = other if isinstance(other, Dual) else Dual(other)
        return Dual(self.val + o.val, self.der + o.der)

    def __radd__(self, other):
        return Dual(other) + self

    def __sub__(self, other):
        o = other if isinstance(other, Dual) else Dual(other)
        return Dual(self.val - o.val, self.der - o.der)

    def __rsub__(self, other):
        return Dual(other) - self

    def __neg__(self):
        return Dual(-self.val, -self.der)

    def __mul__(self, other):
        o = other if isinstance(other, Dual) else Dual(other)
        return Dual(self.val * o.val, self.val * o.der + self.der * o.val)

    def __rmul__(self, other):
        return Dual(other) * self

    def __truediv__(self, other):
        o = other if isinstance(other, Dual) else Dual(other)
        return Dual(
            self.val / o.val,
            (self.der * o.val - self.val * o.der) / (o.val * o.val),
        )

    def __rtruediv__(self, other):
        return Dual(other) / self


def dual_mat_inv(A):
    n = len(A)
    aug = [
        [A[i][j] for j in range(n)] + [Dual(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if aug[r][col].val != 0:
                piv = r
                break
        assert piv is not None
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_p = Dual(1) / aug[col][col]
        aug[col] = [x * inv_p for x in aug[col]]
        for r in range(n):
            if r != col and (aug[r][col].val != 0 or aug[r][col].der != 0):
                f = aug[r][col]
                aug[r] = [aug[r][j] - f * aug[col][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


# ---------------------------------------------------------------------------
# Gaussian moments for exact Amari-Chentsov cubic tensor
# ---------------------------------------------------------------------------

def double_factorial_moment(k):
    """E[Z^k] for Z ~ N(0, 1)."""
    if k % 2 == 1:
        return Fraction(0)
    res = Fraction(1)
    for m in range(1, k, 2):
        res *= m
    return res


def poly_expectation_N0I(poly_terms):
    """
    poly_terms: dict mapping tuple(exponents) -> Fraction
    Returns E[poly(X)] for X ~ N(0, I_n).
    """
    total = Fraction(0)
    for exps, coeff in poly_terms.items():
        prod = coeff
        for k in exps:
            prod *= double_factorial_moment(k)
        total += prod
    return total


def add_poly(p1, p2):
    out = dict(p1)
    for k, v in p2.items():
        nv = out.get(k, Fraction(0)) + v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def mul_poly(p1, p2):
    out = {}
    for k1, v1 in p1.items():
        for k2, v2 in p2.items():
            k = tuple(a + b for a, b in zip(k1, k2))
            out[k] = out.get(k, Fraction(0)) + v1 * v2
    return {k: v for k, v in out.items() if v != 0}


def score_poly_N0I(n, v, M):
    """
    Directional derivative of log p(x; mu, Sigma) at (0, I_n) along (v, S = M + M^T):
      d_ell = -1/2 tr(S) + v^T x + 1/2 x^T S x
    """
    S = mat_add(M, mat_T(M))
    zero_exp = (0,) * n
    p = {zero_exp: -Fraction(1, 2) * mat_trace(S)}
    for i in range(n):
        if v[i] != 0:
            e = [0] * n
            e[i] = 1
            p = add_poly(p, {tuple(e): v[i]})
    for i in range(n):
        for j in range(n):
            if S[i][j] != 0:
                e = [0] * n
                e[i] += 1
                e[j] += 1
                p = add_poly(p, {tuple(e): Fraction(1, 2) * S[i][j]})
    return p


# ---------------------------------------------------------------------------
# Verification for Lie group G_n = R^n \rtimes T_n^+
# ---------------------------------------------------------------------------

def build_basis(n, upper=False):
    tri = []
    for i in range(n):
        for j in range(n):
            if (not upper and i >= j) or (upper and i <= j):
                tri.append((i, j))
    basis = []
    for r in range(n):
        v = [Fraction(1 if i == r else 0) for i in range(n)]
        basis.append((v, zeros(n, n)))
    for (a, b) in tri:
        M = zeros(n, n)
        M[a][b] = Fraction(1)
        basis.append(([Fraction(0)] * n, M))
    return basis, tri


def lie_bracket(X, Y):
    v1, M1 = X
    v2, M2 = Y
    v = vec_sub(mat_vec(M1, v2), mat_vec(M2, v1))
    M = mat_sub(mat_mul(M1, M2), mat_mul(M2, M1))
    return (v, M)


def gF_id(X, Y):
    v1, M1 = X
    v2, M2 = Y
    S1 = mat_add(M1, mat_T(M1))
    S2 = mat_add(M2, mat_T(M2))
    return dot(v1, v2) + Fraction(1, 2) * mat_trace(mat_mul(S1, S2))


def pi_tri(S, upper=False):
    """Inverse of M -> M + M^T on triangular matrices."""
    n = len(S)
    M = zeros(n, n)
    for i in range(n):
        for j in range(n):
            if i == j:
                M[i][j] = Fraction(1, 2) * S[i][j]
            elif (not upper and i > j) or (upper and i < j):
                M[i][j] = S[i][j]
    return M


def alpha_exp_formula(X, Y, upper=False):
    """
    Exact formula for nabla^(e)_X Y at identity:
      (-M1^T v2 - (M2^T + M2) v1, -pi_t(M1^T (M2^T + M2) + (M2^T + M2) M1))
    """
    v1, M1 = X
    v2, M2 = Y
    S2 = mat_add(M2, mat_T(M2))
    v = vec_sub(vec_scale(Fraction(-1), mat_vec(mat_T(M1), v2)), mat_vec(S2, v1))
    S_new = mat_add(mat_mul(mat_T(M1), S2), mat_mul(S2, M1))
    M = mat_scale(Fraction(-1), pi_tri(S_new, upper=upper))
    return (v, M)


def nat_coords_at_dual(mu_d, L_d, precision_mode=False):
    """Compute natural coordinates (th1, Th2) in Dual arithmetic."""
    n = len(mu_d)
    if not precision_mode:
        # Sigma = L * L^T
        L_T = [[L_d[j][i] for j in range(n)] for i in range(n)]
        Sigma = [[sum(L_d[i][k] * L_T[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        Omega = dual_mat_inv(Sigma)
    else:
        # Sigma^{-1} = L * L^T
        L_T = [[L_d[j][i] for j in range(n)] for i in range(n)]
        Omega = [[sum(L_d[i][k] * L_T[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    th1 = [sum(Omega[i][j] * mu_d[j] for j in range(n)) for i in range(n)]
    Th2 = [[Dual(Fraction(-1, 2)) * Omega[i][j] for j in range(n)] for i in range(n)]
    out = list(th1)
    for i in range(n):
        for j in range(i, n):
            out.append(Th2[i][j])
    return out


def left_invariant_field_at_dual(mu_d, L_d, Y, precision_mode=False):
    """Pushforward dL_{(mu, L)}(v, M) in (mu, L) coordinates."""
    n = len(mu_d)
    v, M = Y
    if not precision_mode:
        d_mu = [sum(L_d[i][j] * Dual(v[j]) for j in range(n)) for i in range(n)]
    else:
        L_inv = dual_mat_inv(L_d)
        L_inv_T = [[L_inv[j][i] for j in range(n)] for i in range(n)]
        d_mu = [sum(L_inv_T[i][j] * Dual(v[j]) for j in range(n)) for i in range(n)]
    d_L = [[sum(L_d[i][k] * Dual(M[k][j]) for k in range(n)) for j in range(n)] for i in range(n)]
    return d_mu, d_L


def eval_Y_in_nat_coords_dual(mu_d, L_d, Y, precision_mode=False):
    """Evaluate components of left-invariant field Y in natural coordinates (th1, Th2)."""
    n = len(mu_d)
    d_mu, d_L = left_invariant_field_at_dual(mu_d, L_d, Y, precision_mode=precision_mode)
    # Apply d(nat_coords) to (d_mu, d_L) using a second nested perturbation?
    # Better: directly use exact formulas for d(th1), d(Th2) in Dual arithmetic!
    if not precision_mode:
        L_T = [[L_d[j][i] for j in range(n)] for i in range(n)]
        Sigma = [[sum(L_d[i][k] * L_T[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        Omega = dual_mat_inv(Sigma)
        # dSigma = d_L * L^T + L * d_L^T
        d_L_T = [[d_L[j][i] for j in range(n)] for i in range(n)]
        dSigma = [
            [
                sum(d_L[i][k] * L_T[k][j] + L_d[i][k] * d_L_T[k][j] for k in range(n))
                for j in range(n)
            ]
            for i in range(n)
        ]
        # dOmega = -Omega * dSigma * Omega
        Om_dS = [[sum(Omega[i][k] * dSigma[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        dOmega = [[-sum(Om_dS[i][k] * Omega[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    else:
        L_T = [[L_d[j][i] for j in range(n)] for i in range(n)]
        Omega = [[sum(L_d[i][k] * L_T[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        d_L_T = [[d_L[j][i] for j in range(n)] for i in range(n)]
        dOmega = [
            [
                sum(d_L[i][k] * L_T[k][j] + L_d[i][k] * d_L_T[k][j] for k in range(n))
                for j in range(n)
            ]
            for i in range(n)
        ]
    # d(th1) = dOmega * mu + Omega * d_mu
    d_th1 = [
        sum(dOmega[i][j] * mu_d[j] + Omega[i][j] * d_mu[j] for j in range(n))
        for i in range(n)
    ]
    # d(Th2) = -1/2 dOmega
    d_Th2 = [[Dual(Fraction(-1, 2)) * dOmega[i][j] for j in range(n)] for i in range(n)]
    out = list(d_th1)
    for i in range(n):
        for j in range(i, n):
            out.append(d_Th2[i][j])
    return out


def verify_dimension(n, upper=False, precision_mode=False):
    basis, tri = build_basis(n, upper=upper)
    dim = len(basis)
    assert dim == n + n * (n + 1) // 2

    # 1. Verify Lie bracket skew-symmetry and Jacobi identity on basis
    for i in range(dim):
        for j in range(dim):
            b1 = lie_bracket(basis[i], basis[j])
            b2 = lie_bracket(basis[j], basis[i])
            assert b1[0] == vec_scale(Fraction(-1), b2[0])
            assert b1[1] == mat_scale(Fraction(-1), b2[1])
            # Closure in triangular Lie algebra
            for r in range(n):
                for c in range(n):
                    if (not upper and r < c) or (upper and r > c):
                        assert b1[1][r][c] == 0
    for i in range(dim):
        for j in range(dim):
            for k in range(dim):
                t1 = lie_bracket(basis[i], lie_bracket(basis[j], basis[k]))
                t2 = lie_bracket(basis[j], lie_bracket(basis[k], basis[i]))
                t3 = lie_bracket(basis[k], lie_bracket(basis[i], basis[j]))
                assert vec_add(vec_add(t1[0], t2[0]), t3[0]) == [Fraction(0)] * n
                assert mat_add(mat_add(t1[1], t2[1]), t3[1]) == zeros(n, n)

    # 2. Verify Fisher metric G_mat is symmetric and invertible
    G_mat = [[gF_id(basis[i], basis[j]) for j in range(dim)] for i in range(dim)]
    assert G_mat == mat_T(G_mat)
    G_inv = mat_inv(G_mat)

    # 3. Verify Koszul Levi-Civita connection N0
    N0 = [zeros(dim, dim) for _ in range(dim)]
    for i in range(dim):
        for j in range(dim):
            rhs = []
            for k in range(dim):
                val = (
                    gF_id(lie_bracket(basis[i], basis[j]), basis[k])
                    - gF_id(lie_bracket(basis[j], basis[k]), basis[i])
                    + gF_id(lie_bracket(basis[k], basis[i]), basis[j])
                ) / Fraction(2)
                rhs.append(val)
            coeffs = mat_vec(G_inv, rhs)
            for s in range(dim):
                N0[i][s][j] = coeffs[s]

    # Verify N0 torsion-free and metric-compatible
    for i in range(dim):
        for j in range(dim):
            diff_v = [Fraction(0)] * n
            diff_M = zeros(n, n)
            for s in range(dim):
                c = N0[i][s][j] - N0[j][s][i]
                diff_v = vec_add(diff_v, vec_scale(c, basis[s][0]))
                diff_M = mat_add(diff_M, mat_scale(c, basis[s][1]))
            br = lie_bracket(basis[i], basis[j])
            assert diff_v == br[0] and diff_M == br[1]
            # Metric compatibility: G_mat * N0[i] + N0[i]^T * G_mat == 0
        M_compat = mat_add(mat_mul(G_mat, N0[i]), mat_mul(mat_T(N0[i]), G_mat))
        assert M_compat == zeros(dim, dim)

    # Verify N0_{X0} == 0 for X0 = (0, I_n)
    diag_indices = [n + idx for idx, (a, b) in enumerate(tri) if a == b]
    N0_X0 = zeros(dim, dim)
    for idx in diag_indices:
        N0_X0 = mat_add(N0_X0, N0[idx])
    assert N0_X0 == zeros(dim, dim)

    # 4. Verify Amari-Chentsov cubic tensor C via exact Gaussian moments (for n <= 3; for n=4 use formula)
    if not precision_mode and n <= 3:
        scores = [score_poly_N0I(n, b[0], b[1]) for b in basis]
        for i in range(dim):
            for j in range(dim):
                for k in range(dim):
                    C_ijk = poly_expectation_N0I(mul_poly(mul_poly(scores[i], scores[j]), scores[k]))
                    v1, M1 = basis[i]
                    v2, M2 = basis[j]
                    v3, M3 = basis[k]
                    S1, S2, S3 = mat_add(M1, mat_T(M1)), mat_add(M2, mat_T(M2)), mat_add(M3, mat_T(M3))
                    C_form = (
                        dot(v1, mat_vec(S2, v3))
                        + dot(v2, mat_vec(S3, v1))
                        + dot(v3, mat_vec(S1, v2))
                        + mat_trace(mat_mul(mat_mul(S1, S2), S3))
                    )
                    assert C_ijk == C_form

    # 5. Verify exponential connection N1 via natural-coordinate Dual differentiation
    # Check at BOTH identity (mu=0, L=I) AND a non-identity point (mu, L) to prove left-invariance!
    test_points = [
        ([Fraction(0)] * n, eye(n)),
        (
            [Fraction(i + 1, 2) for i in range(n)],
            [
                [
                    Fraction(2 if i == j else (1 if ((not upper and i > j) or (upper and i < j)) else 0), 1)
                    for j in range(n)
                ]
                for i in range(n)
            ],
        ),
    ]

    N1_mats = []
    for mu0, L0 in test_points:
        # Jacobian matrix J[r][q] = (basis[r] in natural coords)_q at (mu0, L0)
        mu0_d = [Dual(x, 0) for x in mu0]
        L0_d = [[Dual(x, 0) for x in row] for row in L0]
        J0 = [
            [x.val for x in eval_Y_in_nat_coords_dual(mu0_d, L0_d, basis[r], precision_mode=precision_mode)]
            for r in range(dim)
        ]
        J0_inv = mat_inv(J0)

        N1 = [zeros(dim, dim) for _ in range(dim)]
        for p in range(dim):
            # Perturb (mu0, L0) along left-invariant field basis[p]
            d_mu_p, d_L_p = left_invariant_field_at_dual(mu0_d, L0_d, basis[p], precision_mode=precision_mode)
            mu_eps = [Dual(mu0[i], d_mu_p[i].val) for i in range(n)]
            L_eps = [[Dual(L0[i][j], d_L_p[i][j].val) for j in range(n)] for i in range(n)]
            for r in range(dim):
                Y_theta = eval_Y_in_nat_coords_dual(mu_eps, L_eps, basis[r], precision_mode=precision_mode)
                dY_theta = [x.der for x in Y_theta]
                # nabla^e_{E_p} E_r = sum_s (sum_q dY_theta[q] * J0_inv[q][s]) E_s
                for s in range(dim):
                    N1[p][s][r] = sum(dY_theta[q] * J0_inv[q][s] for q in range(dim))
        N1_mats.append(N1)

    # Left-invariance of nabla^(e): N1 at identity == N1 at non-identity point!
    assert N1_mats[0] == N1_mats[1], "nabla^(e) failed left-invariance check!"
    N1 = N1_mats[0]

    # Verify N1 matches closed-form alpha_exp_formula (in covariance mode) and Amari-Chentsov T!
    if not precision_mode:
        for i in range(dim):
            for j in range(dim):
                v_f, M_f = alpha_exp_formula(basis[i], basis[j], upper=upper)
                v_n = [Fraction(0)] * n
                M_n = zeros(n, n)
                for s in range(dim):
                    v_n = vec_add(v_n, vec_scale(N1[i][s][j], basis[s][0]))
                    M_n = mat_add(M_n, mat_scale(N1[i][s][j], basis[s][1]))
                assert v_f == v_n and M_f == M_n

        # Also verify N1 = N0 - 1/2 T where gF(T(X,Y), Z) = C(X,Y,Z)
        for i in range(dim):
            for j in range(dim):
                v1, M1 = basis[i]
                v2, M2 = basis[j]
                S1, S2 = mat_add(M1, mat_T(M1)), mat_add(M2, mat_T(M2))
                for k in range(dim):
                    v3, M3 = basis[k]
                    S3 = mat_add(M3, mat_T(M3))
                    C_ijk = (
                        dot(v1, mat_vec(S2, v3))
                        + dot(v2, mat_vec(S3, v1))
                        + dot(v3, mat_vec(S1, v2))
                        + mat_trace(mat_mul(mat_mul(S1, S2), S3))
                    )
                    T_col = [2 * (N0[i][s][j] - N1[i][s][j]) for s in range(dim)]
                    lhs = sum(G_mat[k][s] * T_col[s] for s in range(dim))
                    assert lhs == C_ijk

    # 6. Verify operator at X0 = (0, I_n) and trace = +- n(n+2)
    N1_X0 = zeros(dim, dim)
    for idx in diag_indices:
        N1_X0 = mat_add(N1_X0, N1[idx])
    expected_sign = 1 if precision_mode else -1
    for i in range(n):
        assert N1_X0[i][i] == expected_sign * 1
    for i in range(n, dim):
        assert N1_X0[i][i] == expected_sign * 2
    for i in range(dim):
        for j in range(dim):
            if i != j:
                assert N1_X0[i][j] == 0
    assert mat_trace(N1_X0) == expected_sign * n * (n + 2)

    # 7. Exact linear system check: H * N^(alpha)_p + (N^(alpha)_p)^T * H = 0 for symmetric H
    # Unknowns: upper triangular entries of H (dim*(dim+1)//2 variables)
    var_idx = {}
    idx_cnt = 0
    for i in range(dim):
        for j in range(i, dim):
            var_idx[(i, j)] = idx_cnt
            idx_cnt += 1
    n_vars = idx_cnt

    def solve_compat_dim(alpha_val):
        eqs = []
        for p in range(dim):
            Np = mat_add(mat_scale(1 - alpha_val, N0[p]), mat_scale(alpha_val, N1[p]))
            for i in range(dim):
                for j in range(i, dim):
                    row = [Fraction(0)] * n_vars
                    # (H * Np)[i,j] + (Np^T * H)[i,j] = sum_k H[i,k]*Np[k,j] + sum_k Np[k,i]*H[k,j]
                    for k in range(dim):
                        a, b = (i, k) if i <= k else (k, i)
                        row[var_idx[(a, b)]] += Np[k][j]
                        c, d = (k, j) if k <= j else (j, k)
                        row[var_idx[(c, d)]] += Np[k][i]
                    if any(x != 0 for x in row):
                        eqs.append(row)
        return nullspace_dim(eqs, n_vars)

    if not precision_mode:
        # For alpha = 0 (Levi-Civita of gF), gF is a solution so nullspace >= 1
        assert solve_compat_dim(Fraction(0)) >= 1
        # For alpha != 0 (exp: 1, mixture: -1, and 2, 1/2), ONLY H = 0 solves compatibility!
        for a_val in [Fraction(1), Fraction(-1), Fraction(2), Fraction(1, 2)]:
            assert solve_compat_dim(a_val) == 0
    else:
        assert solve_compat_dim(Fraction(1)) == 0


def main():
    for n in [1, 2, 3, 4]:
        verify_dimension(n, upper=False, precision_mode=False)
        print(f"[PASS] n={n} lower-triangular covariance group (dim={n + n*(n+1)//2})")
    for n in [1, 2, 3]:
        verify_dimension(n, upper=True, precision_mode=False)
        print(f"[PASS] n={n} upper-triangular covariance group (dim={n + n*(n+1)//2})")
        verify_dimension(n, upper=False, precision_mode=True)
        print(f"[PASS] n={n} lower-triangular precision group (dim={n + n*(n+1)//2})")
    print("ALL VERIFICATIONS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
