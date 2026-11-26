"""Theorem 6.20 of the note: the Lie-algebra computations of its proof, for g = 1, 2, 3 (d = 2g + 1).

Coordinates: Lambda = Z_p y_1 + W with W = <y_2, ..., y_d>, and the alternating form on W whose hyperbolic pairs
are (y_2, y_3), (y_4, y_5), ...  Then L := Lie T_K = Hom(Lambda/W, W) (+) gl(W) is the space of d x d matrices
with zero first row (dimension d^2 - d), and sp = sp(W) is embedded with zero first row and column, with the
basis J^-1 S (S = E_ij + E_ji, i <= j, J the matrix of the form).

(1) Dimensions of the generated Lie algebras, in exact rational arithmetic.  gamma = [[1, 0], [t, B]] with
    t = y_2 + 3 r (r a random integer vector) and B = 1: the translation of Theorem 6.5 or 6.14, in the worst case
    where nothing beyond its reduction modulo p (p = 3) is used; gamma' = [[1, 0], [0, B']] with
    B' = diag(2, 1, ..., 1) on (y_2, ..., y_d): the linear part of Proposition 6.17 (one pair scaled, the others
    fixed), which is not conformally symplectic.  Checked:
      sp and Ad(gamma) sp generate a Lie algebra of dimension 2g^2 + 3g (= dim W + dim sp(W));
      for g >= 2, sp and Ad(gamma') sp generate one of dimension 4g^2 - 1 (= dim sl(W));
      for g >= 2, sp, Ad(gamma) sp and Ad(gamma') sp generate one of dimension d^2 - d - 1 = 4g^2 + 2g - 1
      (= dim W + dim sl(W), and no more since brackets have trace 0); for g = 1 the first algebra already has
      dimension d^2 - d - 1 = 5.
    So the Lie algebra of Gamma_K has dimension at least d^2 - d - 1 = 5, 19, 41 for g = 1, 2, 3.
(2) The commutant of sp acting on L by the adjoint action, modulo the prime l = 1000003: of dimension 3 for g = 1
    and 4 for g = 2 (the whole basis of sp); for g = 3 the commutant of three random elements of sp (integer
    coefficients in [-3, 3]) has dimension 4, and it contains End_sp(L).  A rank can only drop modulo l, so these
    numbers bound the rational dimension of End_sp(L) from above; the projections onto the summands of
    L = W + sp(W) + Lambda^2_0 W + Q_p (Lambda^2_0 W = 0 for g = 1) bound it from below.  So End_sp(L) has
    dimension 4 for g >= 2 and 3 for g = 1, and L is a direct sum of pairwise non-isomorphic absolutely irreducible
    sp-modules.
    Method: for g = 1, 2 the rank modulo l of the linear system (I (x) A - A^T (x) I) vec(Phi) = 0 (A = ad X,
    X running through the basis of sp); for g = 3, where Phi has 1764 entries, the same dimension is computed by
    spinning up a basis of L from standard basis vectors under the three matrices: Phi is determined by the images
    of the starting vectors, and A Phi = Phi A is a linear condition on these images.  The two methods are
    compared at g = 1, 2.
Standard library only; fixed seeds.  The exit status is 1 if a check fails.
"""
import itertools
import random
import sys
from fractions import Fraction

ELL = 1000003


class Checks:
    def __init__(self):
        self.count = 0
        self.failed = []

    def __call__(self, ok, ref, text):
        self.count += 1
        if not ok:
            self.failed.append(f'{ref}: {text}')
        print(f"  {'ok  ' if ok else 'FAIL'}  {ref:<13} {text}", flush=True)


CHECK = Checks()


# ------------------------------------------------------------------------------------- matrices

def zeros(n, m=None):
    return [[0] * (n if m is None else m) for _ in range(n)]


def identity(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def matmul(A, B):
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(row, col)) for col in Bt] for row in A]


def transpose(A):
    return [list(r) for r in zip(*A)]


def inverse_fraction(M):
    """exact inverse by Gauss-Jordan elimination over Q"""
    n = len(M)
    A = [[Fraction(x) for x in row] + [Fraction(int(i == j)) for j in range(n)] for i, row in enumerate(M)]
    for c in range(n):
        piv = next(i for i in range(c, n) if A[i][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        iv = 1 / A[c][c]
        A[c] = [x * iv for x in A[c]]
        for i in range(n):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[c])]
    Mi = [row[n:] for row in A]
    assert matmul(M, Mi) == identity(n) and matmul(Mi, M) == identity(n)
    return Mi


def form_matrix(g):
    J = zeros(2 * g)
    for i in range(g):
        J[2 * i][2 * i + 1] = 1
        J[2 * i + 1][2 * i] = -1
    return J


def sp_basis(g):
    """the basis J^-1 S of {A : A^T J + J A = 0}, S = E_ij + E_ji (i <= j)"""
    n = 2 * g
    J = form_matrix(g)
    Jinv = [[-x for x in row] for row in J]           # J^-1 = -J for this J
    basis = []
    for i in range(n):
        for j in range(i, n):
            S = zeros(n)
            S[i][j] = 1
            S[j][i] = 1
            A = matmul(Jinv, S)
            T = [[x + y for x, y in zip(r1, r2)] for r1, r2 in zip(matmul(transpose(A), J), matmul(J, A))]
            assert all(x == 0 for row in T for x in row)
            basis.append(A)
    assert len(basis) == 2 * g * g + g
    return basis


def embed(A, d):
    X = zeros(d)
    for i, row in enumerate(A):
        for j, x in enumerate(row):
            X[1 + i][1 + j] = x
    return X


# ------------------------------------------------------------------------------------- (1) Lie algebras

def span_dim(mats):
    """rank over Q of a list of matrices (flattened row by row), and the reduced rows as matrices"""
    shape = (len(mats[0]), len(mats[0][0]))
    basis = []                                        # (pivot, row)
    for m in mats:
        r = [Fraction(x) for row in m for x in row]
        for piv, b in basis:
            if r[piv] != 0:
                c = r[piv] / b[piv]
                r = [x - c * y for x, y in zip(r, b)]
        nz = next((k for k, x in enumerate(r) if x != 0), None)
        if nz is not None:
            basis.append((nz, r))
    return len(basis), [[b[i * shape[1]:(i + 1) * shape[1]] for i in range(shape[0])] for _, b in basis]


def bracket(X, Y):
    return [[a - b for a, b in zip(r1, r2)] for r1, r2 in zip(matmul(X, Y), matmul(Y, X))]


def lie_closure(gens):
    """dimension of the Lie algebra generated: add the brackets of a basis until the dimension is stable"""
    dim, B = span_dim(gens)
    while True:
        new = list(B)
        for X, Y in itertools.combinations(B, 2):
            new.append(bracket(X, Y))
        dim2, B2 = span_dim(new)
        if dim2 == dim:
            return dim
        dim, B = dim2, B2


def generated_dimensions(g, p=3, lam=2, seed=0):
    rnd = random.Random(seed)
    d = 2 * g + 1
    sp = [embed(A, d) for A in sp_basis(g)]
    t = [0] * (2 * g)
    t[0] = 1
    t = [x + p * rnd.randrange(-2, 3) for x in t]     # t = y_2 + p r
    gamma = [[Fraction(x) for x in row] for row in identity(d)]
    for i in range(2 * g):
        gamma[1 + i][0] = Fraction(t[i])
    gi = inverse_fraction(gamma)
    adg = [matmul(matmul(gamma, X), gi) for X in sp]
    res = {'t': t, 'gamma': lie_closure(sp + adg)}
    if g >= 2:
        gp = [[Fraction(x) for x in row] for row in identity(d)]
        gp[1][1] = Fraction(lam)
        gpi = inverse_fraction(gp)
        adgp = [matmul(matmul(gp, X), gpi) for X in sp]
        res['gamma_prime'] = lie_closure(sp + adgp)
        res['all'] = lie_closure(sp + adg + adgp)
    return res


# ------------------------------------------------------------------------------------- (2) commutants mod l

def ad_on_t(X, d, ell):
    """the matrix of ad X = [X, .] on L, basis E_ij (i = 1..d-1, j = 0..d-1), modulo ell"""
    tb = [(i, j) for i in range(1, d) for j in range(d)]
    pos = {b: k for k, b in enumerate(tb)}
    Xi = [[x % ell for x in row] for row in X]
    A = zeros(len(tb))
    for k, (i, j) in enumerate(tb):
        C = {}
        for a in range(d):                            # X E_ij: column j receives column i of X
            if Xi[a][i]:
                C[(a, j)] = (C.get((a, j), 0) + Xi[a][i]) % ell
        for b in range(d):                            # E_ij X: row i receives row j of X
            if Xi[j][b]:
                C[(i, b)] = (C.get((i, b), 0) - Xi[j][b]) % ell
        for (a, b), v in C.items():
            if v:
                assert a >= 1, 'L is not stable'
                A[pos[(a, b)]][k] = v
    return A


def sparse_rank(rows, ell):
    """rank modulo ell of a list of sparse rows (dicts column -> value), the rows taken in order of length"""
    pivots = {}
    for row in sorted(rows, key=len):
        r = dict(row)
        while r:
            c = min(r)
            pr = pivots.get(c)
            if pr is None:
                iv = pow(r[c], -1, ell)
                pivots[c] = {k: v * iv % ell for k, v in r.items()}
                break
            f = r[c]
            for k, v in pr.items():
                nv = (r.get(k, 0) - f * v) % ell
                if nv:
                    r[k] = nv
                else:
                    r.pop(k, None)
    return len(pivots)


def commutant_dim_linear_system(mats, ell):
    """nt^2 - rank of the stacked systems (I (x) A - A^T (x) I) vec(Phi) = 0, vec by columns"""
    nt = len(mats[0])
    rows = []
    for A in mats:
        for c in range(nt):
            for r in range(nt):
                row = {}
                for rr in range(nt):                  # (A Phi)[r][c] = sum_rr A[r][rr] Phi[rr][c]
                    if A[r][rr]:
                        key = c * nt + rr
                        row[key] = (row.get(key, 0) + A[r][rr]) % ell
                for cc in range(nt):                  # (Phi A)[r][c] = sum_cc Phi[r][cc] A[cc][c]
                    if A[cc][c]:
                        key = cc * nt + r
                        row[key] = (row.get(key, 0) - A[cc][c]) % ell
                row = {k: v for k, v in row.items() if v}
                if row:
                    rows.append(row)
    return nt * nt - sparse_rank(rows, ell)


def commutant_dim_spin(mats, ell):
    """dim {Phi : A Phi = Phi A for all A in mats} modulo ell, by spinning up a basis b_0, ..., b_{n-1} of
    F_ell^n: each b_l is a standard basis vector (a seed) or A b_q for an earlier b_q.  For Phi in the commutant,
    Phi(b_l) = P_l u, where u collects the images of the seeds (P_l = A P_q for b_l = A b_q); conversely every u
    defines Phi by these values on the basis, and A Phi = Phi A is a linear condition on u."""
    n = len(mats[0])

    def matvec(A, v):
        return [sum(a * x for a, x in zip(row, v)) % ell for row in A]

    basis, origin, ech = [], [], {}

    def try_add(v, orig):
        w = v[:]
        while True:
            nz = next((k for k, x in enumerate(w) if x), None)
            if nz is None:
                return False
            if nz not in ech:
                break
            f, e = w[nz], ech[nz]
            w = [(x - f * y) % ell for x, y in zip(w, e)]
        iv = pow(w[nz], -1, ell)
        ech[nz] = [x * iv % ell for x in w]
        basis.append(v)
        origin.append(orig)
        return True

    nseeds = 0
    for j in range(n):
        if len(basis) == n:
            break
        if not try_add([int(k == j) for k in range(n)], ('seed', nseeds)):
            continue
        nseeds += 1
        q = len(basis) - 1
        while q < len(basis):
            for k, A in enumerate(mats):
                if len(basis) < n:
                    try_add(matvec(A, basis[q]), ('child', q, k))
            q += 1
    assert len(basis) == n
    m = nseeds * n                                     # unknowns: the images of the seeds
    P = []
    for orig in origin:
        if orig[0] == 'seed':
            s = orig[1]
            P.append([[int(c == s * n + a) for c in range(m)] for a in range(n)])
        else:
            _, q, k = orig
            A, Pq = mats[k], P[q]
            Pl = []
            for a in range(n):
                acc = [0] * m
                for b in range(n):
                    if A[a][b]:
                        acc = [x + A[a][b] * y for x, y in zip(acc, Pq[b])]
                Pl.append([x % ell for x in acc])
            P.append(Pl)
    # S = (b_0 ... b_{n-1}) and its inverse modulo ell
    S = [[basis[l][a] for l in range(n)] for a in range(n)]
    M = [S[i][:] + [int(i == j) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next(i for i in range(c, n) if M[i][c])
        M[c], M[piv] = M[piv], M[c]
        iv = pow(M[c][c], -1, ell)
        M[c] = [x * iv % ell for x in M[c]]
        for i in range(n):
            if i != c and M[i][c]:
                f = M[i][c]
                M[i] = [(x - f * y) % ell for x, y in zip(M[i], M[c])]
    Sinv = [row[n:] for row in M]
    # Phi = (P_0 u ... P_{n-1} u) S^-1: column l of Phi is Q_l u with Q_l = sum_i Sinv[i][l] P_i
    Q = []
    for l in range(n):
        Ql = [[0] * m for _ in range(n)]
        for i in range(n):
            c = Sinv[i][l]
            if c:
                for a in range(n):
                    Ql[a] = [x + c * y for x, y in zip(Ql[a], P[i][a])]
        Q.append([[x % ell for x in row] for row in Ql])
    rows = []
    for A in mats:
        for l in range(n):
            # column l of A Phi - Phi A:  A Q_l - sum_c Q_c A[c][l]
            C = [[0] * m for _ in range(n)]
            for a in range(n):
                for b in range(n):
                    if A[a][b]:
                        C[a] = [x + A[a][b] * y for x, y in zip(C[a], Q[l][b])]
            for c in range(n):
                if A[c][l]:
                    for a in range(n):
                        C[a] = [x - A[c][l] * y for x, y in zip(C[a], Q[c][a])]
            for row in C:
                row = {k: x % ell for k, x in enumerate(row) if x % ell}
                if row:
                    rows.append(row)
    return m - sparse_rank(rows, ell), nseeds


def main():
    print('Theorem 6.20 of the note: Lie-algebra dimensions (exact over Q) and commutants (modulo 1000003)')
    print('(1) the Lie algebras generated by sp, Ad(gamma) sp and Ad(gamma\') sp')
    for g in (1, 2, 3):
        d = 2 * g + 1
        r = generated_dimensions(g)
        head = f"g = {g}, d = {d}, t = y_2 + 3 r = {tuple(r['t'])}:"
        CHECK(r['gamma'] == 2 * g * g + 3 * g, 'Theorem 6.20',
              f"{head} sp + Ad(gamma) sp generates dimension {r['gamma']} = 2g^2 + 3g")
        if g >= 2:
            CHECK(r['gamma_prime'] == 4 * g * g - 1, 'Theorem 6.20',
                  f"{head} sp + Ad(gamma') sp generates dimension {r['gamma_prime']} = 4g^2 - 1")
            CHECK(r['all'] == d * d - d - 1, 'Theorem 6.20',
                  f"{head} sp + Ad(gamma) sp + Ad(gamma') sp generates dimension {r['all']} = d^2 - d - 1")
        else:
            CHECK(r['gamma'] == d * d - d - 1, 'Theorem 6.20', f"{head} this is d^2 - d - 1 = {d * d - d - 1}")
    print('(2) the commutant of sp on L = Lie T_K (adjoint action), modulo l = 1000003')
    for g in (1, 2):
        d = 2 * g + 1
        mats = [ad_on_t(embed(A, d), d, ELL) for A in sp_basis(g)]
        dim_sys = commutant_dim_linear_system(mats, ELL)
        dim_spin, ns = commutant_dim_spin(mats, ELL)
        want = 3 if g == 1 else 4
        CHECK(dim_sys == want, 'Theorem 6.20',
              f'g = {g}: dim End_sp(L) = {dim_sys} modulo l (linear system, {len(mats)} basis elements of sp)')
        CHECK(dim_spin == dim_sys, 'method', f'g = {g}: spinning up a basis ({ns} seeds) gives the same: {dim_spin}')
    g, d = 3, 7
    rnd = random.Random(5)
    B = sp_basis(g)
    gens = []
    for _ in range(3):
        coeffs = [rnd.randrange(-3, 4) for _ in B]
        A = [[sum(c * M[i][j] for c, M in zip(coeffs, B)) for j in range(2 * g)] for i in range(2 * g)]
        gens.append(embed(A, d))
    mats = [ad_on_t(X, d, ELL) for X in gens]
    dim_spin, ns = commutant_dim_spin(mats, ELL)
    CHECK(dim_spin == 4, 'Theorem 6.20',
          f'g = 3: the commutant of three random elements of sp on L has dimension {dim_spin} modulo l '
          f'(spinning up a basis, {ns} seeds), so dim End_sp(L) <= 4')
    nf = len(CHECK.failed)
    print(f'summary: {CHECK.count} checks, {CHECK.count - nf} passed, {nf} failed')
    for line in CHECK.failed:
        print(f'  failed: {line}')
    return 1 if nf else 0


if __name__ == '__main__':
    sys.exit(main())
