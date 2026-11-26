"""Sections 6.5 and 6.6 of the note: the group-ring computations at level s, in finite models.

Model.  G = <s, t | t^e = 1, s^f = t^u, s t s^-1 = t^q> is a finite metacyclic group (t of order e prime to p;
|G| may be divisible by p); it models the image of the tame quotient (s ~ sigma, t ~ tau).  chi0 : G -> (Z/p^s)^x
is a character that is nontrivial modulo p (the character chi_0^(s) of Section 6.5), R_s = (Z/p^s)[G], eps is the
augmentation, I_0^(s) the kernel of chi0 extended to R_s, and a^dag = sum a_g chi0(g) g^-1.  M is the free
R_s-module on the generators x_i that occur, and N = Pi(M) (+) Lambda^2(M), with the diagonal G-action on
Lambda^2, is the free model of M_2^(s) = P^{p,2,s}/P^{p,3,s}: the first summand receives the p^s-th powers (Pi_s),
the second the commutators (B_s).  theta_s = -s + chi0(s) e'_s, where e'_s is the idempotent of (Z/p^s)[<t>] with
t e'_s = chi0(t) e'_s.  The actual M_2^(s) is a quotient of N, so membership in theta_s N transfers to M_2^(s).
A change E of the relation lies in theta_s N exactly when the x_0-correction theta_s zeta = -E of Lemma 6.13(iv)
can be solved.  N is a direct sum of G-stable signed permutation modules (the free summands Pi(R_s x_i) and the
G-orbits of pairs of basis vectors); on each of them the equation is solved exactly by elimination over Z/p^s
(pivots of least p-adic valuation), and every solution found is checked.

Part 1: eight (group, character) pairs at s = 2 and s = 1, two of them also at s = 3, and a group of order 48 at
s = 2.  Checked:
  Lemma 6.13(i)     e'_s is a central idempotent with t e'_s = chi0(t) e'_s; the twisted product
                    (x_0^{b(1)} tau x_0^{b(tau)} tau ... x_0^{b(tau^{p-2})} tau)^{pi_p/(p-1)}, evaluated in
                    ((Z/p^s)[G] x_0) x| G with b a lift of chi0^-1, lies in (Z/p^s)[G] x_0 and equals e'_s x_0;
  Lemma 6.13(ii)    theta_s R_s = R_s theta_s = I_0^(s), and theta_s N = I_0^(s) N on every block used;
  Lemma 6.13(iii)   the adjoint rule: B_s(a u, v) - B_s(u, a^dag v) lies in I_0^(s) N and in theta_s N (random a,
                    u, v);
  Proposition 6.17  on (x_2, x_3) and, in even degree, on (x_3, x_4), with b = (a^dag)^-1 (a a group element or a
                    random unit): the change of the relation lies in theta_s N, and on coinvariants
                    y_j -> eps(a) y_j, y_{j+1} -> chi0(a)^-1 y_{j+1};
  Theorem 6.14      (for s = 1 the construction of Theorem 6.5) c = (rho_0 - chi0(rho_0))/(1 - chi0(rho_0)) has
                    eps(c) = 1 and c in I_0^(s); with mu = -c^dag(delta - delta^dag), nu = -c^dag delta c and a
                    random delta (x_1' = delta x_1, Lemma 6.13(v)), the change of the relation under x_1 -> x_1 w_c,
                    x_3 -> x_3 w_mu w_nu lies in theta_s N and in I_0^(s) N, and on coinvariants y_1 -> y_1 + y_2,
                    y_2 and y_3 fixed, modulo p^s;
  Proposition 6.21  even degree: (a) x_1 -> w_a, x_2 -> w_b, b = (a^dag)^-1, for a unit a with chi0(a) = 1 in
                    Z/p^s, obtained as in Lemma 6.18 by dividing a random unit by its value under chi0; (b) x_1 ->
                    x_1 w_{c x_3}, x_4 -> x_4 w_{-c^dag x_2} (c as above, or c plus a random element of I_0^(s) with
                    eps = 0): the change lies in theta_s N; on coinvariants y_1 -> eps(a) y_1 and y_2 fixed, resp.
                    y_1 -> y_1 + y_3 and the others fixed;
  controls          which must not be absorbed: in Proposition 6.17 b = a^-1 and b = 1; in Theorem 6.14 c = 1 (with
                    the mu, nu compensation), c in I_0^(s) without it, x_1 -> x_1 x_2 alone, and for s >= 2 the
                    element c + p (= c mod p, chi0 = p) and the element c built from a wrong lift of chi0(rho_0); in
                    Proposition 6.21(a) a unit with chi0(a) != 1, in 6.21(b) c = 1 and c = rho_0.  The functional
                    Phi_i(E) = sum_g chi0(g) [coefficient of Pi(g x_i) in E] vanishes on theta_s N; its value is
                    checked for these controls (and is 0 for Theorem 6.14);
  Remark 6.15       with the descending p-central series (F_p coefficients; the p^s-th power term falls into the
                    third step) the control c = 1 of Theorem 6.14 is absorbed; in the model of the example after
                    Theorem 6.3 (chi0 = 1 mod p^2, s = 2, even degree, x_1 -> x_1 x_2) the change Pi(x_2) is not in
                    theta_s N at level s = 2 (Phi_2 = 1), while it is 0 with the p-central series.
Part 2: seven further pairs at s = 1 (R = F_p[G], M = R x_2 + R x_3).  Checked: theta R = R theta = I_0; Lemma 6.18
(units a whose (eps(a), chi0(a)) is any given pair in F_p^x x F_p^x); Proposition 6.17 and eps(b) = chi0(a)^-1 for
group elements, random units and the units found for Lemma 6.18; the controls b = a^-1 and b = 1.
Exact arithmetic; standard library only; fixed seeds.  The exit status is 1 if a check fails.
"""
import random
import sys


# ------------------------------------------------------------------------------------------------ bookkeeping

class Checks:
    def __init__(self):
        self.count = 0
        self.failed = []

    def __call__(self, ok, ref, text):
        self.count += 1
        if not ok:
            self.failed.append(f'{ref}: {text}')
        print(f"  {'ok  ' if ok else 'FAIL'}  {ref:<17} {text}", flush=True)


CHECK = Checks()


def of(k, n):
    return f'{k} of {n}'


def vsum(P, *terms):
    """sum of c * v over the pairs (c, v) of a coefficient and a vector, modulo P"""
    out = [0] * len(terms[0][1])
    for c, v in terms:
        for k, x in enumerate(v):
            if x:
                out[k] += c * x
    return [x % P for x in out]


# ------------------------------------------------------------------------------- finite metacyclic groups

class Group:
    """G = <s, t | t^e = 1, s^f = t^u, s t s^-1 = t^q>; the element t^j s^i is (j, i), with index i*e + j."""

    def __init__(self, e, f, q, u):
        assert e >= 1 and f >= 1
        assert pow(q, f, e) == 1 % e, 'q^f != 1 mod e'
        assert ((q - 1) * u) % e == 0, '(q-1)u != 0 mod e'
        self.e, self.f, self.q, self.u = e, f, q, u
        self.els = [(j, i) for i in range(f) for j in range(e)]
        self.n = n = len(self.els)
        self.idx = {x: k for k, x in enumerate(self.els)}
        self.mt = mt = [[self.idx[self._mul(x, y)] for y in self.els] for x in self.els]
        for a in range(n):
            for b in range(n):
                ab = mt[a][b]
                for c in range(n):
                    assert mt[ab][c] == mt[a][mt[b][c]], 'not associative'
        self.one = self.idx[(0, 0)]
        self.inv = [mt[a].index(self.one) for a in range(n)]
        for a in range(n):
            assert mt[self.inv[a]][a] == self.one
        self.s = self.idx[(0, 1 % f)] if f > 1 else self.idx[(u % e, 0)]
        self.t = self.idx[(1 % e, 0)]
        assert self.pw(self.t, e) == self.one
        assert self.pw(self.s, f) == self.pw(self.t, u)
        assert mt[mt[self.s][self.t]][self.inv[self.s]] == self.pw(self.t, q)

    def _mul(self, x, y):
        (j1, i1), (j2, i2) = x, y
        e, f, q, u = self.e, self.f, self.q, self.u
        j = (j1 + pow(q, i1, e) * j2) % e if e > 1 else 0
        i = i1 + i2
        if i >= f:
            i -= f
            j = (j + u) % e if e > 1 else 0
        return (j, i)

    def pw(self, a, k):
        r = self.one
        for _ in range(k):
            r = self.mt[r][a]
        return r


# ------------------------------------------------------------------------------- linear algebra over Z/p^s

def _pivot(A, r, p, s):
    """(i, j, v): the first entry, in row-major order, of A[r:][r:] of least p-adic valuation v < s, or None"""
    rows = len(A)
    if not rows:
        return None
    cols = len(A[0])
    for v in range(s):
        m = p ** (v + 1)
        for i in range(r, rows):
            Ai = A[i]
            for j in range(r, cols):
                if Ai[j] % m:
                    return i, j, v
    return None


def smith_logorder(A, p, s):
    """log_p of the order of the Z/p^s-module spanned by the columns of A"""
    P = p ** s
    A = [[x % P for x in row] for row in A]
    rows = len(A)
    cols = len(A[0]) if rows else 0
    total, r = 0, 0
    while r < min(rows, cols):
        hit = _pivot(A, r, p, s)
        if hit is None:
            break
        i, j, v = hit
        if i != r:
            A[r], A[i] = A[i], A[r]
        if j != r:
            for row in A:
                row[r], row[j] = row[j], row[r]
        pv = p ** v
        ui = pow(A[r][r] // pv, -1, P)
        A[r] = Ar = [x * ui % P for x in A[r]]
        for k in range(r + 1, rows):
            if A[k][r]:
                c = A[k][r] // pv
                A[k] = [(x - c * y) % P for x, y in zip(A[k], Ar)]
        for jj in range(r + 1, cols):          # column operations clear the pivot row and touch no other row
            Ar[jj] = 0
        total += s - v
        r += 1
    return total


class ModSolver:
    """Solving A x = b over Z/p^s for a fixed matrix A.  The elimination (row operations recorded in U, column
    operations in V, pivots of least valuation) is done once; solve(b) applies U, solves the diagonal system,
    returns x = V y after checking A x = b, or None if there is no solution."""

    def __init__(self, A, p, s):
        self.p, self.s = p, s
        self.P = P = p ** s
        self.A0 = [[x % P for x in row] for row in A]
        rows, cols = len(self.A0), len(self.A0[0])
        self.cols = cols
        A = [row[:] for row in self.A0]
        U = [[1 if i == j else 0 for j in range(rows)] for i in range(rows)]
        V = [[1 if i == j else 0 for j in range(cols)] for i in range(cols)]
        piv, r = [], 0
        while r < min(rows, cols):
            hit = _pivot(A, r, p, s)
            if hit is None:
                break
            i, j, v = hit
            if i != r:
                A[r], A[i] = A[i], A[r]
                U[r], U[i] = U[i], U[r]
            if j != r:
                for row in A:
                    row[r], row[j] = row[j], row[r]
                for row in V:
                    row[r], row[j] = row[j], row[r]
            pv = p ** v
            ui = pow(A[r][r] // pv, -1, P)
            A[r] = Ar = [x * ui % P for x in A[r]]
            U[r] = Ur = [x * ui % P for x in U[r]]
            for k in range(r + 1, rows):
                if A[k][r]:
                    c = A[k][r] // pv
                    A[k] = [(x - c * y) % P for x, y in zip(A[k], Ar)]
                    U[k] = [(x - c * y) % P for x, y in zip(U[k], Ur)]
            if any(Ar[r + 1:]):
                d = [x // pv for x in Ar[r + 1:]]
                for row in V:
                    vr = row[r]
                    if vr:
                        row[r + 1:] = [(x - vr * y) % P for x, y in zip(row[r + 1:], d)]
                for jj in range(r + 1, cols):
                    Ar[jj] = 0
            piv.append(v)
            r += 1
        self.U, self.V, self.piv = U, V, piv

    def solve(self, b):
        P, p = self.P, self.p
        b0 = [x % P for x in b]
        bb = [sum(u * x for u, x in zip(row, b0)) % P for row in self.U]
        y = [0] * self.cols
        for i, v in enumerate(self.piv):
            pv = p ** v
            if bb[i] % pv:
                return None
            y[i] = (bb[i] // pv) % P
        if any(bb[len(self.piv):]):
            return None
        x = [sum(a * c for a, c in zip(row, y)) % P for row in self.V]
        assert all((sum(a * c for a, c in zip(row, x)) - bi) % P == 0 for row, bi in zip(self.A0, b0)), \
            'solution check failed'
        return x


def solve_mod(A, b, p, s):
    return ModSolver(A, p, s).solve(b)


# ------------------------------------------------------------------------------- the group ring R_s

class GroupRing:
    """R_s = (Z/p^s)[G] (elements are lists of coefficients) with a character chi0 : G -> (Z/p^s)^x given by
    chi0(s) and chi0(t)."""

    def __init__(self, G, p, s, chi_s, chi_t):
        self.G, self.p, self.s = G, p, s
        self.P = P = p ** s
        self.n = n = G.n
        self.chi = [pow(chi_t, j, P) * pow(chi_s, i, P) % P for (j, i) in G.els]
        for a in range(n):
            for b in range(n):
                assert self.chi[G.mt[a][b]] == self.chi[a] * self.chi[b] % P, 'chi0 is not a character'
        assert all(c % p for c in self.chi)
        self.chi_mod_p_trivial = all(c % p == 1 for c in self.chi)
        self._theta = None

    def zero(self):
        return [0] * self.n

    def g(self, a, c=1):
        v = [0] * self.n
        v[a] = c % self.P
        return v

    def scal(self, c):
        return self.g(self.G.one, c)

    def mul(self, x, y):
        P, mt = self.P, self.G.mt
        out = [0] * self.n
        nzy = [(b, yb) for b, yb in enumerate(y) if yb]
        for a, xa in enumerate(x):
            if xa:
                row = mt[a]
                for b, yb in nzy:
                    out[row[b]] += xa * yb
        return [v % P for v in out]

    def eps(self, x):
        return sum(x) % self.P

    def chi0(self, x):
        return sum(a * c for a, c in zip(x, self.chi)) % self.P

    def dag(self, x):
        P, inv, chi = self.P, self.G.inv, self.chi
        out = [0] * self.n
        for a, xa in enumerate(x):
            if xa:
                out[inv[a]] = (out[inv[a]] + xa * chi[a]) % P
        return out

    def left_mat(self, x):
        """matrix (list of rows) of y -> x y"""
        n, P, mt = self.n, self.P, self.G.mt
        A = [[0] * n for _ in range(n)]
        for a, xa in enumerate(x):
            if xa:
                row = mt[a]
                for b in range(n):
                    A[row[b]][b] += xa
        return [[v % P for v in r] for r in A]

    def right_mat(self, x):
        """matrix of y -> y x"""
        n, P, mt = self.n, self.P, self.G.mt
        A = [[0] * n for _ in range(n)]
        for a, xa in enumerate(x):
            if xa:
                for b in range(n):
                    A[mt[b][a]][b] += xa
        return [[v % P for v in r] for r in A]

    def is_unit(self, x):
        """x is a unit of R_s iff its reduction is a unit of F_p[G] (p R_s is nilpotent)"""
        p = self.p
        A = [[v % p for v in r] for r in self.left_mat([v % p for v in x])]
        return smith_logorder(A, p, 1) == self.n

    def inverse(self, x):
        if not self.is_unit(x):
            return None
        p, P = self.p, self.P
        A = [[v % p for v in r] for r in self.left_mat([v % p for v in x])]
        y = solve_mod(A, [v % p for v in self.scal(1)], p, 1)        # the inverse modulo p
        assert y is not None
        y = [v % P for v in y]
        two = self.scal(2)
        for _ in range(8):                                             # Newton: y <- y (2 - x y)
            y = self.mul(y, vsum(P, (1, two), (-1, self.mul(x, y))))
        one = self.scal(1)
        assert self.mul(x, y) == one and self.mul(y, x) == one
        return y

    def eprime(self):
        """the idempotent e'_s of (Z/p^s)[<t>] with t e'_s = chi0(t) e'_s (the order e of t is prime to p)"""
        G, P = self.G, self.P
        e = G.e
        assert e % self.p != 0
        ct = self.chi[G.t]
        out = [0] * self.n
        einv = pow(e, -1, P)
        for j in range(e):
            k = G.pw(G.t, j)
            out[k] = (out[k] + einv * pow(ct, -j, P)) % P
        return out

    def theta(self):
        """theta_s = -s + chi0(s) e'_s"""
        if self._theta is None:
            G = self.G
            self._theta = vsum(self.P, (-1, self.g(G.s)), (self.chi[G.s], self.eprime()))
        return self._theta

    def random(self, rnd):
        return [rnd.randrange(self.P) for _ in range(self.n)]

    def random_unit(self, rnd, tries=10000):
        for _ in range(tries):
            x = self.random(rnd)
            if self.is_unit(x):
                return x
        raise RuntimeError('no unit found')


# ------------------------------------------------------------------------------- the free model N of M_2^(s)

class ModelM2:
    """N = Pi(M) (+) Lambda^2(M), M the free R_s-module on the x_i, i in gens; the basis of M is (i, g), g in G.
    An element of N is a dict: ('pi', k) -> coefficient of Pi(e_k), ('w', (k, l)) -> coefficient of e_k ^ e_l
    (k < l), where e_k runs through the basis of M.  The blocks are ('pi', i) (a copy of R_s) and ('w', o) for
    the G-orbit o of a pair of basis vectors."""

    def __init__(self, R, gens):
        self.R = R
        G = R.G
        n = G.n
        self.gens = list(gens)
        self.Mb = [(i, a) for i in self.gens for a in range(n)]
        self.Mi = {b: k for k, b in enumerate(self.Mb)}
        self.nM = nM = len(self.Mb)
        self.actM = actM = [[self.Mi[(i, G.mt[g][a])] for (i, a) in self.Mb] for g in range(n)]
        self.orbits, self.where = [], {}
        for x in range(nM):
            for y in range(x + 1, nM):
                if (x, y) in self.where:
                    continue
                orb = []
                for g in range(n):
                    x2, y2 = actM[g][x], actM[g][y]
                    pr = (x2, y2) if x2 < y2 else (y2, x2)
                    if pr not in self.where:
                        self.where[pr] = (len(self.orbits), len(orb))
                        orb.append(pr)
                self.orbits.append(orb)
        self.theta_blocks = {}          # block -> matrix of theta_s on it, in the order of first use
        self._theta_solvers = {}
        self._I0_blocks = {}
        self._I0_solvers = {}

    def Mvec(self, coeffs):
        """the element sum_i r_i x_i of M (coeffs: i -> r_i in R_s) as a coefficient vector"""
        P = self.R.P
        v = [0] * self.nM
        for i, r in coeffs.items():
            for a, ra in enumerate(r):
                if ra:
                    k = self.Mi[(i, a)]
                    v[k] = (v[k] + ra) % P
        return v

    def Pi(self, u):
        P = self.R.P
        return {('pi', k): uk % P for k, uk in enumerate(u) if uk}

    def B(self, u, v):
        P = self.R.P
        out = {}
        nzv = [(y, vy) for y, vy in enumerate(v) if vy]
        for x, ux in enumerate(u):
            if not ux:
                continue
            for y, vy in nzv:
                if x == y:
                    continue
                if x < y:
                    key, c = ('w', (x, y)), ux * vy
                else:
                    key, c = ('w', (y, x)), -ux * vy
                out[key] = (out.get(key, 0) + c) % P
        return {k: c for k, c in out.items() if c}

    def add(self, *terms, signs=None):
        P = self.R.P
        signs = signs or [1] * len(terms)
        out = {}
        for t_, sg in zip(terms, signs):
            for k, c in t_.items():
                out[k] = (out.get(k, 0) + sg * c) % P
        return {k: c for k, c in out.items() if c}

    def g_act(self, g, elem):
        P, act = self.R.P, self.actM[g]
        out = {}
        for k, c in elem.items():
            if k[0] == 'pi':
                k2, sg = ('pi', act[k[1]]), 1
            else:
                x2, y2 = act[k[1][0]], act[k[1][1]]
                k2, sg = (('w', (x2, y2)), 1) if x2 < y2 else (('w', (y2, x2)), -1)
            out[k2] = (out.get(k2, 0) + sg * c) % P
        return {k: c for k, c in out.items() if c}

    def r_act(self, r, elem):
        P = self.R.P
        out = {}
        for g, rg in enumerate(r):
            if rg:
                for k, c in self.g_act(g, elem).items():
                    out[k] = (out.get(k, 0) + rg * c) % P
        return {k: c for k, c in out.items() if c}

    def block_of(self, key):
        if key[0] == 'pi':
            i, a = self.Mb[key[1]]
            return ('pi', i), a
        o, pos = self.where[key[1]]
        return ('w', o), pos

    def block_size(self, bid):
        return self.R.n if bid[0] == 'pi' else len(self.orbits[bid[1]])

    def block_basis_elem(self, bid, pos):
        if bid[0] == 'pi':
            return {('pi', self.Mi[(bid[1], pos)]): 1}
        return {('w', self.orbits[bid[1]][pos]): 1}

    def _op_block(self, bid, r):
        """matrix of the action of r in R_s on the block bid"""
        P = self.R.P
        m = self.block_size(bid)
        A = [[0] * m for _ in range(m)]
        for c in range(m):
            for k, val in self.r_act(r, self.block_basis_elem(bid, c)).items():
                b2, pos = self.block_of(k)
                assert b2 == bid
                A[pos][c] = (A[pos][c] + val) % P
        return A

    def theta_solver(self, bid):
        if bid not in self._theta_solvers:
            A = self._op_block(bid, self.R.theta())
            self.theta_blocks[bid] = A
            self._theta_solvers[bid] = ModSolver(A, self.R.p, self.R.s)
        return self._theta_solvers[bid]

    def I0_block(self, bid):
        """columns spanning I_0^(s) N on the block: (s - chi0(s)) and (t - chi0(t)) applied to its basis
        (I_0^(s) is generated by these two elements as a right ideal)"""
        if bid not in self._I0_blocks:
            R = self.R
            cols = []
            for g in (R.G.s, R.G.t):
                r = vsum(R.P, (1, R.g(g)), (-R.chi[g], R.scal(1)))
                if any(r):
                    cols.append(self._op_block(bid, r))
            m = self.block_size(bid)
            self._I0_blocks[bid] = [sum((C[i] for C in cols), []) for i in range(m)] if cols else [[0] for _ in range(m)]
        return self._I0_blocks[bid]

    def I0_solver(self, bid):
        if bid not in self._I0_solvers:
            self._I0_solvers[bid] = ModSolver(self.I0_block(bid), self.R.p, self.R.s)
        return self._I0_solvers[bid]

    def split(self, elem):
        P = self.R.P
        by = {}
        for k, c in elem.items():
            bid, pos = self.block_of(k)
            by.setdefault(bid, [0] * self.block_size(bid))[pos] = c % P
        return by

    def in_thetaN(self, elem):
        """is elem in theta_s N, i.e. can the x_0-correction theta_s zeta = -elem be solved?"""
        P = self.R.P
        for bid, vec in self.split(elem).items():
            if self.theta_solver(bid).solve([(-x) % P for x in vec]) is None:
                return False
        return True

    def in_I0N(self, elem):
        for bid, vec in self.split(elem).items():
            if self.I0_solver(bid).solve(vec) is None:
                return False
        return True


def Phi(N, E, i):
    """Phi_i(E) = sum_g chi0(g) [coefficient of Pi(g x_i) in E]; it vanishes on theta_s N"""
    R = N.R
    tot = 0
    for k, c in E.items():
        if k[0] == 'pi':
            j, a = N.Mb[k[1]]
            if j == i:
                tot += c * R.chi[a]
    return tot % R.P


# ------------------------------------------------------------------------------- Lemma 6.13 (i), (ii)

def check_theta(R):
    """(e'_s central idempotent with t e'_s = chi0(t) e'_s,  theta_s R_s = R_s theta_s = I_0^(s))"""
    G, p, s, P = R.G, R.p, R.s, R.P
    ep = R.eprime()
    ct = R.chi[G.t]
    e_ok = (R.mul(ep, ep) == ep and R.mul(R.g(G.t), ep) == [ct * x % P for x in ep]
            and R.mul(R.g(G.s), ep) == R.mul(ep, R.g(G.s)))
    th = R.theta()
    TR = R.left_mat(th)          # columns theta g: they span theta R_s
    RT = R.right_mat(th)         # columns g theta: they span R_s theta
    in_ker = (R.chi0(th) == 0
              and all(sum(R.chi[i] * TR[i][b] for i in range(R.n)) % P == 0 for b in range(R.n))
              and all(sum(R.chi[i] * RT[i][b] for i in range(R.n)) % P == 0 for b in range(R.n)))
    target = s * (R.n - 1)       # I_0^(s) = ker chi0 is free of rank |G| - 1 over Z/p^s
    ideal_ok = in_ker and smith_logorder(TR, p, s) == target and smith_logorder(RT, p, s) == target
    return e_ok, ideal_ok


def twisted_product_check(R, rnd):
    """the twisted product (x_0, tau) evaluated in the finite group ((Z/p^s)[G] x_0) x| G; True if it lies in
    (Z/p^s)[G] x_0 and equals e'_s x_0"""
    G, p, P = R.G, R.p, R.P
    ct = R.chi[G.t]
    # b : a lift (as a map) of chi0^-1: b(tau^i) = chi0(t)^-i + p^s * (random); only the value mod p^s matters
    b = [(pow(ct, -i, P) + P * rnd.randrange(5)) for i in range(p - 1)]

    def hmul(x, y):                                     # (m, g)(m', g') = (m + g.m', g g')
        (m1, g1), (m2, g2) = x, y
        return ([(a + c) % P for a, c in zip(m1, R.mul(R.g(g1), m2))], G.mt[g1][g2])

    one = (R.zero(), G.one)

    def hpow(x, k):
        r, sq = one, x
        while k:
            if k & 1:
                r = hmul(r, sq)
            sq = hmul(sq, sq)
            k >>= 1
        return r

    tau = (R.zero(), G.t)
    Y = one
    for i in range(p - 1):
        Y = hmul(Y, hmul(([(b[i] % P) * x % P for x in R.g(G.one)], G.one), tau))
    m, Z = 1, Y                                          # the order m of Y
    while not (Z[1] == G.one and not any(Z[0])):
        Z = hmul(Z, Y)
        m += 1
    a, mm = 0, m
    while mm % p == 0:
        mm //= p
        a += 1
    pa = p ** a
    # the exponent pi_p/(p-1) modulo m:  = (p-1)^-1 mod p^a  and  = 0 mod m/p^a
    if pa > 1:
        Nres = next(k for k in range(m) if k % mm == 0 and (k * (p - 1)) % pa == 1 % pa)
    else:
        Nres = 0
    Yn = hpow(Y, Nres)
    return Yn[1] == G.one and Yn[0] == R.eprime()


# ------------------------------------------------------------------------------- the constructions

def prop617(R, N, a, i=2, j=3, b=None):
    """Proposition 6.17 on the pair (x_i, x_j): x_i -> w_a, x_j -> w_b, b = (a^dag)^-1"""
    if b is None:
        b = R.inverse(R.dag(a))
    one = R.scal(1)
    E = N.add(N.B(N.Mvec({i: a}), N.Mvec({j: b})), N.B(N.Mvec({i: one}), N.Mvec({j: one})), signs=[1, -1])
    lin = {i: {i: a}, j: {j: b}}
    return E, lin, b


def thm614(R, N, c, delta, mu=None, nu=None):
    """Theorem 6.14: psi(x_1) = x_1 w_c (w_c = c x_2), psi(x_3) = x_3 w_mu w_nu (mu x_1 + nu x_2); x_1' = delta x_1"""
    one, P = R.scal(1), R.P
    if mu is None:
        mu = vsum(P, (-1, R.mul(R.dag(c), vsum(P, (1, delta), (-1, R.dag(delta))))))
    if nu is None:
        nu = vsum(P, (-1, R.mul(R.mul(R.dag(c), delta), c)))
    x1, x2 = N.Mvec({1: one}), N.Mvec({2: one})
    cx2 = N.Mvec({2: c})
    u_new = vsum(P, (1, x1), (1, cx2))
    du_new = N.Mvec({1: delta, 2: R.mul(delta, c)})       # delta (x_1 + c x_2)
    du_old = N.Mvec({1: delta})
    E = N.add(N.Pi(cx2),                                    # (x_1 w_c)^{p^s} = x_1^{p^s} w_c^{p^s}
              N.B(u_new, du_new), N.B(x1, du_old),          # [x_1, x_1'] -> [x_1 w_c, x_1'(x_1 w_c)]
              N.B(x2, N.Mvec({1: mu, 2: nu})),              # [x_2, x_3] -> [x_2, x_3 w_mu w_nu]
              signs=[1, 1, -1, 1])
    lin = {1: {1: one, 2: c}, 3: {3: one, 1: mu, 2: nu}}
    return E, lin, (mu, nu)


def thm614_pcentral(R1, N1, c, delta):
    """the same map with the descending p-central series (s = 1 coefficients): no p^s-th power term"""
    one, P = R1.scal(1), R1.P
    mu = vsum(P, (-1, R1.mul(R1.dag(c), vsum(P, (1, delta), (-1, R1.dag(delta))))))
    nu = vsum(P, (-1, R1.mul(R1.mul(R1.dag(c), delta), c)))
    x1, x2 = N1.Mvec({1: one}), N1.Mvec({2: one})
    u_new = vsum(P, (1, x1), (1, N1.Mvec({2: c})))
    return N1.add(N1.B(u_new, N1.Mvec({1: delta, 2: R1.mul(delta, c)})), N1.B(x1, N1.Mvec({1: delta})),
                  N1.B(x2, N1.Mvec({1: mu, 2: nu})), signs=[1, -1, 1])


def prop621a(R, N, a):
    """Proposition 6.21(a), even degree: x_1 -> w_a, x_2 -> w_b, b = (a^dag)^-1, chi0(a) = 1"""
    one, P = R.scal(1), R.P
    b = R.inverse(R.dag(a))
    x1 = N.Mvec({1: one})
    E = N.add(N.Pi(N.Mvec({1: vsum(P, (1, a), (-1, one))})),     # (a - 1) Pi(x_1)
              N.B(N.Mvec({1: a}), N.Mvec({2: b})), N.B(x1, N.Mvec({2: one})), signs=[1, 1, -1])
    lin = {1: {1: a}, 2: {2: b}}
    return E, lin, b


def prop621b(R, N, c):
    """Proposition 6.21(b), even degree: x_1 -> x_1 w (w = c x_3), x_4 -> x_4 w' (w' = -c^dag x_2)"""
    one, P = R.scal(1), R.P
    mcd = vsum(P, (-1, R.dag(c)))
    E = N.add(N.Pi(N.Mvec({3: c})),                           # (x_1 w)^{p^s}
              N.B(N.Mvec({3: c}), N.Mvec({2: one})),          # [x_1 w, x_2]
              N.B(N.Mvec({3: one}), N.Mvec({2: mcd})),        # [x_3, x_4 w']
              signs=[1, 1, 1])
    lin = {1: {1: one, 3: c}, 4: {4: one, 2: mcd}}
    return E, lin


def coinv_matrix(R, lin, gens):
    """the action on coinvariants (Lambda/p^s): y_j -> sum_i eps(l_ij) y_i; identity on the other generators"""
    P = R.P
    M = {}
    for j in gens:
        col = {i: 0 for i in gens}
        if j in lin:
            for i, r in lin[j].items():
                col[i] = (col[i] + R.eps(r)) % P
        else:
            col[j] = 1
        M[j] = col
    return M


def c_element(R, rho0):
    """c = (rho_0 - chi0(rho_0)) / (1 - chi0(rho_0))"""
    P = R.P
    x = R.chi[rho0]
    assert (1 - x) % R.p != 0
    w = pow((1 - x) % P, -1, P)
    return vsum(P, (w, R.g(rho0)), (-x * w, R.scal(1)))


# ------------------------------------------------------------------------------- Part 1: one model at level s

def run_level_case(p, e, f, q, u, chi_s, chi_t, s, rnd, trials=4):
    G = Group(e, f, q, u)
    R = GroupRing(G, p, s, chi_s % p ** s, chi_t % p ** s)
    P = R.P
    res = dict(p=p, s=s, order=G.n, chi_s=chi_s % P, chi_t=chi_t % P, trials=trials)
    res['eprime'], res['theta_ideal'] = check_theta(R)
    res['twisted'] = twisted_product_check(R, rnd)
    assert not R.chi_mod_p_trivial, 'chi0 must be nontrivial modulo p'
    rho0 = [a for a in range(G.n) if R.chi[a] % p != 1][0]
    c = c_element(R, rho0)
    res['c_ok'] = R.eps(c) == 1 and R.chi0(c) == 0
    one = R.scal(1)
    # ---- odd degree: generators x_1, x_2, x_3
    N = ModelM2(R, [1, 2, 3])
    cnt = dict(prop617=0, prop617_coinv=0, thm614=0, thm614_coinv=0, thm614_I0=0, adjoint=0, ctrl614_nomunu=0,
               ctrl614_c1=0, ctrl614_nocomp=0, ctrl614_cplusp=0, ctrl614_wronglift=0, ctrl617_binv=0,
               ctrl617_b1=0, ctrl617_total=0, thm614_phi=0)
    for tr in range(trials):
        # Proposition 6.17 with a group element (even trials) or a random unit (odd trials)
        a = R.g(rnd.randrange(G.n)) if tr % 2 == 0 else R.random_unit(rnd)
        E, lin, b = prop617(R, N, a)
        if N.in_thetaN(E):
            cnt['prop617'] += 1
        C = coinv_matrix(R, lin, [2, 3])
        if C[2][2] == R.eps(a) and C[3][3] == pow(R.chi0(a), -1, P) and C[2][3] == 0 and C[3][2] == 0:
            cnt['prop617_coinv'] += 1
        if R.eps(a) != R.chi0(a) % P or tr % 2:
            cnt['ctrl617_total'] += 1
            E1, _, _ = prop617(R, N, a, b=R.inverse(a))
            if not N.in_thetaN(E1):
                cnt['ctrl617_binv'] += 1
            E2, _, _ = prop617(R, N, a, b=one)
            if not N.in_thetaN(E2):
                cnt['ctrl617_b1'] += 1
        # Theorem 6.14 with a random delta
        delta = R.random(rnd)
        E, lin, (mu, nu) = thm614(R, N, c, delta)
        cnt['thm614'] += N.in_thetaN(E)
        cnt['thm614_I0'] += N.in_I0N(E)
        C = coinv_matrix(R, lin, [1, 2, 3])
        exp = {1: {1: 1, 2: 1, 3: 0}, 2: {1: 0, 2: 1, 3: 0}, 3: {1: 0, 2: 0, 3: 1}}  # y_1 -> y_1 + y_2
        if C == exp:
            cnt['thm614_coinv'] += 1
        cnt['thm614_phi'] += Phi(N, E, 2) == 0
        # Lemma 6.13(iii): the adjoint rule for random a, u, v
        aa = R.random(rnd)
        uu = N.Mvec({1: R.random(rnd), 2: R.random(rnd)})
        vv = N.Mvec({2: R.random(rnd), 3: R.random(rnd)})

        def lmulM(r, vec):                               # r * (an element of M), coordinatewise on the left
            out = [0] * N.nM
            for k, vk in enumerate(vec):
                if vk:
                    i_, g_ = N.Mb[k]
                    img = R.mul(r, R.g(g_))
                    for h, ih in enumerate(img):
                        if ih:
                            kk = N.Mi[(i_, h)]
                            out[kk] = (out[kk] + vk * ih) % P
            return out

        D = N.add(N.B(lmulM(aa, uu), vv), N.B(uu, lmulM(R.dag(aa), vv)), signs=[1, -1])
        cnt['adjoint'] += N.in_I0N(D) and N.in_thetaN(D)
        # controls for Theorem 6.14
        Ec1, _, _ = thm614(R, N, one, delta)                                 # c = 1, with mu and nu
        if not N.in_thetaN(Ec1) and Phi(N, Ec1, 2) == 1:
            cnt['ctrl614_c1'] += 1
        Enc, _, _ = thm614(R, N, one, delta, mu=R.zero(), nu=R.zero())      # x_1 -> x_1 x_2 alone
        Enm, _, _ = thm614(R, N, c, delta, mu=R.zero(), nu=R.zero())        # c in I_0, no x_3-compensation
        if not N.in_thetaN(Enm) and Phi(N, Enm, 2) == 0:
            cnt['ctrl614_nomunu'] += 1
        if not N.in_thetaN(Enc):
            cnt['ctrl614_nocomp'] += 1
        if s >= 2:
            cp = vsum(P, (1, c), (p, one))                   # c + p: = c mod p, chi0(c + p) = p != 0 mod p^2
            Ecp, _, _ = thm614(R, N, cp, delta)
            if not N.in_thetaN(Ecp) and Phi(N, Ecp, 2) == p % P:
                cnt['ctrl614_cplusp'] += 1
            xw = (R.chi[rho0] + p) % P                       # a wrong lift of chi0(rho_0) mod p
            w = pow((1 - xw) % P, -1, P)
            cn = vsum(P, (w, R.g(rho0)), (-xw * w, one))
            Ecn, _, _ = thm614(R, N, cn, delta)
            if not N.in_thetaN(Ecn) and Phi(N, Ecn, 2) != 0:
                cnt['ctrl614_wronglift'] += 1
    # Lemma 6.13(ii) on the module: theta_s N = I_0^(s) N on every block used so far
    eq = 0
    for bid, A in list(N.theta_blocks.items()):
        B = N.I0_block(bid)
        lo1, lo2 = smith_logorder(A, p, s), smith_logorder(B, p, s)
        both = smith_logorder([ra + rb for ra, rb in zip(A, B)], p, s)
        eq += (lo1 == lo2 == both)
    res['blocks'] = (eq, len(N.theta_blocks))
    res.update(cnt)
    # ---- even degree: generators x_1, ..., x_4 (Proposition 6.17 on (x_3, x_4), Proposition 6.21)
    Ne = ModelM2(R, [1, 2, 3, 4])
    ce = dict(even617=0, even617_coinv=0, prop621a=0, prop621a_coinv=0, prop621b=0, prop621b_coinv=0,
              ctrl621b_c1=0, ctrl621b_rho=0, ctrl621a=0, ctrl621a_total=0, lemma618_ok=0, c_rand_ok=0)
    for tr in range(trials):
        a = R.random_unit(rnd)
        E, lin, b = prop617(R, Ne, a, i=3, j=4)
        ce['even617'] += Ne.in_thetaN(E)
        C = coinv_matrix(R, lin, [1, 2, 3, 4])
        ce['even617_coinv'] += (C[3][3] == R.eps(a) and C[4][4] == pow(R.chi0(a), -1, P))
        # Proposition 6.21(a): a unit with chi0(a) = 1 exactly in Z/p^s (Lemma 6.18: u^-1 a, u = chi0(a))
        a2 = R.random_unit(rnd)
        a2 = [x * pow(R.chi0(a2), -1, P) % P for x in a2]
        ce['lemma618_ok'] += R.chi0(a2) == 1
        E, lin, b2 = prop621a(R, Ne, a2)
        ce['prop621a'] += Ne.in_thetaN(E)
        C = coinv_matrix(R, lin, [1, 2, 3, 4])
        ce['prop621a_coinv'] += (C[1][1] == R.eps(a2) and C[2][2] == 1 and C[1][2] == 0 and C[2][1] == 0)
        # control: chi0(a) != 1
        a3 = R.random_unit(rnd)
        if R.chi0(a3) != 1:
            ce['ctrl621a_total'] += 1
            E, _, _ = prop621a(R, Ne, a3)
            if not Ne.in_thetaN(E) and Phi(Ne, E, 1) == (R.chi0(a3) - 1) % P:
                ce['ctrl621a'] += 1
        # Proposition 6.21(b) with c (even trials) or c + z, z a random element of I_0^(s) with eps(z) = 0
        cc = c if tr % 2 == 0 else None
        if cc is None:
            z = R.random(rnd)
            z = vsum(P, (1, z), (-R.chi0(z), R.scal(1)))      # chi0(z) = 0
            z = vsum(P, (1, z), (-R.eps(z), c))               # eps(z) = 0, chi0(z) still 0
            assert R.chi0(z) == 0 and R.eps(z) == 0
            cc = vsum(P, (1, c), (1, z))
        ce['c_rand_ok'] += R.chi0(cc) == 0 and R.eps(cc) == 1
        E, lin = prop621b(R, Ne, cc)
        ce['prop621b'] += Ne.in_thetaN(E)
        C = coinv_matrix(R, lin, [1, 2, 3, 4])
        exp = {1: {1: 1, 2: 0, 3: 1, 4: 0}, 2: {1: 0, 2: 1, 3: 0, 4: 0}, 3: {1: 0, 2: 0, 3: 1, 4: 0},
               4: {1: 0, 2: 0, 3: 0, 4: 1}}                   # y_1 -> y_1 + y_3
        ce['prop621b_coinv'] += (C == exp)
        # controls: c = 1 and c = rho_0 (chi0(c) != 0)
        E, _ = prop621b(R, Ne, one)
        ce['ctrl621b_c1'] += (not Ne.in_thetaN(E)) and Phi(Ne, E, 3) == 1
        E, _ = prop621b(R, Ne, R.g(rho0))
        ce['ctrl621b_rho'] += (not Ne.in_thetaN(E)) and Phi(Ne, E, 3) == R.chi[rho0] % P
    res.update(ce)
    return res


def report_level_case(name, prm, res):
    p, s, T = res['p'], res['s'], res['trials']
    e, f, q, u = prm
    print(f"s = {s}: {name}, p = {p}, (e, f, q, u) = ({e}, {f}, {q}, {u}), |G| = {res['order']}"
          f"{', p | |G|' if res['order'] % p == 0 else ''}, chi0(s) = {res['chi_s']}, chi0(t) = {res['chi_t']} "
          f"mod {p ** s}")

    def full(key):
        return res[key] == T

    CHECK(res['eprime'], 'Lemma 6.13(i)', "e'_s is a central idempotent with t e'_s = chi0(t) e'_s")
    CHECK(res['twisted'], 'Lemma 6.13(i)', "the twisted product (x_0, tau) has image e'_s x_0")
    CHECK(res['theta_ideal'], 'Lemma 6.13(ii)', 'theta_s R_s = R_s theta_s = I_0^(s)')
    eq, nb = res['blocks']
    CHECK(eq == nb, 'Lemma 6.13(ii)', f'theta_s N = I_0^(s) N on every block used (odd degree): {of(eq, nb)}')
    CHECK(full('adjoint'), 'Lemma 6.13(iii)',
          f"B_s(a u, v) - B_s(u, a^dag v) in I_0^(s) N and theta_s N: {of(res['adjoint'], T)}")
    CHECK(full('prop617'), 'Proposition 6.17',
          f"(x_2, x_3): the change of the relation is in theta_s N: {of(res['prop617'], T)}")
    CHECK(full('prop617_coinv'), 'Proposition 6.17',
          f"(x_2, x_3): y_2 -> eps(a) y_2, y_3 -> chi0(a)^-1 y_3: {of(res['prop617_coinv'], T)}")
    nt = res['ctrl617_total']
    CHECK(nt > 0 and res['ctrl617_binv'] == nt, 'control',
          f"Proposition 6.17 with b = a^-1: not absorbed in {of(res['ctrl617_binv'], nt)}")
    CHECK(nt > 0 and res['ctrl617_b1'] == nt, 'control',
          f"Proposition 6.17 with b = 1: not absorbed in {of(res['ctrl617_b1'], nt)}")
    CHECK(res['c_ok'], 'Theorem 6.14', 'c = (rho_0 - chi0(rho_0))/(1 - chi0(rho_0)) has eps(c) = 1 and c in I_0^(s)')
    CHECK(full('thm614'), 'Theorem 6.14', f"the change of the relation is in theta_s N: {of(res['thm614'], T)}")
    CHECK(full('thm614_I0'), 'Theorem 6.14', f"the change of the relation is in I_0^(s) N: {of(res['thm614_I0'], T)}")
    CHECK(full('thm614_phi'), 'Theorem 6.14', f"Phi_2 of the change is 0: {of(res['thm614_phi'], T)}")
    CHECK(full('thm614_coinv'), 'Theorem 6.14',
          f"y_1 -> y_1 + y_2, y_2 and y_3 fixed, mod p^s: {of(res['thm614_coinv'], T)}")
    CHECK(full('ctrl614_c1'), 'control',
          f"Theorem 6.14 with c = 1: not absorbed, Phi_2 = 1, in {of(res['ctrl614_c1'], T)}")
    CHECK(full('ctrl614_nomunu'), 'control',
          f"Theorem 6.14 without mu, nu: not absorbed, Phi_2 = 0, in {of(res['ctrl614_nomunu'], T)}")
    CHECK(full('ctrl614_nocomp'), 'control',
          f"x_1 -> x_1 x_2 alone: not absorbed in {of(res['ctrl614_nocomp'], T)}")
    if s >= 2:
        CHECK(full('ctrl614_cplusp'), 'control',
              f"Theorem 6.14 with c + p: not absorbed, Phi_2 = p, in {of(res['ctrl614_cplusp'], T)}")
        CHECK(full('ctrl614_wronglift'), 'control',
              f"Theorem 6.14 with c from a wrong lift of chi0(rho_0): not absorbed, Phi_2 != 0, in "
              f"{of(res['ctrl614_wronglift'], T)}")
    CHECK(full('even617'), 'Proposition 6.17',
          f"(x_3, x_4), even degree: the change of the relation is in theta_s N: {of(res['even617'], T)}")
    CHECK(full('even617_coinv'), 'Proposition 6.17',
          f"(x_3, x_4): y_3 -> eps(a) y_3, y_4 -> chi0(a)^-1 y_4: {of(res['even617_coinv'], T)}")
    CHECK(full('lemma618_ok'), 'Lemma 6.18',
          f"u^-1 a, u = chi0(a), is a unit with chi0 = 1 in Z/p^s: {of(res['lemma618_ok'], T)}")
    CHECK(full('prop621a'), 'Proposition 6.21',
          f"(a) chi0(a) = 1: the change of the relation is in theta_s N: {of(res['prop621a'], T)}")
    CHECK(full('prop621a_coinv'), 'Proposition 6.21',
          f"(a) y_1 -> eps(a) y_1, y_2 fixed: {of(res['prop621a_coinv'], T)}")
    na = res['ctrl621a_total']
    CHECK(na > 0 and res['ctrl621a'] == na, 'control',
          f"Proposition 6.21(a) with chi0(a) != 1: not absorbed, Phi_1 = chi0(a) - 1, in {of(res['ctrl621a'], na)}")
    CHECK(full('c_rand_ok'), 'Proposition 6.21',
          f"(b) the elements c used have eps = 1 and lie in I_0^(s): {of(res['c_rand_ok'], T)}")
    CHECK(full('prop621b'), 'Proposition 6.21',
          f"(b) the change of the relation is in theta_s N: {of(res['prop621b'], T)}")
    CHECK(full('prop621b_coinv'), 'Proposition 6.21',
          f"(b) y_1 -> y_1 + y_3, the others fixed: {of(res['prop621b_coinv'], T)}")
    CHECK(full('ctrl621b_c1'), 'control',
          f"Proposition 6.21(b) with c = 1: not absorbed, Phi_3 = 1, in {of(res['ctrl621b_c1'], T)}")
    CHECK(full('ctrl621b_rho'), 'control',
          f"Proposition 6.21(b) with c = rho_0: not absorbed, Phi_3 = chi0(rho_0), in {of(res['ctrl621b_rho'], T)}")


# ------------------------------------------------------------------------------- Part 1: Remark 6.15

def pcentral_case(p, e, f, q, u, chi_s, chi_t, rnd, trials=3):
    """Theorem 6.14 with c = 1 and the descending p-central series: the p^s-th power term is invisible, and the
    change is absorbed"""
    G = Group(e, f, q, u)
    R1 = GroupRing(G, p, 1, chi_s % p, chi_t % p)
    N1 = ModelM2(R1, [1, 2, 3])
    one = R1.scal(1)
    passed = 0
    for _ in range(trials):
        delta = R1.random(rnd)
        passed += N1.in_thetaN(thm614_pcentral(R1, N1, one, delta))
    return passed


def example_after_thm63(p, e, f, q, u):
    """chi0 = 1 modulo p^2 (s = 2), even degree, x_1 -> x_1 x_2, the other generators fixed.  At level 2 the
    change of the relation is Pi(x_2) ((x_1 x_2)^{p^2} x_1^{-p^2}; [x_1 x_2, x_2] = [x_1, x_2]); with the
    p-central series x^{p^2} lies in the third step and the change is 0."""
    G = Group(e, f, q, u)
    R2 = GroupRing(G, p, 2, 1, 1)
    N2 = ModelM2(R2, [1, 2])
    E = N2.Pi(N2.Mvec({2: R2.scal(1)}))
    e_ok, ideal_ok = check_theta(R2)
    R1 = GroupRing(G, p, 1, 1, 1)
    N1 = ModelM2(R1, [1, 2])
    return dict(order=G.n, ideal=e_ok and ideal_ok, absorbed2=N2.in_thetaN(E), phi2=Phi(N2, E, 2),
                absorbed1=N1.in_thetaN({}))


# ------------------------------------------------------------------------------- Part 2: s = 1, Lemma 6.18

def run_units_case(p, e, f, q, u, chi_s, chi_t, ntrials=12, seed=1):
    rnd = random.Random(seed)
    G = Group(e, f, q, u)
    R = GroupRing(G, p, 1, chi_s, chi_t)
    assert any(c != 1 for c in R.chi), 'trivial character'
    n = G.n
    e_ok, ideal_ok = check_theta(R)
    N = ModelM2(R, [2, 3])
    one = R.scal(1)
    # units: group elements, random units, and units with prescribed (eps, chi0) (Lemma 6.18)
    units = [('group', R.g(a)) for a in range(min(n, 6))]
    tries = 0
    while len(units) < ntrials and tries < 5000:
        tries += 1
        a = [rnd.randrange(p) for _ in range(n)]
        if any(a) and R.is_unit(a):
            units.append(('random', a))
    found, tries = {}, 0
    while len(found) < (p - 1) ** 2 and tries < 20000:
        tries += 1
        a = [rnd.randrange(p) for _ in range(n)]
        key = (R.eps(a), R.chi0(a))
        if 0 in key or key in found:
            continue
        if R.is_unit(a):
            found[key] = a
    for key, a in list(found.items())[:6]:
        units.append(('Lemma 6.18', a))
    kinds = {}
    ok_E = ok_b = nonzero = total = fail_binv = fail_b1 = 0
    for kind, a in units:
        kinds[kind] = kinds.get(kind, 0) + 1
        b = R.inverse(R.dag(a))
        assert b is not None
        E, _, _ = prop617(R, N, a, b=b)
        ok_E += N.in_thetaN(E)
        ok_b += R.eps(b) == pow(R.chi0(a), -1, p)
        nonzero += bool(E)
        if R.eps(a) != R.chi0(a) or kind == 'random':
            total += 1
            if not N.in_thetaN(prop617(R, N, a, b=R.inverse(a))[0]):
                fail_binv += 1
            if not N.in_thetaN(prop617(R, N, a, b=one)[0]):
                fail_b1 += 1
    return dict(order=n, e_ok=e_ok, ideal_ok=ideal_ok, pairs=len(found), units=len(units), kinds=kinds,
                ok_E=ok_E, ok_b=ok_b, nonzero=nonzero, total=total, fail_binv=fail_binv, fail_b1=fail_b1)


def report_units_case(name, prm, res):
    p, e, f, q, u, cs, ct = prm
    print(f"s = 1: {name}, p = {p}, (e, f, q, u) = ({e}, {f}, {q}, {u}), |G| = {res['order']}"
          f"{', p | |G|' if res['order'] % p == 0 else ''}, chi0(s) = {cs}, chi0(t) = {ct} mod {p}")
    CHECK(res['e_ok'] and res['ideal_ok'], 'Lemma 6.13(ii)',
          "theta R = R theta = I_0, and e' is a central idempotent with t e' = chi0(t) e'")
    npairs = (p - 1) ** 2
    CHECK(res['pairs'] == npairs, 'Lemma 6.18',
          f"units a with (eps(a), chi0(a)) = (lambda, mu): found for {of(res['pairs'], npairs)} pairs")
    k = res['kinds']
    U = res['units']
    detail = f"group {k.get('group', 0)}, random {k.get('random', 0)}, Lemma 6.18 {k.get('Lemma 6.18', 0)}"
    CHECK(res['ok_E'] == U, 'Proposition 6.17',
          f"change of the relation in theta N: {of(res['ok_E'], U)} units ({detail}), nonzero for {res['nonzero']}")
    CHECK(res['ok_b'] == U, 'Proposition 6.17', f"eps(b) = chi0(a)^-1 for {of(res['ok_b'], U)} units")
    nt = res['total']
    CHECK(nt > 0 and res['fail_binv'] == nt, 'control',
          f"Proposition 6.17 with b = a^-1: not absorbed in {of(res['fail_binv'], nt)}")
    CHECK(nt > 0 and res['fail_b1'] == nt, 'control',
          f"Proposition 6.17 with b = 1: not absorbed in {of(res['fail_b1'], nt)}")


# ------------------------------------------------------------------------------- driver

LEVEL_CASES = [   # name, p, (e, f, q, u), chi0(s), chi0(t) given mod p^2 (reduced mod p for s = 1)
    ('Z/2 x Z/3', 3, (2, 3, 1, 0), 4, 8),
    ('Z/4 x| Z/6', 3, (4, 6, 3, 0), 2, 8),
    ('Z/4 x Z/5', 5, (4, 5, 1, 0), 6, 7),
    ('Z/3 x Z/7', 7, (3, 7, 1, 0), 8, 18),
    ('S_3', 7, (3, 2, 2, 0), 48, 1),
    ('Z/3 x| Z/10', 5, (3, 10, 2, 0), 19, 1),
    ('Q_8 (nonsplit)', 3, (4, 2, 3, 2), 8, 8),
    ('Z/18', 3, (2, 9, 1, 1), 2, 8),
]
EXTRA_CASES = [   # name, p, (e, f, q, u), chi0(s), chi0(t), s
    ('Z/2 x Z/3', 3, (2, 3, 1, 0), 10, 26, 3),
    ('Z/18', 3, (2, 9, 1, 1), 2, 26, 3),
    ('Z/8 x| Z/6', 3, (8, 6, 3, 0), 2, 8, 2),
]
EXAMPLE_CASES = [  # p, (e, f, q, u), name
    (3, (2, 9, 1, 0), 'Z/2 x Z/9'),
    (3, (4, 6, 3, 0), 'Z/4 x| Z/6'),
    (5, (4, 5, 1, 0), 'Z/4 x Z/5'),
]
UNITS_CASES = [   # name, (p, e, f, q, u, chi0(s), chi0(t))
    ('Z/6 (t = 1)', (3, 1, 6, 1, 0, 2, 1)),
    ('Z/2 x Z/3', (3, 2, 3, 3, 0, 1, 2)),
    ('Z/4 x| Z/6', (3, 4, 6, 3, 0, 1, 2)),
    ('Z/4 x| Z/6', (3, 4, 6, 3, 0, 2, 2)),
    ('Z/4 x Z/5', (5, 4, 5, 1, 0, 1, 2)),
    ('Z/3 x Z/7 (chi0(G) = mu_3)', (7, 3, 7, 1, 0, 1, 2)),
    ('S_3', (7, 3, 2, 2, 0, 6, 1)),
]


def main():
    print('Sections 6.5-6.6 of the note: group-ring computations at level s in finite models (exact arithmetic)')
    print('Part 1. Lemma 6.13, Proposition 6.17, Theorem 6.14, Proposition 6.21 and the controls, at s = 2, 1, 3.')
    rnd = random.Random(20261126)
    for s in (2, 1):
        for (name, p, prm, cs, ct) in LEVEL_CASES:
            report_level_case(name, prm, run_level_case(p, *prm, cs, ct, s, rnd))
    for (name, p, prm, cs, ct, s) in EXTRA_CASES:
        report_level_case(name, prm, run_level_case(p, *prm, cs, ct, s, rnd, trials=2))
    print('Remark 6.15: Theorem 6.14 with c = 1, using the descending p-central series (no p^s-th power term)')
    for (name, p, prm, cs, ct) in LEVEL_CASES[:4]:
        k = pcentral_case(p, *prm, cs, ct, rnd)
        CHECK(k == 3, 'Remark 6.15', f'{name}, p = {p}: c = 1 is absorbed in {of(k, 3)}')
    print('Remark 6.15: the example after Theorem 6.3 (chi0 = 1 mod p^2, s = 2, even degree, x_1 -> x_1 x_2)')
    for (p, prm, name) in EXAMPLE_CASES:
        r = example_after_thm63(p, *prm)
        print(f"s = 2: {name}, p = {p}, (e, f, q, u) = {prm}, |G| = {r['order']}, chi0 = 1")
        CHECK(r['ideal'], 'Remark 6.15', 'theta_s R_s = R_s theta_s = I_0^(s) = ker eps')
        CHECK(not r['absorbed2'] and r['phi2'] == 1, 'Remark 6.15',
              f"the change Pi(x_2) is not in theta_s N (Phi_2 = {r['phi2']})")
        CHECK(r['absorbed1'], 'Remark 6.15', 'with the p-central series the change is 0, hence absorbed')
    print('Part 2. Lemma 6.18 and Proposition 6.17 at s = 1 (M = R x_2 + R x_3) on seven further models.')
    for (name, prm) in UNITS_CASES:
        report_units_case(name, prm, run_units_case(*prm))
    nf = len(CHECK.failed)
    print(f'summary: {CHECK.count} checks, {CHECK.count - nf} passed, {nf} failed')
    for line in CHECK.failed:
        print(f'  failed: {line}')
    return 1 if nf else 0


if __name__ == '__main__':
    sys.exit(main())
