#!/usr/bin/env python3
"""Generate H5/FreenessData.lean from Astra's derivation data, with exact checks.

Reads `phase-1-bis/experiences/geometrie/h5_derivations.json` directly from the
original ZIP (never extracted, never modified).  Encoding (Astra): field f has 60
integer coefficients; for coordinate i in 0..3 and pair j (combinations with
replacement of range(5), 15 pairs (a,b)), coordinate i of the derivation is
    x_i * sum_j f[15*i+j] * x_a^2 * x_b^2 ,        coordinate 4 is 0.

This script (standard library only, exact rational arithmetic):
  1. checks that sum_i x_i * quad_i is divisible by s = x0+x1+x2+x3+x4 and computes
     the quotient q (degree 4) for each of the four fields;
  2. checks, for all 16 signed forms, divisibility by the signed form (sanity);
  3. evaluates the 5x5 matrix [theta_j(x_k)] at (1,1,1,1,1) and its determinant;
  4. checks det(M)/Q at a few random rational points (sanity only).
Lean re-verifies everything it relies on; nothing here is trusted.

Usage: python3 -I gen_lean_freeness.py <path/to/phase-1-bis.zip> <out.lean>
"""
import itertools
import json
import random
import sys
import zipfile
from fractions import Fraction

PAIRS = list(itertools.combinations_with_replacement(range(5), 2))
N = 5


def mono(*exps):
    return tuple(exps)


def padd(p, q, c=1):
    r = dict(p)
    for m, v in q.items():
        r[m] = r.get(m, 0) + c * v
        if r[m] == 0:
            del r[m]
    return r


def pmul(p, q):
    r = {}
    for a, v in p.items():
        for b, w in q.items():
            m = tuple(x + y for x, y in zip(a, b))
            r[m] = r.get(m, 0) + v * w
            if r[m] == 0:
                del r[m]
    return r


def var(k, e=1):
    return {tuple(e if i == k else 0 for i in range(N)): 1}


def const(c):
    return {} if c == 0 else {(0,) * N: c}


def peval(p, x):
    tot = Fraction(0)
    for m, v in p.items():
        t = Fraction(v)
        for xi, e in zip(x, m):
            t *= Fraction(xi) ** e
        tot += t
    return tot


def quad(f, i):
    q = {}
    for j, (a, b) in enumerate(PAIRS):
        c = f[15 * i + j]
        if c:
            q = padd(q, pmul(const(c), pmul(var(a, 2), var(b, 2))))
    return q


def divide_by_linear(g, coeffs):
    """Exact division of g by sum coeffs[k] x_k, with coeffs[4] = +-1, via elimination of x4.
    Returns quotient; asserts zero remainder."""
    assert coeffs[4] in (1, -1)
    # g as polynomial in x4: dict deg -> poly in x0..x3 (with x4 exponent 0)
    by = {}
    for m, v in g.items():
        k = m[4]
        mm = m[:4] + (0,)
        by.setdefault(k, {})
        by[k] = padd(by[k], {mm: v})
    deg = max(by) if by else 0
    # divide by (c4 x4 + r), r = sum_{k<4} coeffs[k] x_k
    r = {}
    for k in range(4):
        if coeffs[k]:
            r = padd(r, pmul(const(coeffs[k]), var(k)))
    c4 = coeffs[4]
    qcoef = {}
    rem = {k: dict(v) for k, v in by.items()}
    for k in range(deg, 0, -1):
        ck = rem.get(k, {})
        qk = pmul(const(Fraction(1, c4)), ck)  # coefficient of x4^(k-1) in quotient
        qcoef[k - 1] = qk
        # subtract qk * x4^(k-1) * (c4 x4 + r)
        rem[k] = padd(rem.get(k, {}), pmul(qk, const(c4)), -1)
        rem[k - 1] = padd(rem.get(k - 1, {}), pmul(qk, r), -1)
    assert all(not v for v in rem.values()), "nonzero remainder"
    q = {}
    for k, v in qcoef.items():
        for m, c in v.items():
            mm = m[:4] + (k,)
            q = padd(q, {mm: c})
    return q


def lean_poly(p):
    """Lean expression (in Poly 5) for an integer polynomial."""
    terms = []
    for m in sorted(p, reverse=True):
        c = p[m]
        assert Fraction(c).denominator == 1
        c = int(c)
        factors = []
        for k, e in enumerate(m):
            if e == 1:
                factors.append("X %d" % k)
            elif e > 1:
                factors.append("X %d ^ %d" % (k, e))
        body = " * ".join(factors) if factors else "1"
        terms.append((c, body))
    if not terms:
        return "0"
    out = []
    for idx, (c, body) in enumerate(terms):
        if idx == 0:
            s = ("-%d * " % abs(c) if c < 0 else ("%d * " % c if c != 1 else "")) + body
            if body == "1":
                s = str(c)
            out.append(s)
        else:
            sign = " - " if c < 0 else " + "
            if body == "1":
                out.append(sign + str(abs(c)))
            else:
                out.append(sign + ("%d * " % abs(c) if abs(c) != 1 else "") + body)
    return "".join(out)


def det(mat):
    n = len(mat)
    total = Fraction(0)
    for perm in itertools.permutations(range(n)):
        inv = sum(1 for i in range(n) for j in range(i + 1, n) if perm[i] > perm[j])
        t = Fraction(-1 if inv % 2 else 1)
        for i in range(n):
            t *= mat[i][perm[i]]
        total += t
    return total


def main(zip_path, out_path):
    with zipfile.ZipFile(zip_path) as z:
        fields = json.loads(z.read("phase-1-bis/experiences/geometrie/h5_derivations.json"))
    assert len(fields) == 4 and all(len(f) == 60 for f in fields)
    quads = [[quad(f, i) for i in range(4)] for f in fields]
    signs = [(1,) + t for t in itertools.product((1, -1), repeat=4)]
    quotients = []
    for j in range(4):
        g = {}
        for i in range(4):
            g = padd(g, pmul(var(i), quads[j][i]))
        q = divide_by_linear(g, (1, 1, 1, 1, 1))
        assert all(sum(m) == 4 for m in q)
        quotients.append(q)
        # sanity: all 16 signed forms
        for eps in signs:
            gs = {}
            for i in range(4):
                gs = padd(gs, pmul(const(eps[i]), pmul(var(i), quads[j][i])))
            divide_by_linear(gs, eps)
    # matrix entries theta_j(x_k): column 0 Euler, columns 1..4 fields
    def entry(x, k, j):
        if j == 0:
            return Fraction(x[k])
        if k == 4:
            return Fraction(0)
        return Fraction(x[k]) * peval(quads[j - 1][k], x)

    ones = (1, 1, 1, 1, 1)
    Nmat = [[entry(ones, k, j) for j in range(5)] for k in range(5)]
    d1 = det(Nmat)
    assert d1 != 0
    forms = signs + [tuple(int(i == j) for j in range(5)) for i in range(5)]

    def Q(x):
        t = Fraction(1)
        for a in forms:
            t *= sum(Fraction(ai) * xi for ai, xi in zip(a, x))
        return t

    ratios = set()
    rng = random.Random(20261129)
    for _ in range(5):
        x = tuple(Fraction(rng.randint(-50, 50), rng.randint(1, 9)) for _ in range(5))
        if Q(x) == 0:
            continue
        m = [[entry(x, k, j) for j in range(5)] for k in range(5)]
        ratios.add(det(m) / Q(x))
    ratios.add(d1 / Q(ones))
    print("det at (1,1,1,1,1) =", d1, "; det/Q ratios at sample points:", ratios)
    assert len(ratios) == 1

    L = []
    L.append("import H5.Arrangement")
    L.append("")
    L.append("/-!")
    L.append("# Freeness data (generated, untrusted)")
    L.append("")
    L.append("Generated by `scripts/gen_lean_freeness.py` from Astra's original file")
    L.append("`phase-1-bis/experiences/geometrie/h5_derivations.json` (read from the ZIP).")
    L.append("Every identity using these data is proved in Lean (`H5.Freeness`).")
    L.append("-/")
    L.append("")
    L.append("open MvPolynomial BEZ")
    L.append("")
    L.append("namespace H5")
    L.append("")
    L.append("/-- First index of the 15 pairs `a ≤ b` (combinations with replacement). -/")
    L.append("def pairA : Fin 15 → Fin 5 := ![" + ", ".join(str(a) for a, b in PAIRS) + "]")
    L.append("/-- Second index of the 15 pairs `a ≤ b`. -/")
    L.append("def pairB : Fin 15 → Fin 5 := ![" + ", ".join(str(b) for a, b in PAIRS) + "]")
    L.append("")
    L.append("/-- `thetaTbl j i p` : coefficient of `xᵢ · x_a² · x_b²` (`(a,b)` = pair `p`) in")
    L.append("coordinate `i` of the derivation `θ_{j+1}` (Astra's `h5_derivations.json`). -/")
    rows = []
    for f in fields:
        rows.append("![" + ", ".join("![" + ", ".join(str(f[15 * i + p]) for p in range(15)) + "]"
                                      for i in range(4)) + "]")
    L.append("def thetaTbl : Fin 4 → Fin 4 → Fin 15 → ℤ := ![\n  " + ",\n  ".join(rows) + "]")
    L.append("")
    L.append("/-- A polynomial given by a list of terms `(c, e₀, e₁, e₂, e₃, e₄)` meaning")
    L.append("`c · x₀^e₀ x₁^e₁ x₂^e₂ x₃^e₃ x₄^e₄`. -/")
    L.append("noncomputable def polyOfTerms (l : List (ℤ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Poly 5 :=")
    L.append("  (l.map fun t => (t.1 : Poly 5) * (X 0 ^ t.2.1 * X 1 ^ t.2.2.1 * X 2 ^ t.2.2.2.1 *")
    L.append("    X 3 ^ t.2.2.2.2.1 * X 4 ^ t.2.2.2.2.2)).sum")
    L.append("")
    for j, q in enumerate(quotients):
        terms = []
        for m in sorted(q, reverse=True):
            c = q[m]
            assert Fraction(c).denominator == 1
            terms.append("(%d, %d, %d, %d, %d, %d)" % ((int(c),) + tuple(m)))
        L.append("/-- Quotient of `∑ₖ xₖ · quad %d k` by `x₀ + x₁ + x₂ + x₃ + x₄` (degree 4). -/" % j)
        L.append("def quotTerms%d : List (ℤ × ℕ × ℕ × ℕ × ℕ × ℕ) := [" % j)
        chunks = [", ".join(terms[i:i + 4]) for i in range(0, len(terms), 4)]
        L.append("  " + ",\n  ".join(chunks) + "]")
        L.append("")
    L.append("/-- The matrix `[θⱼ(xₖ)]` evaluated at `(1,1,1,1,1)`. -/")
    L.append("def evalMat : Matrix (Fin 5) (Fin 5) ℤ := !![" +
             "; ".join(", ".join(str(int(v)) for v in row) for row in Nmat) + "]")
    L.append("")
    # integer adjugate: evalMat * evalAdj = det(evalMat) * I (re-checked by the kernel)
    def minor(m, i, j):
        return [r[:j] + r[j + 1:] for k, r in enumerate(m) if k != i]
    adj = [[(-1) ** (i + j) * det(minor(Nmat, j, i)) for j in range(5)] for i in range(5)]
    for i in range(5):
        for j in range(5):
            assert sum(Nmat[i][k] * adj[k][j] for k in range(5)) == (d1 if i == j else 0)
    L.append("/-- The adjugate of `evalMat`: `evalMat * evalAdj = det(evalMat) • 1`. -/")
    L.append("def evalAdj : Matrix (Fin 5) (Fin 5) ℤ := !![" +
             "; ".join(", ".join(str(int(v)) for v in row) for row in adj) + "]")
    L.append("")
    L.append("/-- `det(evalMat)` as computed by the generator (re-checked by the kernel). -/")
    L.append("def evalDet : ℤ := %d" % int(d1))
    L.append("")
    L.append("end H5")
    L.append("")
    with open(out_path, "w") as fo:
        fo.write("\n".join(L))


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
