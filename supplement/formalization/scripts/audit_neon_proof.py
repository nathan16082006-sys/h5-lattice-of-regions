"""Independent exact audit of the universal proof of Gemini 4 Neon (phase 2C, section 8).

No data of Gemini or Astra is read: the arrangement is rebuilt from its verbal definition.
Coordinates: index k = 0..4 here is Neon's x_{k+1} (and our Lean y_k).

Parts A-G check every step of the written proof with exact integer arithmetic (stdlib).
Part H is an *independent cross-check by exhaustive enumeration* (it uses a different
argument: brute-force search over all regions instead of the linear identity):
regions are computed exactly as topes (sign vectors not conformal to any circuit).

Usage:  python3 -I scripts/audit_neon_proof.py          (parts A-H; part H needs NumPy)
        python3 -I scripts/audit_neon_proof.py --no-enum (parts A-G only, stdlib only)
"""
import itertools
import random
import sys
from fractions import Fraction

if not __debug__:
    raise SystemExit("do not run with -O (assertions are the checks)")

# ---------------------------------------------------------------------------------------
# A. The arrangement H5 from its definition
# ---------------------------------------------------------------------------------------


def normals_H5():
    """5 coordinate forms x_k and the 16 forms x_1 + e_2 x_2 + ... + e_5 x_5, e = +-1."""
    vs = [tuple(1 if j == k else 0 for j in range(5)) for k in range(5)]
    for eps in itertools.product((1, -1), repeat=4):
        vs.append((1,) + eps)
    return vs


def dot(c, x):
    return sum(a * b for a, b in zip(c, x))


def neg(c):
    return tuple(-a for a in c)


def rank_frac(rows):
    M = [[Fraction(x) for x in r] for r in rows]
    r = 0
    for c in range(len(M[0]) if M else 0):
        piv = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r


N = normals_H5()
assert len(N) == 21
for i, j in itertools.combinations(range(21), 2):
    assert rank_frac([N[i], N[j]]) == 2, "two proportional forms"
assert rank_frac(N) == 5
print("[A] H5: 21 pairwise non-proportional forms, rank 5 (central, essential)")

# Neon's five forms
ALPHA = [
    (0, 0, 0, 0, 1),     # a0 = x5
    (-1, 1, -1, 1, 1),   # a1 = x5 + (x2 - x1) + (x4 - x3)
    (-1, 1, 1, -1, 1),   # a2 = x5 + (x2 - x1) - (x4 - x3)
    (1, -1, -1, 1, 1),   # a3 = x5 - (x2 - x1) + (x4 - x3)
    (1, -1, 1, -1, 1),   # a4 = x5 - (x2 - x1) - (x4 - x3)
]

# ---------------------------------------------------------------------------------------
# B. The five forms belong to H5 and are exactly the forms vanishing on X
# ---------------------------------------------------------------------------------------
LOC = []      # index in N
ORIENT = []   # a_k = ORIENT[k] * N[LOC[k]]
for a in ALPHA:
    if a in N:
        LOC.append(N.index(a)); ORIENT.append(1)
    else:
        assert neg(a) in N, f"{a} is not (up to sign) a form of H5"
        LOC.append(N.index(neg(a))); ORIENT.append(-1)
X_basis = [(1, 1, 0, 0, 0), (0, 0, 1, 1, 0)]   # X = {x1 = x2, x3 = x4, x5 = 0}
vanish = [i for i, c in enumerate(N) if all(dot(c, e) == 0 for e in X_basis)]
assert sorted(vanish) == sorted(LOC) and len(set(LOC)) == 5
assert rank_frac([N[i] for i in LOC]) == 3   # X is the flat they cut out (codim 3)
print(f"[B] the 5 forms are in H5 (indices {LOC}, orientations {ORIENT}); they are exactly "
      "the forms of H5 vanishing on X, and they have rank 3")

# ---------------------------------------------------------------------------------------
# C. Positivity on the closed sector 0 < x1 <= x2 <= x3 <= x4 <= x5
# ---------------------------------------------------------------------------------------
# Abel summation: c.x = S0*x1 + S1*(x2-x1) + ... + S4*(x5-x4), S_j = c_j + ... + c_4.
for k, a in enumerate(ALPHA):
    S = [sum(a[j:]) for j in range(5)]
    assert S[0] > 0 and all(s >= 0 for s in S), (k, S)
print("[C] each a_k has suffix sums S0 = 1 > 0 and S1..S4 >= 0, hence a_k >= x1 > 0 on the "
      "closed sector")
rng = random.Random(20261129)
for _ in range(20000):
    gaps = [rng.randint(1, 50)] + [rng.choice([0, 0, rng.randint(1, 50)]) for _ in range(4)]
    x = list(itertools.accumulate(gaps))
    assert all(dot(a, x) > 0 for a in ALPHA)
print("    (and on 20000 random integer points of the closed sector, ties included)")

# ---------------------------------------------------------------------------------------
# D. Linear identity
# ---------------------------------------------------------------------------------------
add = lambda u, v: tuple(a + b for a, b in zip(u, v))
assert add(ALPHA[1], ALPHA[4]) == add(ALPHA[2], ALPHA[3]) == tuple(2 * a for a in ALPHA[0])
print("[D] a1 + a4 = a2 + a3 = 2 x5 identically")

# ---------------------------------------------------------------------------------------
# E. The four witnesses
# ---------------------------------------------------------------------------------------
p = (11, 9, 31, 29, 1)
q = (9, 11, 29, 31, 1)
u = (9, 11, 31, 29, -1)
v = (11, 9, 29, 31, -1)
W = {"p": p, "q": q, "u": u, "v": v}
expected = {"p": (1, -3, 1, 1, 5), "q": (1, 5, 1, 1, -3),
            "u": (-1, -1, 3, -5, -1), "v": (-1, -1, -5, 3, -1)}
for name, w in W.items():
    vals = tuple(dot(a, w) for a in ALPHA)
    assert vals == expected[name], (name, vals)
    assert all(dot(c, w) != 0 for c in N), f"{name} lies on a hyperplane"
print("[E] alpha values of p, q, u, v are exactly those of the report; the four points lie "
      "on none of the 21 hyperplanes")
NONLOC = [i for i in range(21) if i not in LOC]
assert len(NONLOC) == 16
for i in NONLOC:
    s = {(dot(N[i], w) > 0) for w in W.values()}
    assert len(s) == 1, f"form {i} changes sign among the witnesses"
P0 = (10, 10, 30, 30, 0)
for i in NONLOC:
    assert abs(dot(N[i], P0)) >= 10
for w in W.values():
    delta = [a - b for a, b in zip(w, P0)]
    assert sum(abs(d) for d in delta) == 5
print("[E] on the 16 other hyperplanes p, q, u, v have the same signs; Neon's argument also "
      "checks: |c.P0| >= 10 there and ||w - P0||_1 = 5 < 10")

# ---------------------------------------------------------------------------------------
# F. Order relations, for EVERY possible sign of the base on the 16 other forms
# ---------------------------------------------------------------------------------------
# The base B has a_k > 0 (part C); its signs on the 16 other forms are arbitrary.  We do not
# even assume they are realizable: all 2^16 patterns are tested.
sgn = lambda t: 1 if t > 0 else -1
wsign = {name: [sgn(dot(c, w)) for c in N] for name, w in W.items()}
base_loc = {LOC[k]: ORIENT[k] for k in range(5)}   # sign of N[i] on B for local i
count = 0
for pattern in itertools.product((1, -1), repeat=16):
    bs = [0] * 21
    for i, s in zip(NONLOC, pattern):
        bs[i] = s
    for i, s in base_loc.items():
        bs[i] = s
    S = {name: {i for i in range(21) if bs[i] * wsign[name][i] < 0} for name in W}
    assert S["p"] | S["q"] <= S["u"] and S["p"] | S["q"] <= S["v"]
    # local parts of the separating sets (in terms of H_k = ker a_k)
    loc = {name: sorted(k for k in range(5) if LOC[k] in S[name]) for name in W}
    assert loc == {"p": [1], "q": [4], "u": [0, 1, 3, 4], "v": [0, 1, 2, 4]}
    # forced signs for a join T: H1 in S(P), H4 in S(Q), H2 not in S(U), H3 not in S(V)
    assert LOC[1] in S["p"] and LOC[4] in S["q"]
    assert LOC[2] not in S["u"] and LOC[3] not in S["v"]
    count += 1
print(f"[F] for all {count} sign patterns of the base on the other forms: S(P) u S(Q) is "
      "contained in S(U) and S(V); local parts {H1}, {H4}, {H0,H1,H3,H4}, {H0,H1,H2,H4}")

# ---------------------------------------------------------------------------------------
# G. Contradiction
# ---------------------------------------------------------------------------------------
# For a join T (point z): a1(z) < 0, a4(z) < 0, a2(z) > 0, a3(z) > 0.  The four oriented forms
# -a1, -a4, a2, a3 are > 0 at z and sum to zero.
total = tuple(-a - b + c + d for a, b, c, d in zip(ALPHA[1], ALPHA[4], ALPHA[2], ALPHA[3]))
assert total == (0, 0, 0, 0, 0)
print("[G] (-a1) + (-a4) + a2 + a3 = 0 although each term is > 0 on a join: no join exists")

if "--no-enum" in sys.argv:
    print("parts A-G: all checks passed (part H skipped)")
    sys.exit(0)

# ---------------------------------------------------------------------------------------
# H. Exhaustive cross-check (different argument): exact regions, B5 action, direct search
# ---------------------------------------------------------------------------------------
import numpy as np  # noqa: E402


def nullvec(cols):
    k, d = len(cols), len(cols[0])
    M = [[Fraction(cols[j][i]) for j in range(k)] for i in range(d)]
    piv, r = [], 0
    for c in range(k):
        pr = next((i for i in range(r, d) if M[i][c] != 0), None)
        if pr is None:
            continue
        M[r], M[pr] = M[pr], M[r]
        pv = M[r][c]
        M[r] = [a / pv for a in M[r]]
        for i in range(d):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c); r += 1
    free = [c for c in range(k) if c not in piv]
    assert len(free) == 1
    lam = [Fraction(0)] * k
    lam[free[0]] = Fraction(1)
    for row, pc in enumerate(piv):
        lam[pc] = -M[row][free[0]]
    return lam


def circuits(vs):
    out = []
    for k in range(2, 7):
        for S in itertools.combinations(range(len(vs)), k):
            cols = [vs[i] for i in S]
            if rank_frac(cols) != k - 1:
                continue
            lam = nullvec(cols)
            if any(l == 0 for l in lam):
                continue
            mask = sum(1 << i for i in S)
            pos = sum(1 << i for i, l in zip(S, lam) if l > 0)
            out.append((max(S), mask, pos))
    return out


def topes(vs, circs):
    by_max = [[] for _ in vs]
    for m, mask, pos in circs:
        by_max[m].append((mask, pos))
    cur = [0]
    for k in range(len(vs)):
        nxt = []
        for t in cur:
            for s in (0, 1):
                T = t | (s << k)
                if all((T & mask) not in (pos, mask ^ pos) for mask, pos in by_max[k]):
                    nxt.append(T)
        cur = nxt
    return cur


circs = circuits(N)
T = np.array(sorted(topes(N, circs)), dtype=np.int64)   # bit i = 1 iff form i > 0
assert len(T) == 2592
print(f"[H] {len(circs)} circuits, {len(T)} regions (exact, Gordan/Farkas)")
bits = ((T[:, None] >> np.arange(21)) & 1).astype(bool)     # (2592, 21)
pow2 = (1 << np.arange(21)).astype(np.int64)

# signed permutations g = (sigma, eps): (g.y)_k = eps_k * y_{sigma(k)}
group = []
for sigma in itertools.permutations(range(5)):
    for eps in itertools.product((1, -1), repeat=5):
        perm, flip = [], []
        for c in N:
            w = [0] * 5
            for k in range(5):
                w[sigma[k]] += c[k] * eps[k]
            w = tuple(w)
            if w in N:
                perm.append(N.index(w)); flip.append(False)
            else:
                perm.append(N.index(neg(w))); flip.append(True)
        group.append((np.array(perm), np.array(flip)))
assert len(group) == 3840
for perm, flip in group:   # the set of regions is B5-invariant
    gT = (bits[:, perm] ^ flip) @ pow2
    assert np.isin(gT, T).all()
print("[H] the 3840 signed permutations permute the 21 hyperplanes and the 2592 regions")

loc_idx = np.array(LOC)
loc_pos = np.array([o == 1 for o in ORIENT])   # bit value of N[LOC[k]] where a_k > 0
locpos = (bits[:, loc_idx] == loc_pos).all(axis=1)
print(f"[H] {int(locpos.sum())} regions have a0..a4 > 0")
reach = np.zeros(len(T), dtype=bool)
for perm, flip in group:
    gb = bits[:, perm] ^ flip
    reach |= (gb[:, loc_idx] == loc_pos).all(axis=1)
assert reach.all()
print("[H] every one of the 2592 regions is mapped by some signed permutation to a region "
      "where a0..a4 > 0")

wmask = {name: sum(1 << i for i, c in enumerate(N) if dot(c, w) > 0) for name, w in W.items()}
for m in wmask.values():
    assert m in set(T.tolist())
n_checked = 0
mub_claim = 0
for b in np.nonzero(locpos)[0]:
    tb = int(T[b])
    S = T ^ tb
    sp, sq, su, sv = (wmask[k] ^ tb for k in "pquv")
    U = sp | sq
    # direct exhaustive search: no region z with S(p) u S(q) <= S(z) <= S(u) n S(v)
    between = ((S & U) == U) & ((S & ~(su & sv)) == 0)
    assert not between.any()
    # Neon's side remark: {U, V} is exactly the set of minimal upper bounds of {P, Q}
    ub = S[(S & U) == U]
    mins = [m for m in ub.tolist() if not any((o & m) == o and o != m for o in ub.tolist())]
    if sorted(mins) == sorted([su, sv]):
        mub_claim += 1
    n_checked += 1
print(f"[H] for each of the {n_checked} regions with a0..a4 > 0, a direct search over all 2592 "
      "regions finds no region between {P,Q} and {U,V}: R(p), R(q) have no join")
print(f"[H] side remark of the report ({{U,V}} = all minimal upper bounds): true for "
      f"{mub_claim}/{n_checked} of these bases (not used by the proof)")

# ---------------------------------------------------------------------------------------
# I. Side remark of the report on Astra's seven no-join certificates
# ---------------------------------------------------------------------------------------
# "the 4 forms of each of Astra's obstructions are the 4 facets of a square-pyramid
#  localisation of rank 3, the axis x_k varying with the orbit".  Checked on Astra's
#  original file (read from the ZIP archive, never extracted); not used by any proof.
import json  # noqa: E402
import pathlib  # noqa: E402
import zipfile  # noqa: E402
zpath = pathlib.Path(__file__).resolve().parent.parent / "source-astra" / "phase-1-bis.zip"
if zpath.exists():
    cert = json.loads(zipfile.ZipFile(zpath).read(
        "phase-1-bis/experiences/geometrie/h5_certificate.json"))
    ASTRA = [(1,) + t for t in itertools.product((1, -1), repeat=4)]
    ASTRA += [tuple(int(i == j) for j in range(5)) for i in range(5)]
    axes = []
    for case in cert["cases"]:
        four = [ASTRA[j] for j, _ in case["gap"]["dependence"]]
        assert len(four) == 4 and rank_frac(four) == 3
        # forms of H5 in the span of the four (= vanishing on their common kernel X')
        loc = [c for c in ASTRA if rank_frac(four + [c]) == 3]
        coords = [k for k in range(5) if ASTRA[16 + k] in loc]
        assert len(loc) == 5 and len(coords) == 1, (case, loc)
        assert ASTRA[16 + coords[0]] not in four
        axes.append(coords[0] + 1)
    print(f"[I] each of Astra's 7 no-join certificates uses the 4 non-coordinate forms of a rank-3 "
          f"localisation with 5 hyperplanes containing one coordinate hyperplane x_k; axes k = "
          f"{axes} (Neon's uniform choice is k = 5)")
print("all checks passed")
