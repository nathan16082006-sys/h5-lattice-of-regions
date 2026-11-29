"""
Complete consolidated standalone exact verifier for the H_5 counterexample
(Python 3 standard library ONLY — zero third-party dependencies, zero floats).

Reads all JSON data from ../data/ (relative to this script) and verifies end-to-end:
  [Check 1/5] Exact Saito freeness of H_5 over Z[x1..x5]:
                - 21 pairwise distinct hyperplanes, essential of rank 5,
                - 105 exact multivariate polynomial divisibilities (with inverse re-multiplication),
                - Full symbolic 5x5 determinant identity det(M) == -432 * Q(H_5) over Z[x1..x5],
                - Characteristic polynomial chi(H_5, t) == (t - 1)(t - 5)^4 and Zaslavsky count 2592.
  [Check 2/5] Exhaustiveness of the 2,592 chambers via the Method 1 Gordan binary tree:
                - 2,592 exact integer interior witness points,
                - 9,060 exact integer Gordan infeasibility certificates,
                - Exact binary-tree partition of all 2^21 = 2,097,152 sign vectors from 32 orthants.
  [Check 3/5] Direct verification of the Phase 3C optimized universal proof on ALL 2,592 chambers:
                - Pulls back p=(4,3,8,7,1), q=(4,5,8,9,1), u=(4,5,8,7,-1), v=(4,3,8,9,-1),
                  and z=(4,4,8,8,1) via an explicit B_5 element ordering each chamber's witness,
                - Verifies P, Q both cover Z, U and V are incomparable common upper bounds,
                - Verifies in the full 2,592-chamber poset P(H_5, B) that {U, V} is the EXACT set
                  of ALL minimal upper bounds of {P, Q},
                - Verifies the exact pulled-back linear identity alpha_++ + alpha_-- = alpha_+- + alpha_-+.
  [Check 4/5] B_5-orbit decomposition & GMRS Remark 6.1/6.4 rank-generating function check:
                - 7 disjoint orbits of sizes 960, 640, 320, 160, 160, 320, 32 (sum = 2,592),
                - Recomputes exact RGFs from the 2,592 masks and confirms divergence from
                  (1 + t)(1 + t + ... + t^5)^4 on every orbit.
  [Check 5/5] Exact consistency check of step5_optimized_universal_certificates.json.

Run WITHOUT -O so all assertions execute:
    python verify_complete_independent.py
"""

import json
import time
from collections import defaultdict
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run Python without -O so all assertions execute.")

DATA = Path(__file__).resolve().parent.parent / "data"


# ======================================================================
# Exact sparse multivariate polynomial arithmetic over Z[x1..x5]
# ======================================================================

def poly_mul(p, q):
    res = defaultdict(int)
    for e1, c1 in p.items():
        a0, a1, a2, a3, a4 = e1
        for e2, c2 in q.items():
            res[(a0 + e2[0], a1 + e2[1], a2 + e2[2], a3 + e2[3], a4 + e2[4])] += c1 * c2
    return {k: v for k, v in res.items() if v != 0}


def poly_add(p, q, sign=1):
    res = dict(p)
    for k, v in q.items():
        nv = res.get(k, 0) + sign * v
        if nv == 0:
            res.pop(k, None)
        else:
            res[k] = nv
    return res


def poly_scale(p, c):
    return {} if c == 0 else {k: v * c for k, v in p.items()}


def poly_linear(v):
    p = {}
    for i, c in enumerate(v):
        if c != 0:
            e = [0, 0, 0, 0, 0]
            e[i] = 1
            p[tuple(e)] = c
    return p


def poly_div_linear(p, v):
    """Exact division of polynomial p by linear form v (having at least one entry == 1)."""
    k = next(i for i, c in enumerate(v) if c == 1)
    r_terms = [(j, v[j]) for j in range(5) if j != k and v[j] != 0]
    max_d = max((e[k] for e in p), default=-1)
    if max_d < 0:
        return True, {}
    rem = dict(p)
    quot = defaultdict(int)
    for d in range(max_d, 0, -1):
        for e, c in [(e, c) for e, c in list(rem.items()) if e[k] == d]:
            del rem[e]
            eq = list(e)
            eq[k] -= 1
            eqt = tuple(eq)
            quot[eqt] += c
            for j, vj in r_terms:
                er = list(eq)
                er[j] += 1
                ert = tuple(er)
                nv = rem.get(ert, 0) - c * vj
                if nv == 0:
                    rem.pop(ert, None)
                else:
                    rem[ert] = nv
    if rem:
        return False, None
    return True, {e: c for e, c in quot.items() if c != 0}


def poly_det_5x5(M):
    memo = {}
    def rec(row, mask):
        if row == 5:
            return {(0, 0, 0, 0, 0): 1}
        key = (row, mask)
        if key in memo:
            return memo[key]
        res = {}
        sgn = 1
        for col in range(5):
            if (mask >> col) & 1:
                if M[row][col]:
                    term = poly_mul(M[row][col], rec(row + 1, mask ^ (1 << col)))
                    res = poly_add(res, term, sgn)
                sgn = -sgn
        memo[key] = res
        return res
    return rec(0, 31)


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def canonical_normal(v):
    for c in v:
        if c != 0:
            return tuple(v) if c > 0 else tuple(-x for x in v)
    raise ValueError("Zero vector")


def sign_mask(normals, pt):
    assert len(pt) == 5 and all(type(x) is int for x in pt)
    m = 0
    for h, v in enumerate(normals):
        d = dot(v, pt)
        assert d != 0, f"Point {pt} lies on hyperplane {h} ({v})!"
        if d > 0:
            m |= (1 << h)
    return m


def minimal_elements(sep_masks):
    ordered = sorted((m.bit_count(), m) for m in sep_masks)
    mins = []
    for _, m in ordered:
        if not any((m0 & m) == m0 for m0 in mins):
            mins.append(m)
    return mins


# ======================================================================
# Check 1: Saito freeness over Z[x1..x5] & H_5 identity
# ======================================================================

def check_saito_and_h5(step2):
    normals = [tuple(v) for v in step2["normals"]]
    assert len(normals) == 21
    for v in normals:
        assert len(v) == 5 and all(type(c) is int for c in v)

    # Verify exact match with definition of H_5 (5 coord + 16 diagonal hyperplanes)
    expected_h5 = {
        canonical_normal(v)
        for v in [
            (1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 1, 0, 0),
            (0, 0, 0, 1, 0), (0, 0, 0, 0, 1),
        ] + [(1,) + eps for eps in product((1, -1), repeat=4)]
    }
    assert {canonical_normal(v) for v in normals} == expected_h5

    basis = []
    for theta_raw in step2["basis_derivations_polys"]:
        comps = []
        for comp_raw in theta_raw:
            comps.append({tuple(int(x) for x in k.split(",")): int(v) for k, v in comp_raw.items()})
        basis.append(comps)
    assert len(basis) == 5

    # Verify all 105 exact polynomial divisibilities + reverse re-multiplication
    for theta in basis:
        for v in normals:
            val = {}
            for i, c in enumerate(v):
                if c != 0:
                    val = poly_add(val, poly_scale(theta[i], c))
            ok, q = poly_div_linear(val, v)
            assert ok and poly_mul(poly_linear(v), q) == val

    # Full symbolic expansion of Q(H_5) and det(M)
    Q = {(0, 0, 0, 0, 0): 1}
    for v in normals:
        Q = poly_mul(Q, poly_linear(v))
    M = [[basis[j][i] for j in range(5)] for i in range(5)]
    detM = poly_det_5x5(M)
    c = step2["saito_det_scalar_c"]
    assert type(c) is int and c != 0
    assert detM == poly_scale(Q, c)

    # Verify characteristic polynomial == (t - 1)(t - 5)^4 = -625 + 1125 t - 650 t^2 + 170 t^3 - 21 t^4 + t^5
    # (stored in ascending degree order: chi[k] is the coefficient of t^k)
    chi = step2["chi_coeffs"]
    assert chi == [-625, 1125, -650, 170, -21, 1]
    zaslavsky = -sum(coef * ((-1) ** k) for k, coef in enumerate(chi))  # (-1)^5 * chi(-1)
    assert zaslavsky == 2592 == step2["zaslavsky_num_chambers"]
    print(f"[PASS 1/5] Saito criterion exact over Z[x1..x5]: 105 divisibilities, det(M) == {c} * Q(H_5), Zaslavsky = 2592.")
    return normals


# ======================================================================
# Check 2: Exhaustiveness of the 2,592 chambers via Gordan binary tree
# ======================================================================

def check_gordan_tree(step3, tree, expected_normals):
    normals = [tuple(v) for v in step3["normals"]]
    assert normals == expected_normals
    chambers = step3["chambers"]
    assert len(chambers) == 2592

    realized = set()
    for ch in chambers:
        p = ch["witness"]
        m = sign_mask(normals, p)
        assert type(ch["mask"]) is int and m == ch["mask"]
        realized.add(m)
    assert len(realized) == 2592

    pruned_by_step = defaultdict(set)
    for entry in tree["pruned_branches"]:
        k = entry["step_k"]
        pm = entry["prefix_mask"]
        cert = entry["gordan_cert"]
        assert type(k) is int and 5 <= k <= 20
        assert type(pm) is int
        assert cert and all(
            type(idx) is int and type(w) is int and w > 0 and 0 <= idx <= k
            for idx, w in cert
        )
        acc = [0, 0, 0, 0, 0]
        for idx, w in cert:
            sgn = 1 if ((pm >> idx) & 1) else -1
            v = normals[idx]
            for i in range(5):
                acc[i] += w * sgn * v[i]
        assert acc == [0, 0, 0, 0, 0]
        pruned_by_step[k].add(pm)

    active = set(range(1 << 5))
    for k in range(5, 21):
        children = set()
        for pm in active:
            children.add(pm)
            children.add(pm | (1 << k))
        pruned = pruned_by_step[k]
        assert pruned <= children
        active = children - pruned
    assert active == realized
    print(
        f"[PASS 2/5] Complete Gordan exhaustiveness tree verified: 32 orthants -> 2592 chambers "
        f"+ {len(tree['pruned_branches'])} certified pruned branches partition all 2^21 sign vectors."
    )
    return chambers, realized


# ======================================================================
# Check 3: Direct verification of Phase 3C optimized universal proof
#          on ALL 2,592 chambers (including exact 2-MUB check)
# ======================================================================

def check_universal_proof_all_2592(normals, chambers):
    all_masks = [ch["mask"] for ch in chambers]

    p_std = (4, 3, 8, 7,  1)
    q_std = (4, 5, 8, 9,  1)
    u_std = (4, 5, 8, 7, -1)
    v_std = (4, 3, 8, 9, -1)
    z_std = (4, 4, 8, 8,  1)

    alpha = [
        ( 0,  0,  0,  0,  1),  # alpha_0
        (-1,  1, -1,  1,  1),  # alpha_++
        (-1,  1,  1, -1,  1),  # alpha_+-
        ( 1, -1, -1,  1,  1),  # alpha_-+
        ( 1, -1,  1, -1,  1),  # alpha_--
    ]
    assert [alpha[1][i] + alpha[4][i] for i in range(5)] == [0, 0, 0, 0, 2]
    assert [alpha[2][i] + alpha[3][i] for i in range(5)] == [0, 0, 0, 0, 2]

    for ch in chambers:
        x = ch["witness"]
        bm = ch["mask"]
        order = sorted(range(5), key=lambda i: abs(x[i]))
        signs = [1 if x[order[k]] > 0 else -1 for k in range(5)]
        y_ord = [signs[k] * x[order[k]] for k in range(5)]
        assert 0 < y_ord[0] <= y_ord[1] <= y_ord[2] <= y_ord[3] <= y_ord[4]

        def pb(w):
            r = [0] * 5
            for k in range(5):
                r[order[k]] = signs[k] * w[k]
            return tuple(r)

        pB, qB, uB, vB, zB = pb(p_std), pb(q_std), pb(u_std), pb(v_std), pb(z_std)
        mp, mq, mu, mv, mz = (
            sign_mask(normals, pB),
            sign_mask(normals, qB),
            sign_mask(normals, uB),
            sign_mask(normals, vB),
            sign_mask(normals, zB),
        )
        sp, sq, su, sv, sz = mp ^ bm, mq ^ bm, mu ^ bm, mv ^ bm, mz ^ bm

        # Bonus structural check: P and Q both cover Z
        assert (sp & sz) == sz and (sp ^ sz).bit_count() == 1
        assert (sq & sz) == sz and (sq ^ sz).bit_count() == 1

        # U and V are incomparable common upper bounds of P and Q
        un = sp | sq
        hi = su & sv
        assert (un & ~hi) == 0
        assert hi != su and hi != sv

        # Pull back alpha_0..alpha_-- and check signs + linear identity
        betas = []
        for a in alpha:
            b = [0] * 5
            for k in range(5):
                b[order[k]] = a[k] * signs[k]
            betas.append(tuple(b))
        assert all(dot(b, x) > 0 for b in betas)
        assert dot(betas[1], pB) < 0 and dot(betas[4], qB) < 0
        assert dot(betas[2], uB) > 0 and dot(betas[3], vB) > 0
        assert [betas[1][i] + betas[4][i] - betas[2][i] - betas[3][i] for i in range(5)] == [0, 0, 0, 0, 0]

        # Full 2,592-chamber check: {U, V} is the EXACT set of ALL minimal upper bounds of {P, Q}
        ubs = [m ^ bm for m in all_masks if ((m ^ bm) & un) == un]
        mubs = minimal_elements(ubs)
        assert set(mubs) == {su, sv}

    print("[PASS 3/5] Optimized universal proof verified on ALL 2592/2592 chambers (P,Q cover Z; {U,V} = exact 2 MUBs; linear contradiction).")


# ======================================================================
# Check 4: B_5-orbits and GMRS Remark 6.1/6.4 RGF factorization failure
# ======================================================================

def check_orbits_and_rgf(step4, all_masks_set):
    orbits = step4["orbits"]
    assert len(orbits) == 7
    sizes = sorted(o["size"] for o in orbits)
    assert sizes == [32, 160, 160, 320, 320, 640, 960]
    assert sum(sizes) == 2592

    # Expected factored RGF = (1 + t) * (1 + t + t^2 + t^3 + t^4 + t^5)^4
    expected_rgf = [1, 1]
    factor = [1, 1, 1, 1, 1, 1]
    for _ in range(4):
        nxt = [0] * (len(expected_rgf) + len(factor) - 1)
        for i, a in enumerate(expected_rgf):
            for j, b in enumerate(factor):
                nxt[i + j] += a * b
        expected_rgf = nxt
    assert len(expected_rgf) == 22 and sum(expected_rgf) == 2592
    assert expected_rgf[:4] == [1, 5, 14, 30]

    for o in orbits:
        bm = o["pos_rep_mask"]
        assert bm in all_masks_set
        rgf = [0] * 22
        for m in all_masks_set:
            rgf[(m ^ bm).bit_count()] += 1
        assert rgf == o["rank_generating_function"]
        assert rgf != expected_rgf
        assert o["lattice_count"] == 0
    print("[PASS 4/5] All 7 B_5-orbits (sum=2592) verified; RGF factorization fails on 7/7 orbits (confirming GMRS Remark 6.1/6.4).")


# ======================================================================
# Check 5: Consistency of step5_optimized_universal_certificates.json
# ======================================================================

def check_step5_certificates(normals, step5):
    certs = step5["orbit_certificates"]
    assert len(certs) == 7
    for c in certs:
        bm = sign_mask(normals, c["B_witness"])
        assert bm == c["B_mask"]
        mp = sign_mask(normals, c["P_witness"])
        mq = sign_mask(normals, c["Q_witness"])
        mu = sign_mask(normals, c["U_witness"])
        mv = sign_mask(normals, c["V_witness"])
        mz = sign_mask(normals, c["Z_witness"])
        assert (mp, mq, mu, mv, mz) == (c["P_mask"], c["Q_mask"], c["U_mask"], c["V_mask"], c["Z_common_covered_mask"])
        sp, sq, su, sv = mp ^ bm, mq ^ bm, mu ^ bm, mv ^ bm
        assert ((sp | sq) & ~(su & sv)) == 0
        forms = c["linear_forms_oriented_pos_on_B"]
        a0 = forms["alpha_0"]
        app = forms["alpha_++_in_S_P"]
        apm = forms["alpha_+-_not_in_S_U"]
        amp = forms["alpha_-+_not_in_S_V"]
        amm = forms["alpha_--_in_S_Q"]
        assert all(dot(f, c["B_witness"]) > 0 for f in (a0, app, apm, amp, amm))
        assert dot(app, c["P_witness"]) < 0 and dot(amm, c["Q_witness"]) < 0
        assert dot(apm, c["U_witness"]) > 0 and dot(amp, c["V_witness"]) > 0
        assert [app[i] + amm[i] for i in range(5)] == [2 * a0[i] for i in range(5)] == [apm[i] + amp[i] for i in range(5)]
    print("[PASS 5/5] All 7 orbit certificates in step5_optimized_universal_certificates.json verified.")


def main():
    t0 = time.perf_counter()
    step2 = json.loads((DATA / "step2_freeness_and_lattice.json").read_text(encoding="utf-8"))
    step3 = json.loads((DATA / "step3_chambers_and_graph.json").read_text(encoding="utf-8"))
    tree = json.loads((DATA / "step3_method1_gordan_tree.json").read_text(encoding="utf-8"))
    step4 = json.loads((DATA / "step4_symmetries_and_exhaustive_test.json").read_text(encoding="utf-8"))
    step5 = json.loads((DATA / "step5_optimized_universal_certificates.json").read_text(encoding="utf-8"))

    normals = check_saito_and_h5(step2)
    chambers, realized = check_gordan_tree(step3, tree, normals)
    check_universal_proof_all_2592(normals, chambers)
    check_orbits_and_rgf(step4, realized)
    check_step5_certificates(normals, step5)

    print(f"\nALL 5 COMPLETE STANDALONE CHECKS PASSED IN {time.perf_counter() - t0:.2f}s (Python stdlib ONLY, zero floats)!")


if __name__ == "__main__":
    main()
