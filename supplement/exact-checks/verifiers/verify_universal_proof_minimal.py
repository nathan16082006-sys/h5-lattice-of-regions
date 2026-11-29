"""
Minimal standalone exact verifier for the universal computer-free proof
that the hyperpolygonal arrangement H_5 has NO lattice base region.

Requirements:
  - Python 3 standard library ONLY (zero third-party packages).
  - ZERO external data files, ZERO chamber enumeration, ZERO floating-point arithmetic.
  - Run WITHOUT -O so all assertions execute:
        python verify_universal_proof_minimal.py

What this script verifies (matching 01_optimized_proof_english.md step by step):
  Step 0: Definition of H_5 (21 pairwise non-proportional linear forms in R^5, essential of rank 5).
  Step 1: Full B_5-invariance of H_5 (all 3,840 = 2^5 * 5! signed coordinate permutations).
  Step 2: Exact characterization of the rank-3 localization (H_5)_X (5 distinct hyperplanes)
          and exact symbolic positivity of all 5 forms on the closed ordered sector
          0 < x_1 <= x_2 <= x_3 <= x_4 <= x_5 (via Abel gap coordinates).
  Step 3: Exact analytic margin |alpha_H(x_0)| >= 4 on all 16 hyperplanes outside (H_5)_X
          at x_0 = (4, 4, 8, 8, 0), and exact evaluations at the four integer witnesses
          p = (4, 3, 8, 7, 1), q = (4, 5, 8, 9, 1), u = (4, 5, 8, 7, -1), v = (4, 3, 8, 9, -1).
  Step 4: Separating-set inclusions S_B(P) U S_B(Q) <= S_B(U) cap S_B(V) (for EVERY sign vector
          S_0 on the 16 outside hyperplanes) and exact linear identity
          alpha_++ + alpha_-- = 2 * alpha_0 = alpha_+- + alpha_-+ excluding any join P v Q.
"""

from itertools import permutations, product
import time

if not __debug__:
    raise RuntimeError("Run Python without -O so all assertions execute.")


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def canonical_normal(v):
    """Canonicalize a nonzero integer vector up to sign (first nonzero entry > 0)."""
    for c in v:
        if c != 0:
            return tuple(v) if c > 0 else tuple(-x for x in v)
    raise ValueError("Zero vector")


def main():
    t0 = time.perf_counter()

    # ------------------------------------------------------------------
    # Step 0: Construct H_5 from its definition and verify 21 distinct
    #         hyperplanes and rank 5 (essentiality).
    # ------------------------------------------------------------------
    coord_forms = [
        (1, 0, 0, 0, 0),
        (0, 1, 0, 0, 0),
        (0, 0, 1, 0, 0),
        (0, 0, 0, 1, 0),
        (0, 0, 0, 0, 1),
    ]
    diag_forms = [(1,) + eps for eps in product((1, -1), repeat=4)]
    normals = coord_forms + diag_forms
    assert len(normals) == 21

    # Verify every normal is an exact integer tuple and pairwise non-proportional (2x2 minor != 0)
    for v in normals:
        assert len(v) == 5 and all(type(c) is int for c in v)
        assert any(c != 0 for c in v)
    for i in range(21):
        for j in range(i + 1, 21):
            vi, vj = normals[i], normals[j]
            assert any(
                vi[a] * vj[b] != vi[b] * vj[a]
                for a in range(5)
                for b in range(a + 1, 5)
            ), f"Forms {i} and {j} are proportional!"

    # Essentiality: the 5 coordinate hyperplanes intersect only at {0}
    assert coord_forms == [tuple(1 if i == j else 0 for j in range(5)) for i in range(5)]
    print("[PASS Step 0] H_5 constructed: 21 pairwise distinct linear hyperplanes, essential of rank 5.")

    # ------------------------------------------------------------------
    # Step 1: Verify full B_5 symmetry (all 3,840 signed permutations).
    # ------------------------------------------------------------------
    canon_set = {canonical_normal(v) for v in normals}
    assert len(canon_set) == 21
    b5_count = 0
    for perm in permutations(range(5)):
        for signs in product((1, -1), repeat=5):
            b5_count += 1
            for v in normals:
                tv = tuple(signs[k] * v[perm[k]] for k in range(5))
                assert canonical_normal(tv) in canon_set
    assert b5_count == 3840
    print(f"[PASS Step 1] Full B_5 symmetry verified on all {b5_count} signed coordinate permutations.")

    # ------------------------------------------------------------------
    # Step 2: Rank-3 localization (H_5)_X at X = {y1=y2, y3=y4, y5=0}
    #         and exact symbolic positivity on 0 < x1 <= x2 <= x3 <= x4 <= x5.
    # ------------------------------------------------------------------
    # X = span{(1, 1, 0, 0, 0), (0, 0, 1, 1, 0)}
    x_basis = [(1, 1, 0, 0, 0), (0, 0, 1, 1, 0)]
    alpha_0  = ( 0,  0,  0,  0,  1)
    alpha_pp = (-1,  1, -1,  1,  1)
    alpha_pm = (-1,  1,  1, -1,  1)
    alpha_mp = ( 1, -1, -1,  1,  1)
    alpha_mm = ( 1, -1,  1, -1,  1)
    loc_forms = {
        "alpha_0":  alpha_0,
        "alpha_++": alpha_pp,
        "alpha_+-": alpha_pm,
        "alpha_-+": alpha_mp,
        "alpha_--": alpha_mm,
    }

    # Verify each of the 5 forms defines a hyperplane in H_5 and they are pairwise distinct
    loc_canon = {canonical_normal(v) for v in loc_forms.values()}
    assert len(loc_canon) == 5 and loc_canon <= canon_set

    # Verify (H_5)_X contains EXACTLY these 5 hyperplanes and none of the other 16
    actual_loc = {
        canonical_normal(v)
        for v in normals
        if all(dot(v, b) == 0 for b in x_basis)
    }
    assert actual_loc == loc_canon
    outside_normals = [v for v in normals if canonical_normal(v) not in loc_canon]
    assert len(outside_normals) == 16

    # Symbolic positivity on 0 < x1 <= x2 <= x3 <= x4 <= x5 via Abel gaps:
    #   x1 = d0 (> 0), x2 = d0 + d1, ..., x5 = d0 + d1 + d2 + d3 + d4 (d1..d4 >= 0).
    #   sum_i c_i x_i = sum_{k=0}^4 (sum_{i=k}^4 c_i) d_k.
    # Strictly positive on the ENTIRE closed sector iff coeff(d0) > 0 and coeff(d1..d4) >= 0.
    for name, c in loc_forms.items():
        suffix_sums = [sum(c[k:]) for k in range(5)]
        assert suffix_sums[0] > 0 and all(s >= 0 for s in suffix_sums[1:]), (
            f"{name} failed symbolic positivity: suffix sums = {suffix_sums}"
        )
    print("[PASS Step 2] Localization (H_5)_X has exactly 5 hyperplanes; all 5 forms strictly positive on 0 < x1 <= ... <= x5.")

    # ------------------------------------------------------------------
    # Step 3: Basepoint x_0 = (4, 4, 8, 8, 0) in X, analytic margin >= 4,
    #         and four integer witnesses p, q, u, v with ||delta||_1 = 3.
    # ------------------------------------------------------------------
    x0 = (4, 4, 8, 8, 0)
    assert x0[0] == x0[1] and x0[2] == x0[3] and x0[4] == 0  # x0 in X
    for v in loc_forms.values():
        assert dot(v, x0) == 0
    outside_vals_x0 = [dot(v, x0) for v in outside_normals]
    assert min(abs(val) for val in outside_vals_x0) == 4
    assert all(max(abs(c) for c in v) == 1 for v in outside_normals)

    witnesses = {
        "p": (4, 3, 8, 7,  1),
        "q": (4, 5, 8, 9,  1),
        "u": (4, 5, 8, 7, -1),
        "v": (4, 3, 8, 9, -1),
    }
    expected_loc_table = {
        "p": (+1, -1, +1, +1, +3),
        "q": (+1, +3, +1, +1, -1),
        "u": (-1, -1, +1, -3, -1),
        "v": (-1, -1, -3, +1, -1),
    }
    ordered_loc_names = ["alpha_0", "alpha_++", "alpha_+-", "alpha_-+", "alpha_--"]

    for wname, pt in witnesses.items():
        assert len(pt) == 5 and all(type(c) is int for c in pt)
        # Check perturbation L1-norm == 3 < 4
        l1_delta = sum(abs(pt[k] - x0[k]) for k in range(5))
        assert l1_delta == 3
        # Check exact sign agreement with x_0 on ALL 16 outside hyperplanes
        for v, val0 in zip(outside_normals, outside_vals_x0):
            val = dot(v, pt)
            assert val != 0 and val * val0 > 0
        # Check exact table values on the 5 localization forms
        vals_loc = tuple(dot(loc_forms[n], pt) for n in ordered_loc_names)
        assert vals_loc == expected_loc_table[wname], f"Table mismatch for {wname}: {vals_loc}"
        assert all(val != 0 for val in vals_loc)

    print("[PASS Step 3] Basepoint x_0=(4,4,8,8,0) has outside margin 4 > 3 = ||delta||_1; all 4 witnesses p,q,u,v verified.")

    # ------------------------------------------------------------------
    # Step 4: Separating-set inclusions and linear identity contradiction.
    # ------------------------------------------------------------------
    # Since all 5 localization forms are strictly positive on B, for each witness W in {p, q, u, v},
    # the subset of (H_5)_X separating W from B is precisely the set of forms negative at W.
    sep_loc = {}
    for wname, pt in witnesses.items():
        sep_loc[wname] = {
            name for name in ordered_loc_names if dot(loc_forms[name], pt) < 0
        }

    assert sep_loc["p"] == {"alpha_++"}
    assert sep_loc["q"] == {"alpha_--"}
    assert sep_loc["u"] == {"alpha_0", "alpha_++", "alpha_-+", "alpha_--"}
    assert sep_loc["v"] == {"alpha_0", "alpha_++", "alpha_+-", "alpha_--"}

    # Because p, q, u, v have identical signs on all 16 outside hyperplanes,
    # their outside separating sets are identical (S_0) for ANY B in the ordered sector.
    # Therefore P, Q <=_B U and P, Q <=_B V iff (sep_loc[p] | sep_loc[q]) <= (sep_loc[u] & sep_loc[v]):
    lower_req = sep_loc["p"] | sep_loc["q"]
    upper_allow = sep_loc["u"] & sep_loc["v"]
    assert lower_req == {"alpha_++", "alpha_--"}
    assert upper_allow == {"alpha_0", "alpha_++", "alpha_--"}
    assert lower_req <= upper_allow

    # Forced signs on any hypothetical join y in J = P v Q:
    #   alpha_++, alpha_-- in lower_req  ==> alpha_++(y) < 0 and alpha_--(y) < 0
    #   alpha_+-, alpha_-+ not in upper_allow ==> alpha_+-(y) > 0 and alpha_-+(y) > 0
    assert "alpha_++" in lower_req and "alpha_--" in lower_req
    assert "alpha_+-" not in upper_allow and "alpha_-+" not in upper_allow

    # Exact linear identity on R^5: alpha_++ + alpha_-- == 2 * alpha_0 == alpha_+- + alpha_-+
    lhs = tuple(alpha_pp[k] + alpha_mm[k] for k in range(5))
    mid = tuple(2 * alpha_0[k] for k in range(5))
    rhs = tuple(alpha_pm[k] + alpha_mp[k] for k in range(5))
    assert lhs == mid == rhs == (0, 0, 0, 0, 2)

    # Equivalently, (-alpha_++) + (-alpha_--) + alpha_+- + alpha_-+ == 0,
    # while all four terms are strictly positive on y in J => 0 > 0, contradiction!
    zero_sum = tuple(-alpha_pp[k] - alpha_mm[k] + alpha_pm[k] + alpha_mp[k] for k in range(5))
    assert zero_sum == (0, 0, 0, 0, 0)

    print("[PASS Step 4] Separating-set inclusions and linear identity alpha_++ + alpha_-- = 2*y_5 = alpha_+- + alpha_-+ verified.")
    print(f"\nALL MINIMAL UNIVERSAL-PROOF CHECKS PASSED IN {time.perf_counter() - t0:.3f}s (ZERO external data, ZERO enumeration)!")


if __name__ == "__main__":
    main()
