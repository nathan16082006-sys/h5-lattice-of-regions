#!/usr/bin/env python3
"""Mutation tests: corrupt one datum in a copy of the Lean project and rebuild the two
final modules separately.  A mutation must be rejected by every proof that depends on the
corrupted datum; the other proof must still build.  This shows *empirically* which data are
shared by the two proofs and which are specific to one of them.

  A* : data of the first proof (Astra's certificates)        expected: A fails, B builds
  S* : shared data (table of H5, freeness data, sector)       expected: A fails, B fails
  B* : data of the second proof (Neon's forms and witnesses)  expected: A builds, B fails

Requires the main project to be built once (its .lake is reused read-only).
Usage: python3 -I scripts/mutation_tests.py lean > results/mutation_tests.txt
"""
import pathlib
import shutil
import subprocess
import sys
import tempfile

SRC = pathlib.Path(sys.argv[1]).resolve()
ELAN = pathlib.Path.home() / ".elan" / "bin"

# name, expected (A fails?, B fails?), [(file, old, new), ...]
MUTATIONS = [
    ("A1_sector_certificate_weight", (True, False),
     [("H5/ProofA/Certificates.lean", "(0, [(0, 2), (5, 1), (10, 1)])", "(0, [(0, 2), (5, 1), (10, 2)])")]),
    ("A2_nojoin_orientation", (True, False),
     [("H5/ProofA/Certificates.lean", "dep := [(6, -1, 1), (7, 1, 1), (10, 1, 1), (11, -1, 1)] },",
       "dep := [(6, 1, 1), (7, 1, 1), (10, 1, 1), (11, -1, 1)] },")]),
    ("A3_nojoin_upper_bound_moved", (True, False),
     [("H5/ProofA/Certificates.lean", "u := ![1, 5, 3, 4, -2], v := ![3, 4, 5, 1, -2],",
       "u := ![1, 5, 3, 4, -2], v := ![3, 4, 5, 1, 2],")]),
    ("A4_sector_coverage", (True, False),
     [("H5/ProofA/Certificates.lean", "  (63, [(1, 2), (9, 1), (10, 1)])", "  (62, [(1, 2), (9, 1), (10, 1)])")]),
    ("S1_hyperplane_x4_replaced_by_x3+x4", (True, True),
     [("H5/Forms.lean", "![0, 0, 0, 0, 1]]", "![0, 0, 0, 1, 1]]")]),
    ("S2_freeness_quotient_coefficient", (True, True),
     [("H5/FreenessData.lean", "(-1, 4, 0, 0, 0, 0), (-2, 3, 1, 0, 0, 0)",
       "(-1, 4, 0, 0, 0, 0), (-3, 3, 1, 0, 0, 0)")]),
    ("S3_freeness_derivation_coefficient", (True, True),
     [("H5/FreenessData.lean", "![![-1, -2, 6, 6, -2, 3, -6, -6, 2, 3, -6, -6, 3, -6, 3]",
       "![![-1, -2, 6, 6, -2, 3, -6, -6, 2, 3, -6, -6, 3, -6, 4]")]),
    ("S4_open_sector_bound_weakened", (True, True),
     [("H5/Forms.lean", "def SortedPos (y : Vec 5) : Prop := 0 < y 0 ∧",
       "def SortedPos (y : Vec 5) : Prop := 0 ≤ y 0 ∧")]),
    ("B1_witness_q_on_hyperplane_x5", (False, True),
     [("H5/ProofB/Universal.lean", "def wq : Fin 5 → ℤ := ![9, 11, 29, 31, 1]",
       "def wq : Fin 5 → ℤ := ![9, 11, 29, 31, 0]")]),
    ("B2_witness_p_not_separated_by_H1", (False, True),
     [("H5/ProofB/Universal.lean", "def wp : Fin 5 → ℤ := ![11, 9, 31, 29, 1]",
       "def wp : Fin 5 → ℤ := ![9, 11, 31, 29, 1]")]),
    ("B3_witness_u_no_longer_upper_bound", (False, True),
     [("H5/ProofB/Universal.lean", "def wu : Fin 5 → ℤ := ![9, 11, 31, 29, -1]",
       "def wu : Fin 5 → ℤ := ![9, 11, 29, 31, -1]")]),
    # v - 20 (e0 + e1): same values of the five alpha's, other signs on x1, x2
    ("B4_witness_v_moved_along_X", (False, True),
     [("H5/ProofB/Universal.lean", "def wv : Fin 5 → ℤ := ![11, 9, 29, 31, -1]",
       "def wv : Fin 5 → ℤ := ![-9, -11, 29, 31, -1]")]),
    ("B5_membership_index", (False, True),
     [("H5/ProofB/Universal.lean", "def idx : Fin 5 → Fin 21 := ![20, 11, 13, 12, 10]",
       "def idx : Fin 5 → Fin 21 := ![20, 11, 13, 12, 9]")]),
    # replace alpha_3 by another form of H5, consistently (membership still holds)
    ("B6_alpha3_replaced_by_other_form_of_H5", (False, True),
     [("H5/ProofB/Universal.lean", "![1, -1, -1, 1, 1],\n    ![1, -1, 1, -1, 1]]",
       "![1, 1, -1, -1, 1],\n    ![1, -1, 1, -1, 1]]"),
      ("H5/ProofB/Universal.lean", "def idx : Fin 5 → Fin 21 := ![20, 11, 13, 12, 10]",
       "def idx : Fin 5 → Fin 21 := ![20, 11, 13, 6, 10]")]),
]


def build(d, target):
    env = {"PATH": f"{ELAN}:/usr/bin:/bin", "HOME": str(pathlib.Path.home())}
    r = subprocess.run(["lake", "build", target], cwd=d, env=env, capture_output=True,
                       text=True, timeout=3000)
    errs = [l for l in (r.stdout + r.stderr).splitlines() if l.startswith("error")]
    return r.returncode != 0, errs[:3]


def main():
    tmp = pathlib.Path(tempfile.mkdtemp())
    all_ok = True
    for name, (expA, expB), edits in MUTATIONS:
        d = tmp / name
        d.mkdir()
        for f in ["H5", "H5.lean", "lakefile.toml", "lean-toolchain", "lake-manifest.json"]:
            (shutil.copytree if (SRC / f).is_dir() else shutil.copy)(SRC / f, d / f)
        (d / ".lake").mkdir()
        (d / ".lake" / "packages").symlink_to(SRC / ".lake" / "packages")
        shutil.copytree(SRC / ".lake" / "build", d / ".lake" / "build")
        for f, old, new in edits:
            p = d / f
            s = p.read_text(encoding="utf-8")
            assert s.count(old) >= 1, (name, old)
            p.write_text(s.replace(old, new, 1), encoding="utf-8")   # first occurrence
        failA, errA = build(d, "H5.ProofA.Main")
        failB, errB = build(d, "H5.ProofB.Main")
        ok = (failA, failB) == (expA, expB)
        all_ok &= ok
        print(f"{name}: first proof {'REJECTED' if failA else 'builds'}, "
              f"second proof {'REJECTED' if failB else 'builds'}  "
              f"[expected A {'rejected' if expA else 'builds'}, B {'rejected' if expB else 'builds'}] "
              f"{'OK' if ok else '<-- UNEXPECTED'}")
        for e in (errA if failA else []) :
            print(f"    A: {e[:170]}")
        for e in (errB if failB else []):
            print(f"    B: {e[:170]}")
        sys.stdout.flush()
        shutil.rmtree(d)
    print("ALL AS EXPECTED" if all_ok else "SOME MUTATIONS BEHAVED UNEXPECTEDLY")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
