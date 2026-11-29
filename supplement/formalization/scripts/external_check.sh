#!/usr/bin/env bash
# Re-verification of the two proofs outside the elaborator.
#  - leanchecker / leanchecker-paranoid : replay every declaration of each H5 module in a
#    fresh Lean kernel (imports trusted from their .olean files);
#  - nanoda_bin : independent type checker (Rust) run on an export of the full dependency
#    closure (Mathlib included) of each final theorem, with a strict axiom whitelist;
#  - lean4lean : attempted; the binary shipped with the toolchain cannot read the .olean
#    files of this Lean version (reported as such, not counted).
# Prerequisite: the project is built (lake build).  Tools ship with leanprover/lean4:v4.36.0.
# Output: results/external_check.txt (run from phase-3-formalization/).
set -uo pipefail
cd "$(dirname "$0")/../lean"
command -v lake >/dev/null || export PATH="$HOME/.elan/bin:$PATH"
MODS="H5.Defs H5.SignCells H5.Forms H5.Symmetry H5.Arrangement H5.Saito H5.FreenessData
 H5.Freeness H5.Sanity H5.ProofA.Checkers H5.ProofA.Certificates H5.ProofA.Combinatorics
 H5.ProofA.Main H5.ProofB.Universal H5.ProofB.Main H5.Main H5.Audit"
tmp=$(mktemp -d)
status=0

echo "# Toolchain: $(lake env lean --version)"
for tool in leanchecker leanchecker-paranoid; do
  echo
  echo "# $tool (replay of the declarations of each module in a fresh kernel)"
  for m in $MODS; do
    if lake env $tool "$m" > "$tmp/$tool.$m.log" 2>&1; then
      echo "$m : exit 0"
    else
      echo "$m : FAILED"; cat "$tmp/$tool.$m.log"; status=1
    fi
  done
done

nanoda() {  # label, module, theorems...
  label=$1; mod=$2; shift 2
  echo
  echo "## export of the closure of: $* (environment of module $mod)"
  lake env leanexport "$mod" -- "$@" > "$tmp/$label.ndjson"
  echo "export: $(wc -l < "$tmp/$label.ndjson") lines, $(du -h "$tmp/$label.ndjson" | cut -f1)," \
       "sha256 $(sha256sum "$tmp/$label.ndjson" | cut -c1-16)…"
  python3 -I - "$tmp/$label.ndjson" <<'PY'
import json, sys
axioms, decls = [], 0
for line in open(sys.argv[1]):
    d = json.loads(line)
    for k in ("axiom", "axiomInfo"):
        if k in d:
            axioms.append(d[k].get("name", d[k]))
    if any(k in d for k in ("axiom", "axiomInfo", "def", "defnInfo", "thm", "thmInfo",
                            "opaque", "opaqueInfo", "quot", "quotInfo", "inductive",
                            "inductInfo")):
        decls += 1
print(f"axiom declarations in the export: {len(axioms)}")
PY
  for mode in permissive strict; do
    hard=false; [ $mode = strict ] && hard=true
    cat > "$tmp/$label.$mode.json" <<JSON
{
  "export_file_path": "$tmp/$label.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": $hard,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
JSON
    echo "### nanoda, $mode mode (strict: any axiom other than propext, Classical.choice, Quot.sound is a fatal error)"
    if ! ( time lake env nanoda_bin "$tmp/$label.$mode.json" ) 2>&1; then status=1; fi
  done
}

echo
echo "# nanoda_bin (independent type checker written in Rust)"
nanoda first  H5.ProofA.Main bez_question_negative H5_counterexample
nanoda second H5.ProofB.Main bez_question_negative_universal H5_counterexample_universal

echo
echo "# lean4lean (attempt)"
lake env lean4lean H5.Defs 2>&1 | head -3
echo "(lean4lean is not counted among the external checks: see message above)"

rm -rf "$tmp"
echo
[ $status -eq 0 ] && echo "EXTERNAL CHECKS: ALL PASSED" || echo "EXTERNAL CHECKS: SOME FAILED"
exit $status
