#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
command -v lake >/dev/null || export PATH="$HOME/.elan/bin:$PATH"
mkdir -p replayed-results
out="$PWD/replayed-results"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -I scripts/gen_lean_certificates.py certificate-input/h5-data.zip "$tmp/Certificates.lean"
python3 -I scripts/gen_lean_freeness.py certificate-input/h5-data.zip "$tmp/FreenessData.lean"
cmp "$tmp/Certificates.lean" lean/H5/ProofA/Certificates.lean
cmp "$tmp/FreenessData.lean" lean/H5/FreenessData.lean
python3 -I scripts/audit_neon_proof.py --no-enum | tee "$out/audit_neon_proof.txt"
python3 -I scripts/static_checks.py lean | tee "$out/static_checks.txt"
(cd lean
lake exe cache get
rm -rf .lake/build
lake build H5.ProofB.Main 2>&1 | tee "$out/build_proofB_only.log"
if grep -q 'Built H5.ProofA' "$out/build_proofB_only.log"; then exit 1; fi
rm -rf .lake/build
lake build 2>&1 | tee "$out/clean_build.log"
grep -q 'bez_question_negative and bez_question_negative_universal have syntactically identical statements' "$out/clean_build.log"
grep 'depends on axioms' "$out/clean_build.log" > "$out/axioms.txt"
if grep -v '\[propext, Classical.choice, Quot.sound\]' "$out/axioms.txt"; then exit 1; fi
lake env lean H5/Audit.lean | tee "$out/dependencies.txt"
)
if [[ ${1:-} == --external ]]; then
  bash scripts/external_check.sh 2>&1 | tee "$out/external_check.txt"
fi
