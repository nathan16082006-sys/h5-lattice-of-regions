#!/usr/bin/env python3
"""Static checks of the Lean sources of phase 3.

1. Forbidden mechanisms (searched in the code with comments and strings removed):
   sorry, admit, axiom declarations, native_decide, ofReduceBool / trustCompiler,
   implemented_by, extern, unsafe, debug.skipKernelTC, opaque declarations.
2. Inventory of `set_option` (each must be a harmless budget / output option) and of
   meta-programming (`elab`, `run_cmd`, `macro`), which is allowed only in the two audit
   files H5/Main.lean and H5/Audit.lean (it adds no axiom and is not used by any proof).
3. Import closures of the two final modules; the closure of H5.ProofB.Main must contain no
   H5.ProofA module.

Usage: python3 -I scripts/static_checks.py lean
"""
import pathlib
import re
import sys

root = pathlib.Path(sys.argv[1])
files = sorted(p for p in root.rglob("*.lean") if ".lake" not in p.parts)


def strip(src):
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and src.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            out.append("\n" if src[i] == "\n" else " "); i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
            continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append('""'); i = j + 1; continue
        out.append(src[i]); i += 1
    return "".join(out)


FORBIDDEN = [r"\bsorry\b", r"\badmit\b", r"^\s*(private\s+|protected\s+)?axiom\b",
             r"\bnative_decide\b", r"ofReduceBool", r"trustCompiler", r"implemented_by",
             r"@\[\s*extern", r"\bunsafe\b", r"skipKernelTC", r"^\s*opaque\b",
             r"Lean\.Elab\.Tactic\.evalNativeDecide"]
META_ALLOWED = {"H5/Main.lean", "H5/Audit.lean"}
ok = True
print(f"{len(files)} Lean files scanned")
for p in files:
    rel = p.relative_to(root).as_posix()
    code = strip(p.read_text(encoding="utf-8"))
    for pat in FORBIDDEN:
        for m in re.finditer(pat, code, re.M):
            line = code.count("\n", 0, m.start()) + 1
            print(f"FORBIDDEN {pat!r} in {rel}:{line}"); ok = False
    for m in re.finditer(r"set_option\s+([\w.]+)\s+(\S+)", code):
        line = code.count("\n", 0, m.start()) + 1
        opt = m.group(1)
        harmless = opt in ("maxHeartbeats", "maxRecDepth", "linter.unusedSimpArgs") or opt.startswith("pp.")
        print(f"set_option {opt} {m.group(2)} in {rel}:{line} -> {'harmless (budget/output)' if harmless else 'CHECK'}")
        ok &= harmless
    for m in re.finditer(r"^\s*(elab|run_cmd|run_meta|macro|syntax|initialize)\b", code, re.M):
        line = code.count("\n", 0, m.start()) + 1
        allowed = rel in META_ALLOWED
        print(f"meta-programming '{m.group(1)}' in {rel}:{line} -> {'audit file, allowed' if allowed else 'NOT ALLOWED'}")
        ok &= allowed
print("forbidden mechanisms:", "none" if ok else "FOUND")

# import closures
imports = {}
for p in files:
    mod = p.relative_to(root).with_suffix("").as_posix().replace("/", ".")
    imports[mod] = re.findall(r"^import\s+(\S+)", p.read_text(encoding="utf-8"), re.M)


def closure(m):
    seen, todo = set(), [m]
    while todo:
        x = todo.pop()
        if x in seen or x not in imports:
            continue
        seen.add(x); todo += imports[x]
    return seen


for target in ["H5.ProofA.Main", "H5.ProofB.Main", "H5.Main"]:
    c = sorted(closure(target))
    ext = sorted({i for x in c for i in imports[x] if i not in imports})
    print(f"import closure of {target} ({len(c)} project modules; external: {', '.join(ext)}):")
    for x in c:
        print(f"  {x}")
bad = [x for x in closure("H5.ProofB.Main") if x.startswith("H5.ProofA")]
print("H5.ProofB.Main imports no H5.ProofA module:", "PASS" if not bad else f"FAIL {bad}")
ok &= not bad
sys.exit(0 if ok else 1)
