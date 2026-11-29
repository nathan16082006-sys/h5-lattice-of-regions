import H5.Main

/-!
# Machine-checked dependency audit of the two proofs

`#dependency_report` computes, for each of the two final theorems, the set of **all**
constants its statement and proof term reach (transitively, through types and values,
Mathlib and core included), and reports the constants defined in this project.

It **fails the build** unless:
* the closure of `bez_question_negative_universal` contains no constant declared in a
  module `H5.ProofA.*` (first proof: certificate checkers, Astra's certificates, their
  kernel verification) — in particular none of `H5.noJoinCerts`, `H5.sectorCerts`,
  `H5.vary`, `H5.sector_valid`, `H5.noJoinCerts_valid`, `H5.sector_sound`;
* the closure of `bez_question_negative` contains no constant of `H5.ProofB.*`.

This is a statement about proof terms, stronger than a statement about imports.  (It is
also true at the level of imports: `H5.ProofB.Main` does not import any `H5.ProofA`
module, see `results/import_closure.txt`.)
-/

open Lean Elab Command

namespace H5.Audit

/-- All constants reachable from `root` through types and values. -/
def closure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    unless seen.contains n do
      seen := seen.insert n
      if let some ci := env.find? n then
        for m in ci.getUsedConstantsAsSet do
          unless seen.contains m do
            todo := todo.push m
  return seen

/-- The module declaring `n`. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `«current module»

def toSortedArray (s : NameSet) : Array Name := Id.run do
  let mut a : Array Name := #[]
  for n in s do
    a := a.push n
  return a.qsort Name.lt

def card (s : NameSet) : Nat := (toSortedArray s).size

/-- Constants of `s` declared in this project (modules `H5.*`). -/
def ours (env : Environment) (s : NameSet) : NameSet :=
  s.filter fun n => (moduleOf env n).getRoot == `H5

def isPrefixOfModule (pre : Name) (m : Name) : Bool := pre.isPrefixOf m

def listing (env : Environment) (s : NameSet) : MessageData := Id.run do
  let arr := toSortedArray s
  let mods := (arr.map (moduleOf env)).toList.eraseDups
  let mut msg : MessageData := m!""
  for m in mods.toArray.qsort Name.lt do
    let here := arr.filter fun n => moduleOf env n == m
    let pub := here.filter fun n => !n.isInternal
    msg := msg ++ m!"\n  [{m}] {here.size} constants ({pub.size} non-auxiliary):"
    for n in pub do
      msg := msg ++ m!"\n    {n}"
  return msg

elab "#dependency_report" : command => do
  let env ← getEnv
  let cA := closure env ``bez_question_negative
  let cB := closure env ``bez_question_negative_universal
  let oA := ours env cA
  let oB := ours env cB
  let shared := oA.filter oB.contains
  let onlyA := oA.filter fun n => !oB.contains n
  let onlyB := oB.filter fun n => !oA.contains n
  let outside (s : NameSet) := s.filter fun n => (moduleOf env n).getRoot != `H5
  -- the checks
  let badB := oB.filter fun n => isPrefixOfModule `H5.ProofA (moduleOf env n)
  unless card badB == 0 do
    throwError "second proof depends on first-proof constants: {toSortedArray badB}"
  let badA := oA.filter fun n => isPrefixOfModule `H5.ProofB (moduleOf env n)
  unless card badA == 0 do
    throwError "first proof depends on second-proof constants: {toSortedArray badA}"
  for n in [``H5.noJoinCerts, ``H5.sectorCerts, ``H5.vary, ``H5.sector_valid,
      ``H5.noJoinCerts_valid, ``H5.sector_sound, ``H5.NoJoinCert.obstructed] do
    unless cA.contains n do throwError "sanity: {n} should be used by the first proof"
    if cB.contains n then throwError "second proof uses {n}"
  logInfo m!"DEPENDENCY REPORT
closure of bez_question_negative (first proof): {card cA} constants in total, \
{card (outside cA)} from Lean core / Batteries / Mathlib, {card oA} from this project
closure of bez_question_negative_universal (second proof): {card cB} constants in total, \
{card (outside cB)} from Lean core / Batteries / Mathlib, {card oB} from this project
project constants used by both proofs: {card shared}
project constants used only by the first proof: {card onlyA}
project constants used only by the second proof: {card onlyB}
CHECK PASSED: the second proof uses no constant of the modules H5.ProofA.* \
(no certificate, no sector certificate, no no-join certificate, no checker)
CHECK PASSED: the first proof uses no constant of the modules H5.ProofB.*

== SHARED project constants (used by both final theorems) ==={listing env shared}

== project constants used ONLY by the first proof ==={listing env onlyA}

== project constants used ONLY by the second proof ==={listing env onlyB}"

end H5.Audit

#dependency_report
