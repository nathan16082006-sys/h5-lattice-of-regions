import H5.ProofA.Main
import H5.ProofB.Main

/-!
# The two certifications of the negative answer to the question of Björner, Edelman and
Ziegler (1990, p. 277)

* `bez_question_negative` (`H5/ProofA/Main.lean`) — **first proof** (phase 2, preserved
  verbatim): sector certificates and seven no-join certificates derived from Astra's data,
  checked by the kernel.
* `bez_question_negative_universal` (`H5/ProofB/Main.lean`) — **second proof**: Neon's
  universal obstruction (five forms, four fixed witnesses, one linear identity).

Both have literally the same statement (checked below by `#check_same_statement`).

The two proofs are **not** independent: they share all the definitions (`H5/Defs.lean`), the
chamber/sign-cell correspondence (`H5/SignCells.lean`), the defining forms of `H₅`
(`H5/Forms.lean`), the symmetry and sector-reduction lemmas (`H5/Symmetry.lean`), the
arrangement itself (`H5/Arrangement.lean`), the freeness proof (`H5/Saito.lean`,
`H5/FreenessData.lean`, `H5/Freeness.lean`) and the non-emptiness of the set of regions
(`H5/Sanity.lean`).  They differ in the analysis of a base point of the closed sector.  The
exact list of shared and proof-specific declarations is computed in `H5/Audit.lean`.
-/

open Lean Elab Command in
/-- `#check_same_statement a b` fails unless the declarations `a` and `b` have
syntactically identical types (equality of kernel expressions, not just definitional
equality). -/
elab "#check_same_statement " a:ident b:ident : command => do
  let na ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let nb ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  let env ← getEnv
  let some ca := env.find? na | throwError "unknown constant {na}"
  let some cb := env.find? nb | throwError "unknown constant {nb}"
  unless ca.type == cb.type do
    throwError "the statements of {na} and {nb} differ"
  logInfo m!"{na} and {nb} have syntactically identical statements"

#check_same_statement bez_question_negative bez_question_negative_universal
#check_same_statement H5_counterexample H5_counterexample_universal

/-! ### Axiom report (printed at build time) -/

-- final theorems
#print axioms bez_question_negative
#print axioms bez_question_negative_universal
#print axioms H5_counterexample
#print axioms H5_counterexample_universal
-- combinatorial parts
#print axioms H5.not_isLatticeOfRegions
#print axioms H5.Universal.not_isLatticeOfRegions
#print axioms H5.Universal.sector_obstructed
#print axioms H5.Universal.hyps_invariant
#print axioms H5.Universal.exists_sorted_point
-- shared parts
#print axioms H5.isFree
#print axioms BEZ.saito_free
#print axioms BEZ.mem_logDerivations_iff_dvd_defPoly
#print axioms BEZ.Arrangement.regionPoset_le_antisymm
#print axioms Sanity.H5_chamber_nonempty
#print axioms Sanity.coordArr_isLatticeOfRegions
#print axioms Sanity.partial0_not_mem
