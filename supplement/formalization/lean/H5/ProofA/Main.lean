import H5.ProofA.Combinatorics
import H5.Freeness
import H5.Sanity

/-!
# Main theorem

Negative answer to the question asked by A. Björner, P. H. Edelman and G. M. Ziegler,
*Hyperplane arrangements with a lattice of regions*, Discrete Comput. Geom. 5 (1990),
p. 277: "The generalization of Theorem 4.6 to free arrangements [i.e. a free arrangement has
a base region `B` such that `P(𝒜, B)` is a lattice] is true for `d ≤ 3` ... However, for
large enough dimension it is probably false, too."

All notions used in the two statements below are defined in `H5/Defs.lean`
(arrangements, regions as connected components, separating hyperplanes, `S(R)`, the order of
`P(𝒜, B)`, the lattice property via `IsLUB`/`IsGLB`, `D(𝒜)` and freeness) and, for `H₅`,
in `H5/Forms.lean` (`coef`, `L`) and `H5/Arrangement.lean` (`arrangement`); `mem_hyps_iff`
gives a table-free description of the 21 hyperplanes.
-/

open BEZ

/-- **Negative answer to the question of Björner–Edelman–Ziegler (1990).**
There is an essential central arrangement of hyperplanes in `ℝ⁵`, free in the sense of
Saito–Terao, which has regions, and such that for **no** base region `B` is the poset of
regions `P(𝒜, B)` a lattice. -/
theorem bez_question_negative :
    ∃ A : Arrangement 5, A.IsEssential ∧ A.IsFree ∧ Nonempty A.Chamber ∧
      ∀ B : A.Chamber, ¬ A.IsLatticeOfRegions B :=
  ⟨H5.arrangement, H5.isEssential, H5.isFree, Sanity.H5_chamber_nonempty,
    H5.not_isLatticeOfRegions⟩

/-- The witness is the hyperpolygonal arrangement `H₅`: the 5 coordinate hyperplanes and the
16 hyperplanes `x₀ + ε₁x₁ + ε₂x₂ + ε₃x₃ + ε₄x₄ = 0`, `εᵢ = ±1` (21 hyperplanes). -/
theorem H5_counterexample :
    (∀ H, H ∈ H5.arrangement.hyps ↔
      (∃ k : Fin 5, H = LinearMap.ker (LinearMap.proj k : Vec 5 →ₗ[ℝ] ℝ)) ∨
      (∃ ε : Fin 5 → ℤ, ε 0 = 1 ∧ (∀ k, ε k = 1 ∨ ε k = -1) ∧
        H = LinearMap.ker (∑ k, (ε k : ℝ) • (LinearMap.proj k : Vec 5 →ₗ[ℝ] ℝ)))) ∧
    H5.arrangement.hyps.card = 21 ∧
    H5.arrangement.IsEssential ∧
    H5.arrangement.IsFree ∧
    Nonempty H5.arrangement.Chamber ∧
    ∀ B : H5.arrangement.Chamber, ¬ H5.arrangement.IsLatticeOfRegions B :=
  ⟨H5.mem_hyps_iff, H5.card_hyps, H5.isEssential, H5.isFree, Sanity.H5_chamber_nonempty,
    H5.not_isLatticeOfRegions⟩

/-! ### Axiom report (printed at build time) -/

#print axioms bez_question_negative
#print axioms H5_counterexample
#print axioms H5.not_isLatticeOfRegions
#print axioms H5.isFree
#print axioms BEZ.saito_free
#print axioms BEZ.mem_logDerivations_iff_dvd_defPoly
#print axioms BEZ.Arrangement.regionPoset_le_antisymm
#print axioms Sanity.coordArr_isLatticeOfRegions
#print axioms Sanity.partial0_not_mem
