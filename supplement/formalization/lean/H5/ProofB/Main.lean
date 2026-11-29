import H5.ProofB.Universal
import H5.Freeness
import H5.Sanity

/-!
# Main theorem, second proof (universal obstruction)

Same statement as `bez_question_negative` (first proof, `H5/ProofA/Main.lean`); the
equality of the two statements is checked syntactically in `H5/Main.lean`.

The combinatorial part is `H5.Universal.not_isLatticeOfRegions` (`H5/ProofB/Universal.lean`).
The other three conjuncts are **shared** with the first proof: essentiality
(`H5.isEssential`), freeness (`H5.isFree`, via the general Saito criterion
`BEZ.saito_free`) and the existence of a region (`Sanity.H5_chamber_nonempty`).
-/

open BEZ

/-- **Negative answer to the question of Björner–Edelman–Ziegler (1990)**, second proof.
There is an essential central arrangement of hyperplanes in `ℝ⁵`, free in the sense of
Saito–Terao, which has regions, and such that for **no** base region `B` is the poset of
regions `P(𝒜, B)` a lattice. -/
theorem bez_question_negative_universal :
    ∃ A : Arrangement 5, A.IsEssential ∧ A.IsFree ∧ Nonempty A.Chamber ∧
      ∀ B : A.Chamber, ¬ A.IsLatticeOfRegions B :=
  ⟨H5.arrangement, H5.isEssential, H5.isFree, Sanity.H5_chamber_nonempty,
    H5.Universal.not_isLatticeOfRegions⟩

/-- The witness is the hyperpolygonal arrangement `H₅` (second proof of the last conjunct). -/
theorem H5_counterexample_universal :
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
    H5.Universal.not_isLatticeOfRegions⟩
