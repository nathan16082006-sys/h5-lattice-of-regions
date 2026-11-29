import H5.ProofA.Certificates
import H5.Arrangement

/-!
# First proof: every base region of `H₅` has a pair of regions without join

(Extracted verbatim from phase-2 `H5/Combinatorics.lean` and, for the last theorem,
phase-2 `H5/Arrangement.lean`.)

1. The certificate data are checked by the **kernel** (`decide +kernel`, no
   `native_decide`, no extra axiom).
2. Every generic point is mapped by a signed permutation (`H5.Symmetry`) into the closed
   sector `0 < y₀ ≤ ⋯ ≤ y₄`, where its sign vector is that of one of the seven base
   points (`sector_sound`), each of which carries a no-join certificate.
3. `not_isLatticeOfRegions` : for **every** region `B`, `P(H₅, B)` is not a lattice.
-/

open BEZ

namespace H5

/-- Kernel check of the seven no-join certificates. -/
theorem noJoinCerts_valid : ∀ c ∈ noJoinCerts, c.Valid := by decide +kernel

/-- Kernel check of the 57 sector infeasibility certificates, of the seven base points and
of the coverage of the 64 sign patterns. -/
theorem sector_valid : SectorValid vary sectorCerts (noJoinCerts.map NoJoinCert.b) := by
  decide +kernel

/-- **Combinatorial core.**  For every generic base point `b` of `H₅`, two regions have
two common upper bounds and no region in between: no join exists. -/
theorem obstructed_of_generic {b : Vec 5} (hb : Generic b) : Obstructed b := by
  obtain ⟨σ, ε, hε, hs⟩ := exists_sp_sorted hb
  have hy : Generic (sp σ ε b) := generic_of_symm (isSymm_sp σ hε) hb
  obtain ⟨b0, hb0, hsign⟩ := sector_sound sector_valid hy hs
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb0
  have hobs : Obstructed (toR c.b) := NoJoinCert.obstructed (noJoinCerts_valid c hc)
  exact obstructed_of_symm (isSymm_sp σ hε) (isSymm_sp σ.symm (isSign_comp hε σ))
    (sp_sp_inv σ hε) (sp_inv_sp σ hε) (obstructed_congr hsign hobs)


/-- **Main combinatorial theorem.**  For every region `B` of `H₅`, the poset of regions
`P(H₅, B)` is not a lattice (two regions have no least upper bound). -/
theorem not_isLatticeOfRegions (B : arrangement.Chamber) :
    ¬ arrangement.IsLatticeOfRegions B := by
  intro hlat
  obtain ⟨b, hb, hB⟩ := presentation.isChamber_iff.1 B.2
  obtain ⟨p, q, u, v, hp, hq, hu, hv, h1, h2, h3, h4, hz⟩ := obstructed_of_generic hb
  let ch : ∀ x : Vec 5, Generic x → arrangement.RegionPoset B := fun x hx =>
    ⟨cell presentation.form x, presentation.isChamber_iff.2 ⟨x, hx, rfl⟩⟩
  have hle : ∀ x y (hx : Generic x) (hy : Generic y), ch x hx ≤ ch y hy ↔ LeB b x y := by
    intro x y hx hy
    change arrangement.sepSet B.1 (cell presentation.form x) ⊆
      arrangement.sepSet B.1 (cell presentation.form y) ↔ _
    rw [hB]
    exact presentation.sepSet_subset_iff hb hx hy
  obtain ⟨J, hJlub⟩ := (hlat (ch p hp) (ch q hq)).1
  obtain ⟨z, hzg, hJ⟩ := presentation.isChamber_iff.1 J.2
  have hJeq : J = ch z hzg := Subtype.ext hJ
  subst hJeq
  have hU : ∀ w (hw : Generic w), LeB b p w → LeB b q w →
      ch w hw ∈ upperBounds {ch p hp, ch q hq} := by
    intro w hw hpw hqw r hr
    rcases hr with rfl | hr
    · exact (hle p w hp hw).2 hpw
    · rw [Set.mem_singleton_iff] at hr
      subst hr
      exact (hle q w hq hw).2 hqw
  exact hz z hzg ((hle p z hp hzg).1 (hJlub.1 (by simp)))
    ((hle q z hq hzg).1 (hJlub.1 (by simp)))
    ((hle z u hzg hu).1 (hJlub.2 (hU u hu h1 h2)))
    ((hle z v hzg hv).1 (hJlub.2 (hU v hv h3 h4)))

end H5
