import H5.Freeness

/-!
# Non-vacuity and sanity checks of the definitions

* `H5_chamber_nonempty` : `H₅` has regions, so "for every region `B`" is not vacuous.
* `coordArr_isLatticeOfRegions` : for the coordinate arrangement of `ℝⁿ` (all `n`), every
  `P(A, B)` **is** a lattice — the lattice property as defined is satisfiable, and the
  order/`IsLUB` machinery behaves as expected (joins = unions of separating sets).
* `partial0_not_mem` : `∂/∂x₀ ∉ D(H₅)` — the module of logarithmic derivations is a proper
  submodule (the definition of freeness is not trivially satisfied).
-/

open BEZ MvPolynomial

namespace Sanity

/-- `H₅` has at least one region (that of `(1,1,1,1,1)`). -/
theorem H5_chamber_nonempty : Nonempty H5.arrangement.Chamber :=
  ⟨⟨cell H5.presentation.form (H5.toR ![1, 1, 1, 1, 1]),
    H5.presentation.isChamber_iff.2 ⟨_, H5.generic_toR.2 (by decide), rfl⟩⟩⟩

/-! ### The coordinate (Boolean) arrangement -/

variable (n : ℕ)

/-- Coordinate functional `xₖ`. -/
noncomputable def coordForm (k : Fin n) : Module.Dual ℝ (Vec n) := LinearMap.proj k

lemma coordForm_apply (k : Fin n) (x : Vec n) : coordForm n k x = x k := rfl

lemma coordForm_ne (k : Fin n) : coordForm n k ≠ 0 := by
  intro h
  have := congrArg (fun f : Module.Dual ℝ (Vec n) => f (Pi.single k 1)) h
  simp [coordForm_apply] at this

/-- The coordinate arrangement `{x₀ = 0, …, x_{n-1} = 0}`. -/
noncomputable def coordArr : Arrangement n where
  hyps := Finset.univ.image fun k => LinearMap.ker (coordForm n k)
  isHyperplane H hH := by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hH
    exact ⟨coordForm n k, coordForm_ne n k, rfl⟩

noncomputable def coordPres : Presentation (coordArr n) (Fin n) where
  form := coordForm n
  form_ne := coordForm_ne n
  ker_injective k k' h := by
    by_contra hkk
    have h1 : (Pi.single k 1 : Vec n) ∈ LinearMap.ker (coordForm n k') := by
      rw [LinearMap.mem_ker, coordForm_apply, Pi.single_apply, if_neg (Ne.symm hkk)]
    simp only at h
    rw [← h, LinearMap.mem_ker, coordForm_apply] at h1
    simp at h1
  mem_hyps H := by
    simp only [coordArr, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩

/-- For the coordinate arrangement, every poset of regions is a lattice. -/
theorem coordArr_isLatticeOfRegions (B : (coordArr n).Chamber) :
    (coordArr n).IsLatticeOfRegions B := by
  classical
  have P := coordPres n
  obtain ⟨b, hb, hB⟩ := (coordPres n).isChamber_iff.1 B.2
  have hle : ∀ (R R' : (coordArr n).RegionPoset B) (r r' : Vec n),
      (∀ i, coordForm n i r ≠ 0) → (∀ i, coordForm n i r' ≠ 0) →
      R.1 = cell (coordPres n).form r → R'.1 = cell (coordPres n).form r' →
      (R ≤ R' ↔ ∀ i, b i * r i < 0 → b i * r' i < 0) := by
    intro R R' r r' hr hr' hR hR'
    change (coordArr n).sepSet B.1 R.1 ⊆ (coordArr n).sepSet B.1 R'.1 ↔ _
    rw [hB, hR, hR']
    exact (coordPres n).sepSet_subset_iff hb hr hr'
  -- a region from a generic point
  let mk : ∀ z : Vec n, (∀ i, coordForm n i z ≠ 0) → (coordArr n).RegionPoset B := fun z hz =>
    ⟨cell (coordPres n).form z, (coordPres n).isChamber_iff.2 ⟨z, hz, rfl⟩⟩
  intro R₁ R₂
  obtain ⟨r₁, hr₁, hR₁⟩ := (coordPres n).isChamber_iff.1 R₁.2
  obtain ⟨r₂, hr₂, hR₂⟩ := (coordPres n).isChamber_iff.1 R₂.2
  have hbk : ∀ k, b k ≠ 0 := hb
  -- join: flip the union of the separating sets
  set zj : Vec n := fun k => if b k * r₁ k < 0 ∨ b k * r₂ k < 0 then -b k else b k with hzj
  set zm : Vec n := fun k => if b k * r₁ k < 0 ∧ b k * r₂ k < 0 then -b k else b k with hzm
  have hzj_gen : ∀ k, coordForm n k zj ≠ 0 := by
    intro k; simp only [coordForm_apply, hzj]; split_ifs <;> simp [hbk k]
  have hzm_gen : ∀ k, coordForm n k zm ≠ 0 := by
    intro k; simp only [coordForm_apply, hzm]; split_ifs <;> simp [hbk k]
  have hsepj : ∀ k, b k * zj k < 0 ↔ (b k * r₁ k < 0 ∨ b k * r₂ k < 0) := by
    intro k
    have := mul_self_pos.2 (hbk k)
    simp only [hzj]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => by nlinarith⟩
    · exact ⟨fun h' => absurd h' (not_lt.2 this.le), fun h' => absurd h' h⟩
  have hsepm : ∀ k, b k * zm k < 0 ↔ (b k * r₁ k < 0 ∧ b k * r₂ k < 0) := by
    intro k
    have := mul_self_pos.2 (hbk k)
    simp only [hzm]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => by nlinarith⟩
    · exact ⟨fun h' => absurd h' (not_lt.2 this.le), fun h' => absurd h' h⟩
  refine ⟨⟨mk zj hzj_gen, ?_, ?_⟩, ⟨mk zm hzm_gen, ?_, ?_⟩⟩
  · rintro R hR
    rcases hR with rfl | hR
    · exact (hle _ _ r₁ zj hr₁ hzj_gen hR₁ rfl).2 fun k hk => (hsepj k).2 (Or.inl hk)
    · rw [Set.mem_singleton_iff] at hR; subst hR
      exact (hle _ _ r₂ zj hr₂ hzj_gen hR₂ rfl).2 fun k hk => (hsepj k).2 (Or.inr hk)
  · intro K hK
    obtain ⟨w, hw, hKw⟩ := (coordPres n).isChamber_iff.1 K.2
    have h1 := (hle _ _ r₁ w hr₁ hw hR₁ hKw).1 (hK (Set.mem_insert _ _))
    have h2 := (hle _ _ r₂ w hr₂ hw hR₂ hKw).1 (hK (Set.mem_insert_of_mem _ rfl))
    refine (hle _ _ zj w hzj_gen hw rfl hKw).2 fun k hk => ?_
    rcases (hsepj k).1 hk with h | h
    · exact h1 k h
    · exact h2 k h
  · rintro R hR
    rcases hR with rfl | hR
    · exact (hle _ _ zm r₁ hzm_gen hr₁ rfl hR₁).2 fun k hk => ((hsepm k).1 hk).1
    · rw [Set.mem_singleton_iff] at hR; subst hR
      exact (hle _ _ zm r₂ hzm_gen hr₂ rfl hR₂).2 fun k hk => ((hsepm k).1 hk).2
  · intro K hK
    obtain ⟨w, hw, hKw⟩ := (coordPres n).isChamber_iff.1 K.2
    have h1 := (hle _ _ w r₁ hw hr₁ hKw hR₁).1 (hK (Set.mem_insert _ _))
    have h2 := (hle _ _ w r₂ hw hr₂ hKw hR₂).1 (hK (Set.mem_insert_of_mem _ rfl))
    exact (hle _ _ w zm hw hzm_gen hKw rfl).2 fun k hk => (hsepm k).2 ⟨h1 k hk, h2 k hk⟩

/-! ### `D(H₅)` is a proper submodule -/

/-- `∂/∂x₀` is not a logarithmic derivation of `H₅`. -/
theorem partial0_not_mem :
    (mkDerivation ℝ (Pi.single 0 1) : Derivation ℝ (Poly 5) (Poly 5)) ∉
      H5.arrangement.logDerivations := by
  intro h
  have h0 := h _ ((H5.presentation.mem_hyps _).2 ⟨H5.coordIdx 0, rfl⟩) (H5.L (H5.coordIdx 0)) rfl
  have hlin : linPoly (H5.L (H5.coordIdx 0)) = X 0 := by
    rw [H5.linPoly_L]
    simp [H5.coef_coordIdx, Fin.sum_univ_five]
  rw [hlin, mkDerivation_X, Pi.single_eq_same] at h0
  have hu : IsUnit (X 0 : Poly 5) := isUnit_of_dvd_one h0
  have := (isUnit_iff_totalDegree_of_isReduced.1 hu).2
  rw [totalDegree_X] at this
  exact one_ne_zero this

end Sanity
