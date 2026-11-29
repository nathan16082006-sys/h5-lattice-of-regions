import H5.Defs

/-!
# Chambers are sign cells

For an arrangement presented by a finite family of nonzero linear functionals `αᵢ`
(with pairwise distinct kernels exhausting `A`), we prove — without any axiom — that

* the complement is `{x | ∀ i, αᵢ x ≠ 0}`;
* the connected component of a point `x` of the complement is the open convex cell
  `{y | ∀ i, 0 < αᵢ x * αᵢ y}` (same sign vector as `x`);
* hence chambers are exactly the cells of realizable sign vectors;
* `ker αᵢ` separates the cells of `x` and `y` iff `αᵢ x * αᵢ y < 0`;
* `S(R) ⊆ S(R')` iff every index separating `B` from `R` separates `B` from `R'`.

As a consequence, the relation `R₁ ≤ R₂ ↔ S(R₁) ⊆ S(R₂)` is antisymmetric for *every*
arrangement, so that `P(A,B)` is a genuine partial order.
-/

open MvPolynomial

namespace BEZ

variable {n : ℕ}

/-- Two linear functionals with the same kernel are proportional. -/
lemma dual_eq_smul_of_ker_eq {f g : Module.Dual ℝ (Vec n)} (hg : g ≠ 0)
    (h : LinearMap.ker f = LinearMap.ker g) : ∃ c : ℝ, f = c • g := by
  obtain ⟨v, hv⟩ : ∃ v, g v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hg (LinearMap.ext hcon)
  refine ⟨f v / g v, LinearMap.ext fun x => ?_⟩
  have hmem : x - (g x / g v) • v ∈ LinearMap.ker g := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  rw [← h, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul] at hmem
  rw [LinearMap.smul_apply, smul_eq_mul, show f x = g x / g v * f v by linarith]
  ring

/-- The open cell of the points having, for every functional, the same sign as `x`. -/
def cell {ι : Type*} (α : ι → Module.Dual ℝ (Vec n)) (x : Vec n) : Set (Vec n) :=
  {y | ∀ i, 0 < α i x * α i y}

section cells

variable {ι : Type*} (α : ι → Module.Dual ℝ (Vec n))

lemma convex_cell (x : Vec n) : Convex ℝ (cell α x) := by
  rw [convex_iff_forall_pos]
  intro y hy z hz a b ha hb _ i
  have h1 := hy i
  have h2 := hz i
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have : α i x * (a * α i y + b * α i z) = a * (α i x * α i y) + b * (α i x * α i z) := by ring
  rw [this]
  positivity

lemma self_mem_cell {x : Vec n} (hx : ∀ i, α i x ≠ 0) : x ∈ cell α x :=
  fun i => mul_self_pos.2 (hx i)

lemma cell_subset {x : Vec n} : cell α x ⊆ {y | ∀ i, α i y ≠ 0} := by
  intro y hy i h0
  have := hy i
  rw [h0, mul_zero] at this
  exact lt_irrefl _ this

/-- The connected component of `x` in the complement is the sign cell of `x`. -/
theorem connectedComponentIn_eq_cell {x : Vec n} (hx : ∀ i, α i x ≠ 0) :
    connectedComponentIn {y | ∀ i, α i y ≠ 0} x = cell α x := by
  set U : Set (Vec n) := {y | ∀ i, α i y ≠ 0} with hU
  apply Set.Subset.antisymm
  · intro y hy i
    by_contra hneg
    push Not at hneg
    have hpc : IsPreconnected (connectedComponentIn U x) := isPreconnected_connectedComponentIn
    have hxmem : x ∈ connectedComponentIn U x := mem_connectedComponentIn (show x ∈ U from hx)
    have hcont : ContinuousOn (α i) (connectedComponentIn U x) :=
      (LinearMap.continuous_of_finiteDimensional (α i)).continuousOn
    have hsub : connectedComponentIn U x ⊆ U := connectedComponentIn_subset U x
    rcases lt_or_gt_of_ne (hx i) with h | h
    · have hy0 : 0 ≤ α i y := by nlinarith
      obtain ⟨z, hz, hz0⟩ := hpc.intermediate_value hxmem hy hcont ⟨h.le, hy0⟩
      exact hsub hz i hz0
    · have hy0 : α i y ≤ 0 := by nlinarith
      obtain ⟨z, hz, hz0⟩ := hpc.intermediate_value hy hxmem hcont ⟨hy0, h.le⟩
      exact hsub hz i hz0
  · exact (convex_cell α x).isPreconnected.subset_connectedComponentIn
      (self_mem_cell α hx) (cell_subset α)

lemma cell_eq_cell_iff {x y : Vec n} (hx : ∀ i, α i x ≠ 0) (hy : ∀ i, α i y ≠ 0) :
    cell α x = cell α y ↔ ∀ i, 0 < α i x * α i y := by
  constructor
  · intro h i
    have : y ∈ cell α x := h ▸ self_mem_cell α hy
    exact this i
  · intro h
    ext z
    simp only [cell, Set.mem_ofPred_eq]
    constructor
    · intro hz i
      have h1 := h i
      have h2 := hz i
      have : 0 < (α i x * α i x) * (α i y * α i z) := by nlinarith
      have hxx : 0 < α i x * α i x := mul_self_pos.2 (hx i)
      exact pos_of_mul_pos_right this hxx.le
    · intro hz i
      have h1 := h i
      have h2 := hz i
      have : 0 < (α i y * α i y) * (α i x * α i z) := by nlinarith
      have hyy : 0 < α i y * α i y := mul_self_pos.2 (hy i)
      exact pos_of_mul_pos_right this hyy.le

end cells

/-- Elementary sign lemma. -/
lemma pos_mul_of_neg_iff {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a * b < 0 ↔ a * c < 0) : 0 < b * c := by
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb <;>
    rcases lt_or_gt_of_ne hc with hc | hc
  · exact mul_pos_of_neg_of_neg hb hc
  · exfalso; have := h.2 (mul_neg_of_neg_of_pos ha hc); nlinarith
  · exfalso; have := h.1 (mul_neg_of_neg_of_pos ha hb); nlinarith
  · exact mul_pos hb hc
  · exact mul_pos_of_neg_of_neg hb hc
  · exfalso; have := h.1 (mul_neg_of_pos_of_neg ha hb); nlinarith
  · exfalso; have := h.2 (mul_neg_of_pos_of_neg ha hc); nlinarith
  · exact mul_pos hb hc

/-- A presentation of an arrangement by a family of nonzero linear functionals, with
pairwise distinct kernels, whose kernels are exactly the hyperplanes of `A`. -/
structure Presentation (A : Arrangement n) (ι : Type*) where
  /-- defining functionals -/
  form : ι → Module.Dual ℝ (Vec n)
  form_ne : ∀ i, form i ≠ 0
  ker_injective : Function.Injective fun i => LinearMap.ker (form i)
  mem_hyps : ∀ H, H ∈ A.hyps ↔ ∃ i, H = LinearMap.ker (form i)

/-- Every arrangement has a presentation (indexed by its own hyperplanes). -/
noncomputable def Arrangement.canonicalPresentation (A : Arrangement n) :
    Presentation A {H // H ∈ A.hyps} where
  form H := Classical.choose (A.isHyperplane H.1 H.2)
  form_ne H := (Classical.choose_spec (A.isHyperplane H.1 H.2)).1
  ker_injective H H' h := by
    apply Subtype.ext
    have e1 := (Classical.choose_spec (A.isHyperplane H.1 H.2)).2
    have e2 := (Classical.choose_spec (A.isHyperplane H'.1 H'.2)).2
    simp only at h
    rw [e1, e2]
    exact h
  mem_hyps H := by
    constructor
    · intro h
      exact ⟨⟨H, h⟩, (Classical.choose_spec (A.isHyperplane H h)).2⟩
    · rintro ⟨i, hi⟩
      have e := (Classical.choose_spec (A.isHyperplane i.1 i.2)).2
      rw [hi, ← e]
      exact i.2

namespace Presentation

variable {A : Arrangement n} {ι : Type*} (P : Presentation A ι)

lemma mem_complement_iff {x : Vec n} : x ∈ A.complement ↔ ∀ i, P.form i x ≠ 0 := by
  constructor
  · intro hx i h0
    exact hx _ ((P.mem_hyps _).2 ⟨i, rfl⟩) (LinearMap.mem_ker.2 h0)
  · intro hx H hH hxH
    obtain ⟨i, rfl⟩ := (P.mem_hyps H).1 hH
    exact hx i (LinearMap.mem_ker.1 hxH)

lemma complement_eq : A.complement = {x | ∀ i, P.form i x ≠ 0} := by
  ext x
  exact P.mem_complement_iff

/-- Chambers are exactly the sign cells of points of the complement. -/
theorem isChamber_iff {C : Set (Vec n)} :
    A.IsChamber C ↔ ∃ x, (∀ i, P.form i x ≠ 0) ∧ C = cell P.form x := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := P.mem_complement_iff.1 hx
    refine ⟨x, hx', ?_⟩
    rw [P.complement_eq]
    exact connectedComponentIn_eq_cell P.form hx'
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, P.mem_complement_iff.2 hx, ?_⟩
    rw [P.complement_eq]
    exact (connectedComponentIn_eq_cell P.form hx).symm

/-- `ker αᵢ` separates the cells of `x` and `y` iff `αᵢ` changes sign between them. -/
theorem separates_cell_iff {x y : Vec n} (hx : ∀ i, P.form i x ≠ 0)
    (hy : ∀ i, P.form i y ≠ 0) (i : ι) :
    Separates (LinearMap.ker (P.form i)) (cell P.form x) (cell P.form y) ↔
      P.form i x * P.form i y < 0 := by
  constructor
  · rintro ⟨f, hker, hneg, hpos⟩
    obtain ⟨c, rfl⟩ := dual_eq_smul_of_ker_eq (P.form_ne i) hker.symm
    have h1 := hneg x (self_mem_cell P.form hx)
    have h2 := hpos y (self_mem_cell P.form hy)
    rw [LinearMap.smul_apply, smul_eq_mul] at h1 h2
    have h3 : (c * P.form i x) * (c * P.form i y) < 0 := mul_neg_of_neg_of_pos h1 h2
    by_contra hcon
    push Not at hcon
    nlinarith [sq_nonneg c]
  · intro h
    rcases lt_or_gt_of_ne (hx i) with hxi | hxi
    · refine ⟨P.form i, rfl, fun x' hx' => ?_, fun y' hy' => ?_⟩
      · have := hx' i
        nlinarith
      · have hyi : 0 < P.form i y := by nlinarith
        have := hy' i
        nlinarith
    · refine ⟨-P.form i, (LinearMap.ker_neg _).symm, fun x' hx' => ?_, fun y' hy' => ?_⟩
      · have := hx' i
        rw [LinearMap.neg_apply]
        nlinarith
      · have hyi : P.form i y < 0 := by nlinarith
        have := hy' i
        rw [LinearMap.neg_apply]
        nlinarith

theorem mem_sepSet_iff {b r : Vec n} (hb : ∀ i, P.form i b ≠ 0) (hr : ∀ i, P.form i r ≠ 0)
    (H : Submodule ℝ (Vec n)) :
    H ∈ A.sepSet (cell P.form b) (cell P.form r) ↔
      ∃ i, H = LinearMap.ker (P.form i) ∧ P.form i r * P.form i b < 0 := by
  constructor
  · rintro ⟨hH, hsep⟩
    obtain ⟨i, rfl⟩ := (P.mem_hyps H).1 hH
    exact ⟨i, rfl, (P.separates_cell_iff hr hb i).1 hsep⟩
  · rintro ⟨i, rfl, h⟩
    exact ⟨(P.mem_hyps _).2 ⟨i, rfl⟩, (P.separates_cell_iff hr hb i).2 h⟩

/-- The order of the poset of regions, in terms of sign changes. -/
theorem sepSet_subset_iff {b r r' : Vec n} (hb : ∀ i, P.form i b ≠ 0)
    (hr : ∀ i, P.form i r ≠ 0) (hr' : ∀ i, P.form i r' ≠ 0) :
    A.sepSet (cell P.form b) (cell P.form r) ⊆ A.sepSet (cell P.form b) (cell P.form r') ↔
      ∀ i, P.form i b * P.form i r < 0 → P.form i b * P.form i r' < 0 := by
  constructor
  · intro h i hi
    have hmem : LinearMap.ker (P.form i) ∈ A.sepSet (cell P.form b) (cell P.form r) :=
      (P.mem_sepSet_iff hb hr _).2 ⟨i, rfl, by linarith [mul_comm (P.form i b) (P.form i r)]⟩
    obtain ⟨j, hj, hj'⟩ := (P.mem_sepSet_iff hb hr' _).1 (h hmem)
    have : i = j := P.ker_injective hj
    subst this
    linarith [mul_comm (P.form i b) (P.form i r')]
  · intro h H hH
    obtain ⟨i, rfl, hi⟩ := (P.mem_sepSet_iff hb hr _).1 hH
    refine (P.mem_sepSet_iff hb hr' _).2 ⟨i, rfl, ?_⟩
    have := h i (by linarith [mul_comm (P.form i b) (P.form i r)])
    linarith [mul_comm (P.form i b) (P.form i r')]

end Presentation

namespace Arrangement

variable (A : Arrangement n)

/-- The relation `S(R₁) ⊆ S(R₂)` is antisymmetric on regions: `P(A,B)` is a partial order
(BEZ p. 266).  Proved for every arrangement. -/
theorem regionPoset_le_antisymm (B : A.Chamber) (R₁ R₂ : A.RegionPoset B)
    (h₁ : R₁ ≤ R₂) (h₂ : R₂ ≤ R₁) : R₁ = R₂ := by
  classical
  let P := A.canonicalPresentation
  obtain ⟨b, hb, hB⟩ := P.isChamber_iff.1 B.2
  obtain ⟨r₁, hr₁, hR₁⟩ := P.isChamber_iff.1 R₁.2
  obtain ⟨r₂, hr₂, hR₂⟩ := P.isChamber_iff.1 R₂.2
  change A.sepSet B.1 R₁.1 ⊆ A.sepSet B.1 R₂.1 at h₁
  change A.sepSet B.1 R₂.1 ⊆ A.sepSet B.1 R₁.1 at h₂
  rw [hB, hR₁, hR₂] at h₁ h₂
  rw [P.sepSet_subset_iff hb hr₁ hr₂] at h₁
  rw [P.sepSet_subset_iff hb hr₂ hr₁] at h₂
  apply Subtype.ext
  change R₁.1 = R₂.1
  rw [hR₁, hR₂, cell_eq_cell_iff P.form hr₁ hr₂]
  intro i
  exact pos_mul_of_neg_iff (hb i) (hr₁ i) (hr₂ i) ⟨h₁ i, h₂ i⟩

instance (B : A.Chamber) : PartialOrder (A.RegionPoset B) where
  le_antisymm := A.regionPoset_le_antisymm B

end Arrangement

end BEZ
