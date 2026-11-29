import H5.Arrangement

/-!
# Second proof: a universal obstruction (after the argument of Gemini 4 Neon)

The same four regions witness the failure of the lattice property for **every** base
region, once a signed permutation of coordinates has brought the base into the closed
sector `0 < y₀ ≤ y₁ ≤ y₂ ≤ y₃ ≤ y₄`.

Coordinates: our `y₀, …, y₄` are Neon's `x₁, …, x₅`.

1. *Five forms of `H₅`* (`alpha`): `α₀ = y₄`, `α₁ = y₄ + (y₁ - y₀) + (y₃ - y₂)`,
   `α₂ = y₄ + (y₁ - y₀) - (y₃ - y₂)`, `α₃ = y₄ - (y₁ - y₀) + (y₃ - y₂)`,
   `α₄ = y₄ - (y₁ - y₀) - (y₃ - y₂)`.  Their kernels belong to `H₅` (`ker_alpha_mem`);
   they are exactly the hyperplanes of `H₅` containing the rank-3 flat
   `X = {y₀ = y₁, y₂ = y₃, y₄ = 0}` (`localisation`, not needed by the proof), and
   `α₁ + α₄ = α₂ + α₃` (`alpha_identity`).
2. *Positivity*: the five forms are positive on the closed sector (`alpha_pos`).
3. *Witnesses* `p = (11, 9, 31, 29, 1)`, `q = (9, 11, 29, 31, 1)`, `u = (9, 11, 31, 29, -1)`,
   `v = (11, 9, 29, 31, -1)`: they lie on no hyperplane (`witnesses_generic`), they have the
   same sign on each of the 16 other hyperplanes (`same_sign_off_X`), and for **every**
   base point `b` of the closed sector, `R(p), R(q) ≤ R(u), R(v)` (`le_pu`, …).
4. *No join*: a region `R(z)` with `R(p), R(q) ≤ R(z) ≤ R(u), R(v)` would satisfy
   `α₁(z) < 0`, `α₄(z) < 0`, `α₂(z) > 0`, `α₃(z) > 0`, contradicting the identity
   (`sector_obstructed`).
5. *Reduction*: symmetries (`H5.Symmetry`) transport this to every generic base point
   (`obstructed_of_generic`) and the chamber/sign-cell correspondence (`H5.SignCells`) to
   every region (`not_isLatticeOfRegions`).

Nothing of the first proof is used: no certificate data, no sector certificates, no
chamber enumeration, no orbit decomposition.  The only finite computations are `decide`
checks on the four hand-written integer witnesses (21 forms each) and on the 5 × 5
coefficient table of the `αₖ`.
-/

open BEZ

namespace H5.Universal

/-! ### 1. The five forms -/

/-- Integer coefficient vectors of Neon's forms `α₀, …, α₄`. -/
def alphaCoef : Fin 5 → Fin 5 → ℤ :=
  ![![0, 0, 0, 0, 1], ![-1, 1, -1, 1, 1], ![-1, 1, 1, -1, 1], ![1, -1, -1, 1, 1],
    ![1, -1, 1, -1, 1]]

/-- The linear form `y ↦ ∑ₖ cₖ yₖ` of an integer vector `c`. -/
noncomputable def formOf (c : Fin 5 → ℤ) : Module.Dual ℝ (Vec 5) where
  toFun y := dotR c y
  map_add' y z := by simp only [dotR, Pi.add_apply]; ring
  map_smul' a y := by simp only [dotR, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] lemma formOf_apply (c : Fin 5 → ℤ) (y : Vec 5) : formOf c y = dotR c y := rfl

/-- Neon's five forms `α₀, …, α₄`. -/
noncomputable def alpha (k : Fin 5) : Module.Dual ℝ (Vec 5) := formOf (alphaCoef k)

/-- Explicit formulas: exactly Neon's definitions, with `xᵢ₊₁ = yᵢ`. -/
theorem alpha_apply (y : Vec 5) :
    alpha 0 y = y 4 ∧
    alpha 1 y = y 4 + (y 1 - y 0) + (y 3 - y 2) ∧
    alpha 2 y = y 4 + (y 1 - y 0) - (y 3 - y 2) ∧
    alpha 3 y = y 4 - (y 1 - y 0) + (y 3 - y 2) ∧
    alpha 4 y = y 4 - (y 1 - y 0) - (y 3 - y 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [alpha, alphaCoef, dotR] <;> ring

/-- **The linear identity** `α₁ + α₄ = α₂ + α₃` (both sides equal `2 y₄`). -/
theorem alpha_identity (y : Vec 5) : alpha 1 y + alpha 4 y = alpha 2 y + alpha 3 y := by
  obtain ⟨-, h1, h2, h3, h4⟩ := alpha_apply y
  rw [h1, h2, h3, h4]
  ring

/-- Index, in the table `coef` of `H₅`, of the defining form proportional to `αₖ` … -/
def idx : Fin 5 → Fin 21 := ![20, 11, 13, 12, 10]

/-- … and the proportionality sign: `αₖ = sgn k • L (idx k)`. -/
def sgn : Fin 5 → ℤ := ![1, -1, -1, 1, 1]

lemma alphaCoef_eq : ∀ k m, alphaCoef k m = sgn k * coef (idx k) m := by decide

lemma sgn_mul_self (k : Fin 5) : (sgn k : ℝ) * sgn k = 1 := by
  have h : ∀ k, sgn k * sgn k = 1 := by decide
  exact_mod_cast h k

lemma sgn_ne_zero (k : Fin 5) : (sgn k : ℝ) ≠ 0 := by
  intro h
  have := sgn_mul_self k
  rw [h, zero_mul] at this
  exact zero_ne_one this

theorem alpha_eq_smul (k : Fin 5) : alpha k = (sgn k : ℝ) • L (idx k) := by
  refine LinearMap.ext fun y => ?_
  simp only [alpha, formOf_apply, LinearMap.smul_apply, smul_eq_mul, L_apply, dotR,
    alphaCoef_eq]
  push_cast
  ring

/-- **Membership**: the kernels of the five forms are hyperplanes of `H₅`. -/
theorem ker_alpha_mem (k : Fin 5) : LinearMap.ker (alpha k) ∈ arrangement.hyps := by
  rw [alpha_eq_smul, LinearMap.ker_smul _ _ (sgn_ne_zero k)]
  exact (presentation.mem_hyps _).2 ⟨idx k, rfl⟩

/-- The hyperplanes of `H₅` containing `X = span{e₀ + e₁, e₂ + e₃}` are exactly the five
`ker αₖ` (Neon's localisation; descriptive, not used below). -/
theorem localisation : ∀ i : Fin 21,
    (dotZ (coef i) ![1, 1, 0, 0, 0] = 0 ∧ dotZ (coef i) ![0, 0, 1, 1, 0] = 0) ↔
      ∃ k, idx k = i := by
  decide

/-! ### 2. Positivity on the closed sector -/

/-- **Positivity**: on the closed sector `0 < y₀ ≤ y₁ ≤ y₂ ≤ y₃ ≤ y₄`, the five forms are
positive (each is `≥ y₀` by an elementary rearrangement). -/
theorem alpha_pos {y : Vec 5} (hy : SortedPos y) (k : Fin 5) : 0 < alpha k y := by
  obtain ⟨y0, y01, y12, y23, y34⟩ := hy
  obtain ⟨h0, h1, h2, h3, h4⟩ := alpha_apply y
  fin_cases k
  · show 0 < alpha 0 y
    rw [h0]; linarith
  · show 0 < alpha 1 y
    rw [h1]; linarith
  · show 0 < alpha 2 y
    rw [h2]; linarith
  · show 0 < alpha 3 y
    rw [h3]; linarith
  · show 0 < alpha 4 y
    rw [h4]; linarith

lemma alpha_mul_alpha (k : Fin 5) (x y : Vec 5) :
    alpha k x * alpha k y = L (idx k) x * L (idx k) y := by
  rw [alpha_eq_smul]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [show (sgn k : ℝ) * L (idx k) x * ((sgn k : ℝ) * L (idx k) y) =
      ((sgn k : ℝ) * sgn k) * (L (idx k) x * L (idx k) y) by ring, sgn_mul_self, one_mul]

/-- For a base point of the closed sector, `ker αₖ` separates it from `x` iff `αₖ(x) < 0`. -/
theorem sepI_local {b : Vec 5} (hb : SortedPos b) (k : Fin 5) (x : Vec 5) :
    SepI b x (idx k) ↔ alpha k x < 0 := by
  unfold SepI
  rw [← alpha_mul_alpha]
  have hpos := alpha_pos hb k
  exact ⟨fun h => neg_of_mul_neg_right h hpos.le, fun h => mul_neg_of_pos_of_neg hpos h⟩

lemma alpha_ne_zero {z : Vec 5} (hz : Generic z) (k : Fin 5) : alpha k z ≠ 0 := by
  rw [alpha_eq_smul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_ne_zero (sgn_ne_zero k) (hz _)

/-! ### 3. The four witnesses -/

/-- Neon's witnesses `p = (11, 9, 31, 29, 1)`, `q`, `u`, `v` (integer points). -/
def wp : Fin 5 → ℤ := ![11, 9, 31, 29, 1]
def wq : Fin 5 → ℤ := ![9, 11, 29, 31, 1]
def wu : Fin 5 → ℤ := ![9, 11, 31, 29, -1]
def wv : Fin 5 → ℤ := ![11, 9, 29, 31, -1]

/-- **Validity**: the witnesses lie on none of the 21 hyperplanes. -/
theorem witnesses_generic : GenericZ wp ∧ GenericZ wq ∧ GenericZ wu ∧ GenericZ wv := by
  decide

/-- The values of `α₀, …, α₄` at the witnesses (Neon's table). -/
theorem alpha_table :
    (fun k => dotZ (alphaCoef k) wp) = ![1, -3, 1, 1, 5] ∧
    (fun k => dotZ (alphaCoef k) wq) = ![1, 5, 1, 1, -3] ∧
    (fun k => dotZ (alphaCoef k) wu) = ![-1, -1, 3, -5, -1] ∧
    (fun k => dotZ (alphaCoef k) wv) = ![-1, -1, -5, 3, -1] := by
  decide

lemma alpha_toR (k : Fin 5) (w : Fin 5 → ℤ) : alpha k (toR w) = (dotZ (alphaCoef k) w : ℝ) := by
  simp only [alpha, formOf_apply, dotR_toR]

/-- `x` and `y` have the same sign on every hyperplane of `H₅` other than the five `ker αₖ`. -/
def SameSignOffX (x y : Fin 5 → ℤ) : Prop :=
  ∀ i : Fin 21, (∃ k, idx k = i) ∨ 0 < dotZ (coef i) x * dotZ (coef i) y

instance (x y : Fin 5 → ℤ) : Decidable (SameSignOffX x y) := by
  unfold SameSignOffX; infer_instance

/-- **Identity of signs** of the four witnesses on the 16 other hyperplanes. -/
theorem same_sign_off_X :
    SameSignOffX wp wq ∧ SameSignOffX wp wu ∧ SameSignOffX wp wv ∧
      SameSignOffX wq wu ∧ SameSignOffX wq wv ∧ SameSignOffX wu wv := by
  decide

lemma neg_of_neg_of_same_sign {a x y : ℝ} (h1 : a * x < 0) (h2 : 0 < x * y) : a * y < 0 := by
  have hx : x ≠ 0 := by rintro rfl; simp at h2
  have hxx : 0 < x * x := mul_self_pos.2 hx
  by_contra h
  push Not at h
  have h3 := mul_nonneg h hxx.le
  have h4 := mul_neg_of_neg_of_pos h1 h2
  linarith [show a * x * (x * y) = a * y * (x * x) by ring]

/-- Order relations between witness regions, for any base point of the closed sector: they
only depend on the signs on the five `ker αₖ`, where the base is positive. -/
theorem leB_witness {b : Vec 5} (hb : SortedPos b) {x y : Fin 5 → ℤ} (hoff : SameSignOffX x y)
    (hloc : ∀ k, dotZ (alphaCoef k) x < 0 → dotZ (alphaCoef k) y < 0) :
    LeB b (toR x) (toR y) := by
  intro i hi
  rcases hoff i with ⟨k, rfl⟩ | hpos
  · rw [sepI_local hb, alpha_toR] at hi ⊢
    have := hloc k (by exact_mod_cast hi)
    exact_mod_cast this
  · unfold SepI at hi ⊢
    rw [L_apply, L_apply, dotR_toR] at hi
    rw [L_apply, L_apply, dotR_toR]
    exact neg_of_neg_of_same_sign hi (by exact_mod_cast hpos)

/-- **Order relations**: `R(p), R(q) ≤ R(u)` and `R(p), R(q) ≤ R(v)` in `P(H₅, R(b))`, for
every base point `b` of the closed sector. -/
theorem le_pu {b : Vec 5} (hb : SortedPos b) : LeB b (toR wp) (toR wu) :=
  leB_witness hb same_sign_off_X.2.1 (by decide)

theorem le_qu {b : Vec 5} (hb : SortedPos b) : LeB b (toR wq) (toR wu) :=
  leB_witness hb same_sign_off_X.2.2.2.1 (by decide)

theorem le_pv {b : Vec 5} (hb : SortedPos b) : LeB b (toR wp) (toR wv) :=
  leB_witness hb same_sign_off_X.2.2.1 (by decide)

theorem le_qv {b : Vec 5} (hb : SortedPos b) : LeB b (toR wq) (toR wv) :=
  leB_witness hb same_sign_off_X.2.2.2.2.1 (by decide)

/-! ### 4. No join -/

/-- **Impossibility of a join** (point level): for every base point `b` of the closed sector,
`R(p)` and `R(q)` have the two common upper bounds `R(u)`, `R(v)` and no region lies between
`{R(p), R(q)}` and `{R(u), R(v)}`. -/
theorem sector_obstructed {b : Vec 5} (hb : SortedPos b) : Obstructed b := by
  obtain ⟨gp, gq, gu, gv⟩ := witnesses_generic
  refine ⟨toR wp, toR wq, toR wu, toR wv, generic_toR.2 gp, generic_toR.2 gq,
    generic_toR.2 gu, generic_toR.2 gv, le_pu hb, le_qu hb, le_pv hb, le_qv hb, ?_⟩
  intro z hz hpz hqz hzu hzv
  -- `ker α₁` separates `b` from `p`, hence from `z`
  have h1 : alpha 1 z < 0 := by
    refine (sepI_local hb 1 z).1 (hpz _ ((sepI_local hb 1 _).2 ?_))
    rw [alpha_toR]
    exact_mod_cast (by decide : dotZ (alphaCoef 1) wp < 0)
  -- `ker α₄` separates `b` from `q`, hence from `z`
  have h4 : alpha 4 z < 0 := by
    refine (sepI_local hb 4 z).1 (hqz _ ((sepI_local hb 4 _).2 ?_))
    rw [alpha_toR]
    exact_mod_cast (by decide : dotZ (alphaCoef 4) wq < 0)
  -- `ker α₂` does not separate `b` from `u`, hence not from `z`
  have h2 : 0 < alpha 2 z := by
    have hu2 : ¬ alpha 2 (toR wu) < 0 := by
      rw [alpha_toR]
      exact_mod_cast (by decide : ¬ dotZ (alphaCoef 2) wu < 0)
    have hn : ¬ alpha 2 z < 0 := fun h =>
      hu2 ((sepI_local hb 2 _).1 (hzu _ ((sepI_local hb 2 z).2 h)))
    exact lt_of_le_of_ne (not_lt.1 hn) (alpha_ne_zero hz 2).symm
  -- `ker α₃` does not separate `b` from `v`, hence not from `z`
  have h3 : 0 < alpha 3 z := by
    have hv3 : ¬ alpha 3 (toR wv) < 0 := by
      rw [alpha_toR]
      exact_mod_cast (by decide : ¬ dotZ (alphaCoef 3) wv < 0)
    have hn : ¬ alpha 3 z < 0 := fun h =>
      hv3 ((sepI_local hb 3 _).1 (hzv _ ((sepI_local hb 3 z).2 h)))
    exact lt_of_le_of_ne (not_lt.1 hn) (alpha_ne_zero hz 3).symm
  -- `α₁(z) + α₄(z) < 0 < α₂(z) + α₃(z)`, but the two sides are equal
  linarith [alpha_identity z]

/-! ### 5. Reduction to the sector and to chambers -/

/-- **Reduction to the closed sector**: every generic point is obstructed. -/
theorem obstructed_of_generic {b : Vec 5} (hb : Generic b) : Obstructed b := by
  obtain ⟨σ, ε, hε, hs⟩ := exists_sp_sorted hb
  exact obstructed_of_symm (isSymm_sp σ hε) (isSymm_sp σ.symm (isSign_comp hε σ))
    (sp_sp_inv σ hε) (sp_inv_sp σ hε) (sector_obstructed hs)

/-- From point-level obstructions to the official statement about connected components,
separating hyperplanes and `IsLUB`.  (Same argument as the last theorem of the first proof,
`H5.not_isLatticeOfRegions`, stated for an arbitrary family of obstructions.) -/
theorem not_isLatticeOfRegions_of_obstructed (hobs : ∀ b, Generic b → Obstructed b)
    (B : arrangement.Chamber) : ¬ arrangement.IsLatticeOfRegions B := by
  intro hlat
  obtain ⟨b, hb, hB⟩ := presentation.isChamber_iff.1 B.2
  obtain ⟨p, q, u, v, hp, hq, hu, hv, h1, h2, h3, h4, hz⟩ := hobs b hb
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

/-- **Main combinatorial theorem, second proof.**  For every region `B` of `H₅`, the poset
of regions `P(H₅, B)` is not a lattice. -/
theorem not_isLatticeOfRegions (B : arrangement.Chamber) :
    ¬ arrangement.IsLatticeOfRegions B :=
  not_isLatticeOfRegions_of_obstructed (fun _ hb => obstructed_of_generic hb) B

/-! ### Complements: the two reduction steps at the level of the arrangement

They restate, in terms of `arrangement.hyps` and of chambers, what the proof above uses at
the level of defining forms and points.  They are not needed by the main theorem. -/

/-- A signed permutation of coordinates `(sp σ ε y)ₖ = εₖ y_{σ k}` as a linear map. -/
noncomputable def spLin (σ : Equiv.Perm (Fin 5)) (ε : Fin 5 → ℤ) : Vec 5 →ₗ[ℝ] Vec 5 where
  toFun := sp σ ε
  map_add' x y := by ext k; simp only [sp, Pi.add_apply]; ring
  map_smul' a x := by ext k; simp only [sp, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma comap_spLin_mem (σ : Equiv.Perm (Fin 5)) {ε : Fin 5 → ℤ} (hε : IsSign ε)
    {H : Submodule ℝ (Vec 5)} (hH : H ∈ arrangement.hyps) :
    H.comap (spLin σ ε) ∈ arrangement.hyps := by
  obtain ⟨i, rfl⟩ := (presentation.mem_hyps H).1 hH
  obtain ⟨j, c, hc, hj⟩ := isSymm_sp σ hε i
  have hcomp : (presentation.form i).comp (spLin σ ε) = c • L j :=
    LinearMap.ext fun y => by
      rw [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
      exact hj y
  rw [← LinearMap.ker_comp, hcomp, LinearMap.ker_smul _ _ hc]
  exact (presentation.mem_hyps _).2 ⟨j, rfl⟩

/-- **Invariance of `H₅` under signed permutations**: `H ∈ H₅ ↔ g⁻¹(H) ∈ H₅`. -/
theorem hyps_invariant (σ : Equiv.Perm (Fin 5)) {ε : Fin 5 → ℤ} (hε : IsSign ε)
    (H : Submodule ℝ (Vec 5)) :
    H ∈ arrangement.hyps ↔ H.comap (spLin σ ε) ∈ arrangement.hyps := by
  refine ⟨comap_spLin_mem σ hε, fun h => ?_⟩
  have h' := comap_spLin_mem σ.symm (isSign_comp hε σ) h
  have hid : (spLin σ ε).comp (spLin σ.symm (ε ∘ σ.symm)) = LinearMap.id :=
    LinearMap.ext fun y => sp_sp_inv σ hε y
  rwa [← Submodule.comap_comp, hid, Submodule.comap_id] at h'

/-- **Reduction of every chamber to the ordered sector**: every region contains a generic
point that a signed permutation sends into `0 < y₀ ≤ ⋯ ≤ y₄`. -/
theorem exists_sorted_point (B : arrangement.Chamber) :
    ∃ b, Generic b ∧ B.1 = cell presentation.form b ∧
      ∃ σ ε, IsSign ε ∧ SortedPos (sp σ ε b) := by
  obtain ⟨b, hb, hB⟩ := presentation.isChamber_iff.1 B.2
  exact ⟨b, hb, hB, exists_sp_sorted hb⟩

end H5.Universal
