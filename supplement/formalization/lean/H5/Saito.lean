import H5.SignCells

/-!
# Saito's criterion (sufficiency), fully proved

Let `A` be a central arrangement in `ℝⁿ` presented by nonzero functionals `αᵢ` with
pairwise distinct kernels, `Q = ∏ᵢ αᵢ ∈ S = ℝ[x₀,…,x_{n-1}]`, and let
`θ₀, …, θ_{n-1} ∈ D(A)` with `M = [θⱼ(xₖ)]`.  If `det M ≠ 0` and
`deg det M ≤ |A|`, then `θ` is a basis of `D(A)`, hence `A` is free.

Proof (all steps formalized below, no axiom):
1. for every family `θ'` of elements of `D(A)` and every `i`, `αᵢ ∣ det M(θ')`
   (replace row `k₀` by `∑ₖ αᵢ(eₖ) · row k`, a row divisible by `αᵢ`);
2. the `αᵢ` are irreducible (degree one), hence prime in the UFD `S`, and pairwise
   non-associated (distinct kernels); hence `Q ∣ det M(θ')`;
3. `det M = Q · w` and the degree bound force `w` to be a nonzero constant;
4. linear independence: `M g = 0 ⇒ g = 0` since `det M ≠ 0` in the domain `S`;
5. spanning (Cramer): for `φ ∈ D(A)`, `det M · cᵢ = det M(θ with θᵢ := φ)` is divisible by
   `Q`, so the coefficients `cᵢ` are polynomials and `φ = ∑ cᵢ θᵢ`.
-/

open MvPolynomial

namespace BEZ

variable {n : ℕ}

/-! ### Linear polynomials -/

lemma linPoly_smul (c : ℝ) (f : Module.Dual ℝ (Vec n)) : linPoly (c • f) = C c * linPoly f := by
  simp only [linPoly, LinearMap.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

lemma coeff_linPoly (f : Module.Dual ℝ (Vec n)) (k : Fin n) :
    (linPoly f).coeff (Finsupp.single k 1) = f (Pi.single k 1) := by
  classical
  simp only [linPoly, coeff_sum, coeff_C_mul, coeff_X']
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    have : Finsupp.single i 1 ≠ Finsupp.single k 1 := by
      intro h
      exact hik (Finsupp.single_left_injective one_ne_zero h)
    simp [this]
  · simp

lemma exists_apply_single_ne {f : Module.Dual ℝ (Vec n)} (hf : f ≠ 0) :
    ∃ k, f (Pi.single k 1) ≠ 0 := by
  by_contra h
  push Not at h
  apply hf
  ext k
  simpa using h k

/-- Evaluating `linPoly f` at `x` gives `f x` (sanity check of the convention). -/
lemma eval_linPoly (f : Module.Dual ℝ (Vec n)) (x : Vec n) : eval x (linPoly f) = f x := by
  conv_rhs => rw [← Finset.univ_sum_single x]
  simp only [linPoly, map_sum, map_mul, eval_C, eval_X]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (Pi.single i (x i) : Vec n) = x i • Pi.single i 1 by
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]]
  rw [map_smul, smul_eq_mul, mul_comm]

lemma totalDegree_linPoly {f : Module.Dual ℝ (Vec n)} (hf : f ≠ 0) :
    (linPoly f).totalDegree = 1 := by
  classical
  apply le_antisymm
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    simp [totalDegree_C, totalDegree_X]
  · obtain ⟨k, hk⟩ := exists_apply_single_ne hf
    have hmem : Finsupp.single k 1 ∈ (linPoly f).support := by
      rw [mem_support_iff, coeff_linPoly]
      exact hk
    have := le_totalDegree hmem
    simpa using this

lemma linPoly_ne_zero {f : Module.Dual ℝ (Vec n)} (hf : f ≠ 0) : linPoly f ≠ 0 := by
  intro h
  have := totalDegree_linPoly hf
  rw [h, totalDegree_zero] at this
  exact zero_ne_one this

lemma irreducible_linPoly {f : Module.Dual ℝ (Vec n)} (hf : f ≠ 0) : Irreducible (linPoly f) := by
  apply irreducible_of_totalDegree_eq_one (totalDegree_linPoly hf)
  intro x hx
  obtain ⟨k, hk⟩ := exists_apply_single_ne hf
  have hxk := hx (Finsupp.single k 1)
  rw [coeff_linPoly] at hxk
  refine isUnit_iff_ne_zero.2 fun hx0 => hk ?_
  rw [hx0] at hxk
  exact zero_dvd_iff.1 hxk

lemma prime_linPoly {f : Module.Dual ℝ (Vec n)} (hf : f ≠ 0) : Prime (linPoly f) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.1 (irreducible_linPoly hf)

/-- Associated linear polynomials have the same kernel. -/
lemma ker_eq_of_associated {f g : Module.Dual ℝ (Vec n)} (h : Associated (linPoly f) (linPoly g)) :
    LinearMap.ker f = LinearMap.ker g := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨r, hr, hur⟩ := (isUnit_iff_eq_C_of_isReduced (P := (u : Poly n))).1 u.isUnit
  have hr0 : r ≠ 0 := hr.ne_zero
  have hg : g = r • f := by
    ext k
    have := congrArg (fun p => p.coeff (Finsupp.single k 1)) hu
    simp only [hur, coeff_linPoly, mul_comm (linPoly f), coeff_C_mul] at this
    simpa [mul_comm] using this.symm
  rw [hg, LinearMap.ker_smul _ _ hr0]

/-- A derivation applied to a linear polynomial. -/
lemma deriv_linPoly (θ : Derivation ℝ (Poly n) (Poly n)) (f : Module.Dual ℝ (Vec n)) :
    θ (linPoly f) = ∑ k, C (f (Pi.single k 1)) * θ (X k) := by
  simp only [linPoly, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Derivation.leibniz, derivation_C, smul_zero, add_zero, smul_eq_mul]

lemma deriv_C_mul (θ : Derivation ℝ (Poly n) (Poly n)) (c : ℝ) (p : Poly n) :
    θ (C c * p) = C c * θ p := by
  rw [Derivation.leibniz, derivation_C, smul_zero, add_zero, smul_eq_mul]

lemma deriv_sum_apply {ι : Type*} (s : Finset ι) (a : ι → Poly n)
    (θ : ι → Derivation ℝ (Poly n) (Poly n)) (p : Poly n) :
    (∑ j ∈ s, a j • θ j) p = ∑ j ∈ s, a j * θ j p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply,
      ih, smul_eq_mul]

/-! ### Membership in `D(A)` through a presentation -/

/-- To check `θ ∈ D(A)` it suffices to check divisibility for one defining form of each
hyperplane (any other defining form is a nonzero multiple). -/
theorem mem_logDerivations_of_presentation {A : Arrangement n} {ι : Type*}
    (P : Presentation A ι) (θ : Derivation ℝ (Poly n) (Poly n))
    (h : ∀ i, linPoly (P.form i) ∣ θ (linPoly (P.form i))) : θ ∈ A.logDerivations := by
  intro H hH f hf
  obtain ⟨i, rfl⟩ := (P.mem_hyps H).1 hH
  obtain ⟨c, rfl⟩ := dual_eq_smul_of_ker_eq (P.form_ne i) hf.symm
  rw [linPoly_smul, deriv_C_mul]
  exact mul_dvd_mul_left _ (h i)

/-! ### The matrix of a family of derivations -/

/-- `M(θ)ₖⱼ = θⱼ(xₖ)`. -/
noncomputable def derivMatrix (θ : Fin n → Derivation ℝ (Poly n) (Poly n)) :
    Matrix (Fin n) (Fin n) (Poly n) :=
  Matrix.of fun k j => θ j (X k)

/-- Step 1: a linear form dividing every `θⱼ(α)` divides `det M(θ)`. -/
theorem linPoly_dvd_det (θ : Fin n → Derivation ℝ (Poly n) (Poly n))
    {f : Module.Dual ℝ (Vec n)} (hf : f ≠ 0) (h : ∀ j, linPoly f ∣ θ j (linPoly f)) :
    linPoly f ∣ (derivMatrix θ).det := by
  classical
  obtain ⟨k0, hk0⟩ := exists_apply_single_ne hf
  choose r hr using h
  have hrow : (∑ k, (fun k => (C (f (Pi.single k 1)) : Poly n)) k • (derivMatrix θ) k) =
      linPoly f • r := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, derivMatrix, Matrix.of_apply]
    rw [← deriv_linPoly, hr j]
  have h1 := Matrix.det_updateRow_sum (derivMatrix θ) k0 (fun k => (C (f (Pi.single k 1)) : Poly n))
  rw [hrow, Matrix.det_updateRow_smul, smul_eq_mul] at h1
  have hu : IsUnit (C (f (Pi.single k0 1)) : Poly n) := (isUnit_iff_ne_zero.2 hk0).map C
  exact (hu.dvd_mul_left).1 ⟨_, h1.symm⟩

/-- Step 2: the product of pairwise non-associated defining linear forms divides any
polynomial divisible by each of them. -/
theorem prod_linPoly_dvd {A : Arrangement n} {ι : Type*} [Fintype ι] (P : Presentation A ι)
    (z : Poly n) (h : ∀ i, linPoly (P.form i) ∣ z) : (∏ i, linPoly (P.form i)) ∣ z := by
  classical
  suffices ∀ s : Finset ι, (∏ i ∈ s, linPoly (P.form i)) ∣ z from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨w, hw⟩ := ih
    rw [Finset.prod_insert ha]
    have hpa := prime_linPoly (P.form_ne a)
    have hdvd : linPoly (P.form a) ∣ (∏ i ∈ s, linPoly (P.form i)) * w := hw ▸ h a
    rcases hpa.dvd_or_dvd hdvd with hprod | hw'
    · exfalso
      obtain ⟨b, hb, hab⟩ := (hpa.dvd_finsetProd_iff _).1 hprod
      have hass : Associated (linPoly (P.form a)) (linPoly (P.form b)) :=
        (Irreducible.dvd_irreducible_iff_associated (irreducible_linPoly (P.form_ne a))
          (irreducible_linPoly (P.form_ne b))).1 hab
      have : a = b := P.ker_injective (ker_eq_of_associated hass)
      exact ha (this ▸ hb)
    · obtain ⟨w', rfl⟩ := hw'
      exact ⟨w', by rw [hw]; ring⟩

theorem totalDegree_prod_linPoly {A : Arrangement n} {ι : Type*} [Fintype ι]
    (P : Presentation A ι) : (∏ i, linPoly (P.form i)).totalDegree = Fintype.card ι := by
  classical
  suffices ∀ s : Finset ι, (∏ i ∈ s, linPoly (P.form i)).totalDegree = s.card from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, totalDegree_mul_of_isDomain (linPoly_ne_zero (P.form_ne a))
      (Finset.prod_ne_zero_iff.2 fun i _ => linPoly_ne_zero (P.form_ne i)),
      totalDegree_linPoly (P.form_ne a), ih, Finset.card_insert_of_notMem ha]
    ring

/-- Degree bound for a determinant with column degree bounds. -/
theorem totalDegree_det_le (M : Matrix (Fin n) (Fin n) (Poly n)) (d : Fin n → ℕ)
    (h : ∀ k j, (M k j).totalDegree ≤ d j) : M.det.totalDegree ≤ ∑ j, d j := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  have hprod : (∏ j, M (σ j) j).totalDegree ≤ ∑ j, d j :=
    (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> rw [h1]
  · rw [one_smul]; exact hprod
  · rw [Units.neg_smul, one_smul, totalDegree_neg]; exact hprod

/-- **Saito's criterion** (sufficiency). -/
theorem saito_free {A : Arrangement n} {ι : Type*} [Fintype ι] (P : Presentation A ι)
    (θ : Fin n → Derivation ℝ (Poly n) (Poly n)) (hθ : ∀ j, θ j ∈ A.logDerivations)
    (hdet : (derivMatrix θ).det ≠ 0)
    (hdeg : (derivMatrix θ).det.totalDegree ≤ Fintype.card ι) : A.IsFree := by
  classical
  set Q : Poly n := ∏ i, linPoly (P.form i) with hQdef
  have key : ∀ θ' : Fin n → Derivation ℝ (Poly n) (Poly n),
      (∀ j, θ' j ∈ A.logDerivations) → Q ∣ (derivMatrix θ').det := by
    intro θ' hθ'
    apply prod_linPoly_dvd P
    intro i
    apply linPoly_dvd_det θ' (P.form_ne i)
    intro j
    exact hθ' j _ ((P.mem_hyps _).2 ⟨i, rfl⟩) _ rfl
  have hQne : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => linPoly_ne_zero (P.form_ne i)
  have hQdeg : Q.totalDegree = Fintype.card ι := totalDegree_prod_linPoly P
  obtain ⟨w, hw⟩ := key θ hθ
  have hwne : w ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hw
    exact hdet hw
  have hw0 : w.totalDegree = 0 := by
    have := totalDegree_mul_of_isDomain hQne hwne
    rw [← hw, hQdeg] at this
    omega
  obtain ⟨c, hc⟩ : ∃ c : ℝ, w = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.1 hw0⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [C_0] at hc
    exact hwne hc
  set M := derivMatrix θ with hMdef
  let v : Fin n → A.logDerivations := fun j => ⟨θ j, hθ j⟩
  have hli : LinearIndependent (Poly n) v := by
    rw [Fintype.linearIndependent_iffₛ]
    intro f g hfg
    have hfg' : ∀ k, ∑ j, f j * θ j (X k) = ∑ j, g j * θ j (X k) := by
      intro k
      have := congrArg (fun x : A.logDerivations => (x : Derivation ℝ (Poly n) (Poly n)) (X k)) hfg
      simp only [Submodule.coe_sum, Submodule.coe_smul, v] at this
      rwa [deriv_sum_apply, deriv_sum_apply] at this
    have hmul : M.mulVec (f - g) = 0 := by
      funext k
      simp only [Matrix.mulVec, dotProduct, hMdef, derivMatrix, Matrix.of_apply, Pi.zero_apply,
        Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have := hfg' k
      simp only [mul_comm (f _), mul_comm (g _)] at this
      exact this
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := hne
    have : ∃ u, u ≠ 0 ∧ M.mulVec u = 0 :=
      ⟨f - g, fun h0 => hi (sub_eq_zero.1 (congrFun h0 i)), hmul⟩
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.1 this)
  have hsp : ⊤ ≤ Submodule.span (Poly n) (Set.range v) := by
    rintro ⟨φ, hφ⟩ -
    rw [Submodule.mem_span_range_iff_exists_fun]
    set b : Fin n → Poly n := fun k => φ (X k) with hbdef
    have hcr : ∀ i, Q ∣ M.cramer b i := by
      intro i
      rw [Matrix.cramer_apply]
      have hupd : M.updateCol i b = derivMatrix (Function.update θ i φ) := by
        ext k j
        simp only [Matrix.updateCol_apply, hMdef, derivMatrix, Matrix.of_apply, hbdef]
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [hupd]
      apply key
      intro j
      by_cases hj : j = i
      · subst hj; simpa using hφ
      · rw [Function.update_of_ne hj]; exact hθ j
    choose u hu using hcr
    refine ⟨fun j => C c⁻¹ * u j, ?_⟩
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, v]
    apply MvPolynomial.derivation_ext
    intro k
    rw [deriv_sum_apply]
    have hmv := congrFun (Matrix.mulVec_cramer M b) k
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hmv
    rw [hw, hc] at hmv
    simp_rw [hu] at hmv
    have h2 : Q * (∑ j, M k j * u j) = Q * (C c * b k) := by
      rw [Finset.mul_sum, ← mul_assoc, ← hmv]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h3 := mul_left_cancel₀ hQne h2
    calc ∑ j, C c⁻¹ * u j * θ j (X k) = C c⁻¹ * ∑ j, M k j * u j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by
            simp only [hMdef, derivMatrix, Matrix.of_apply]; ring
      _ = C c⁻¹ * (C c * b k) := by rw [h3]
      _ = φ (X k) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  exact Module.Free.of_basis (Module.Basis.mk hli hsp)

/-! ### Terao's original definition -/

/-- **Equivalence with Terao's original definition** `D(A) = {θ | θ(Q) ∈ Q·S}`, where
`Q = ∏ αᵢ` is a defining polynomial ([OT] Def. 4.5 and Prop. 4.8). -/
theorem mem_logDerivations_iff_dvd_defPoly {A : Arrangement n} {ι : Type*} [Fintype ι]
    (P : Presentation A ι) (θ : Derivation ℝ (Poly n) (Poly n)) :
    θ ∈ A.logDerivations ↔ (∏ i, linPoly (P.form i)) ∣ θ (∏ i, linPoly (P.form i)) := by
  classical
  constructor
  · intro hθ
    have hi : ∀ i, linPoly (P.form i) ∣ θ (linPoly (P.form i)) :=
      fun i => hθ _ ((P.mem_hyps _).2 ⟨i, rfl⟩) _ rfl
    suffices ∀ s : Finset ι, (∏ i ∈ s, linPoly (P.form i)) ∣ θ (∏ i ∈ s, linPoly (P.form i)) from
      this _
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine dvd_add (mul_dvd_mul_left _ ih) ?_
      rw [mul_comm (linPoly (P.form a))]
      exact mul_dvd_mul_left _ (hi a)
  · intro hQ
    apply mem_logDerivations_of_presentation P
    intro i
    have hsplit : ∏ j, linPoly (P.form j) =
        linPoly (P.form i) * ∏ j ∈ Finset.univ.erase i, linPoly (P.form j) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    rw [hsplit, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hQ
    have h1 : linPoly (P.form i) ∣
        (∏ j ∈ Finset.univ.erase i, linPoly (P.form j)) * θ (linPoly (P.form i)) := by
      have := dvd_trans (dvd_mul_right _ _) hQ
      exact (dvd_add_right (dvd_mul_right _ _)).1 this
    rcases (prime_linPoly (P.form_ne i)).dvd_or_dvd h1 with hR | h
    · exfalso
      obtain ⟨j, hj, hij⟩ := ((prime_linPoly (P.form_ne i)).dvd_finsetProd_iff _).1 hR
      have hass := (Irreducible.dvd_irreducible_iff_associated (irreducible_linPoly (P.form_ne i))
        (irreducible_linPoly (P.form_ne j))).1 hij
      have := P.ker_injective (ker_eq_of_associated hass)
      exact (Finset.mem_erase.1 hj).1 this.symm
    · exact h

end BEZ
