import H5.Symmetry

/-!
# `H₅` as a `BEZ.Arrangement`

(Shared by both proofs.  Phase-2 `H5/Arrangement.lean` without its last theorem, which
is the first proof's chamber-level conclusion and now lives in
`H5/ProofA/Combinatorics.lean`.)

* `H5.arrangement` : the set of the 21 hyperplanes `ker Lᵢ`.
* `mem_hyps_iff` : a table-free description — the hyperplanes are exactly the five
  coordinate hyperplanes `xₖ = 0` and the sixteen hyperplanes
  `x₀ + ε₁x₁ + ε₂x₂ + ε₃x₃ + ε₄x₄ = 0` (`εᵢ = ±1`).
* `card_hyps` : there are 21 of them; `isEssential` : rank 5.
-/

open BEZ

namespace H5

lemma L_single (i : Fin 21) (k : Fin 5) : L i (Pi.single k 1) = coef i k := by
  rw [L_apply]
  fin_cases k <;> simp [dotR]

lemma coef_ne_zero : ∀ i : Fin 21, ∃ k : Fin 5, coef i k ≠ 0 := by decide

lemma L_ne_zero (i : Fin 21) : L i ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := coef_ne_zero i
  have := congrArg (fun f : Module.Dual ℝ (Vec 5) => f (Pi.single k 1)) h
  simp only [L_single, LinearMap.zero_apply] at this
  exact hk (by exact_mod_cast this)

/-- No two rows of `coef` are proportional (some 2×2 minor is nonzero). -/
lemma coef_not_proportional : ∀ i j : Fin 21, i ≠ j →
    ∃ a b : Fin 5, coef i a * coef j b ≠ coef i b * coef j a := by decide

/-- The 21 forms define 21 distinct hyperplanes. -/
lemma ker_L_injective : Function.Injective fun i => LinearMap.ker (L i) := by
  intro i j h
  by_contra hij
  obtain ⟨c, hc⟩ := dual_eq_smul_of_ker_eq (L_ne_zero j) h
  obtain ⟨a, b, hab⟩ := coef_not_proportional i j hij
  have ev : ∀ k, (coef i k : ℝ) = c * coef j k := fun k => by
    have := congrArg (fun f : Module.Dual ℝ (Vec 5) => f (Pi.single k 1)) hc
    simp only [LinearMap.smul_apply, smul_eq_mul] at this
    rwa [L_single, L_single] at this
  apply hab
  have : (coef i a : ℝ) * coef j b = coef i b * coef j a := by rw [ev a, ev b]; ring
  exact_mod_cast this

/-- The hyperpolygonal arrangement `H₅ ⊂ ℝ⁵`. -/
noncomputable def arrangement : Arrangement 5 where
  hyps := Finset.univ.image fun i => LinearMap.ker (L i)
  isHyperplane H hH := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hH
    exact ⟨L i, L_ne_zero i, rfl⟩

/-- `H₅` is presented by the 21 forms `Lᵢ`. -/
noncomputable def presentation : Presentation arrangement (Fin 21) where
  form := L
  form_ne := L_ne_zero
  ker_injective := ker_L_injective
  mem_hyps H := by
    simp only [arrangement, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩

theorem card_hyps : arrangement.hyps.card = 21 := by
  rw [arrangement, Finset.card_image_of_injective _ ker_L_injective]
  simp

theorem isEssential : arrangement.IsEssential := by
  intro x hx
  ext k
  have := hx _ ((presentation.mem_hyps _).2 ⟨coordIdx k, rfl⟩)
  rw [LinearMap.mem_ker] at this
  change L (coordIdx k) x = 0 at this
  rw [L_coordIdx] at this
  simpa using this

lemma coef_zero_of_sign : ∀ i : Fin 21, (∀ k, coef i k = 1 ∨ coef i k = -1) → coef i 0 = 1 := by
  decide

/-- Table-free description of the hyperplanes of `H₅`. -/
theorem mem_hyps_iff (H : Submodule ℝ (Vec 5)) :
    H ∈ arrangement.hyps ↔
      (∃ k : Fin 5, H = LinearMap.ker (LinearMap.proj k : Vec 5 →ₗ[ℝ] ℝ)) ∨
      (∃ ε : Fin 5 → ℤ, ε 0 = 1 ∧ (∀ k, ε k = 1 ∨ ε k = -1) ∧
        H = LinearMap.ker (∑ k, (ε k : ℝ) • (LinearMap.proj k : Vec 5 →ₗ[ℝ] ℝ))) := by
  rw [presentation.mem_hyps]
  constructor
  · rintro ⟨i, rfl⟩
    rcases coef_cases i with hi | ⟨k0, hk0⟩
    · right
      refine ⟨coef i, coef_zero_of_sign i hi, hi, ?_⟩
      congr 1
      refine LinearMap.ext fun y => ?_
      change L i y = _
      rw [L_apply, dotR_eq_sum]
      simp
    · left
      refine ⟨k0, ?_⟩
      congr 1
      refine LinearMap.ext fun y => ?_
      change L i y = _
      rw [L_apply, dotR_eq_sum]
      simp [hk0]
  · rintro (⟨k, rfl⟩ | ⟨ε, hε0, hε, rfl⟩)
    · refine ⟨coordIdx k, ?_⟩
      congr 1
      refine LinearMap.ext fun y => ?_
      change _ = L (coordIdx k) y
      rw [L_coordIdx]
      simp
    · obtain ⟨j, c, hc, hw⟩ := exists_row_of_sign ε hε
      refine ⟨j, ?_⟩
      have hc0 : (c : ℝ) ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
      have hsum : (∑ k, (ε k : ℝ) • (LinearMap.proj k : Vec 5 →ₗ[ℝ] ℝ)) =
          (c : ℝ) • presentation.form j := by
        refine LinearMap.ext fun y => ?_
        change _ = (c : ℝ) * L j y
        rw [L_apply, dotR_eq_sum, Finset.mul_sum]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hw m]
        push_cast
        ring
      rw [hsum, LinearMap.ker_smul _ _ hc0]

end H5
