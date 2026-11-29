import H5.Forms

/-!
# Signed permutations: symmetries of `H₅` and reduction to the closed sector

(Shared by both proofs.  Extracted verbatim from phase-2 `H5/Combinatorics.lean`.)

* `isSymm_sp` : every signed permutation of coordinates maps each defining form of `H₅`
  to a nonzero multiple of a defining form (uniform proof, no enumeration of the 3 840
  group elements).
* `obstructed_of_symm` : symmetries transport the point-level obstruction.
* `exists_sp_sorted` : every generic point is sent into the closed sector
  `0 < y₀ ≤ ⋯ ≤ y₄` by a signed permutation.
-/

open BEZ

namespace H5

/-! ### Symmetries -/

/-- A map `T : ℝ⁵ → ℝ⁵` is a symmetry of `H₅` if every defining form composed with `T` is
a nonzero multiple of a defining form. -/
def IsSymm (T : Vec 5 → Vec 5) : Prop :=
  ∀ i, ∃ j, ∃ c : ℝ, c ≠ 0 ∧ ∀ y, L i (T y) = c * L j y

lemma generic_of_symm {T : Vec 5 → Vec 5} (hT : IsSymm T) {x : Vec 5} (hx : Generic x) :
    Generic (T x) := by
  intro i
  obtain ⟨j, c, hc, h⟩ := hT i
  rw [h]
  exact mul_ne_zero hc (hx j)

lemma leB_of_symm {T : Vec 5 → Vec 5} (hT : IsSymm T) {b x y : Vec 5} (h : LeB b x y) :
    LeB (T b) (T x) (T y) := by
  intro i hi
  obtain ⟨j, c, hc, hj⟩ := hT i
  unfold SepI at hi ⊢
  rw [hj, hj] at hi ⊢
  have hc2 : 0 < c * c := mul_self_pos.2 hc
  have e1 : c * L j b * (c * L j x) = (c * c) * (L j b * L j x) := by ring
  have e2 : c * L j b * (c * L j y) = (c * c) * (L j b * L j y) := by ring
  rw [e1] at hi
  rw [e2]
  exact mul_neg_of_pos_of_neg hc2 (h j (neg_of_mul_neg_right hi hc2.le))

/-- Transport of the obstruction along an invertible symmetry. -/
theorem obstructed_of_symm {T T' : Vec 5 → Vec 5} (hT : IsSymm T) (hT' : IsSymm T')
    (hTT' : ∀ x, T (T' x) = x) (hT'T : ∀ x, T' (T x) = x) {b : Vec 5}
    (h : Obstructed (T b)) : Obstructed b := by
  obtain ⟨p, q, u, v, hp, hq, hu, hv, h1, h2, h3, h4, hz⟩ := h
  have back : ∀ {x y : Vec 5}, LeB (T b) x y → LeB b (T' x) (T' y) := by
    intro x y hxy
    have := leB_of_symm hT' hxy
    rwa [hT'T] at this
  refine ⟨T' p, T' q, T' u, T' v, generic_of_symm hT' hp, generic_of_symm hT' hq,
    generic_of_symm hT' hu, generic_of_symm hT' hv, back h1, back h2, back h3, back h4, ?_⟩
  intro z hzg a1 a2 a3 a4
  have fwd : ∀ {x y : Vec 5}, LeB b x y → LeB (T b) (T x) (T y) := fun hxy => leB_of_symm hT hxy
  apply hz (T z) (generic_of_symm hT hzg)
  · have := fwd a1; rwa [hTT'] at this
  · have := fwd a2; rwa [hTT'] at this
  · have := fwd a3; rwa [hTT'] at this
  · have := fwd a4; rwa [hTT'] at this

/-- Signed permutation of coordinates: `(sp σ ε y)ₖ = εₖ · y_{σ k}`. -/
def sp (σ : Equiv.Perm (Fin 5)) (ε : Fin 5 → ℤ) (y : Vec 5) : Vec 5 :=
  fun k => (ε k : ℝ) * y (σ k)

/-- `ε` is a vector of signs. -/
def IsSign (ε : Fin 5 → ℤ) : Prop := ∀ k, ε k = 1 ∨ ε k = -1

lemma coef_cases : ∀ i : Fin 21, (∀ k, coef i k = 1 ∨ coef i k = -1) ∨
    ∃ k0 : Fin 5, ∀ k, coef i k = if k = k0 then 1 else 0 := by decide

/-- Index of the coordinate form `x_k`. -/
def coordIdx (k : Fin 5) : Fin 21 := ⟨16 + k.val, by omega⟩

lemma coef_coordIdx : ∀ k m : Fin 5, coef (coordIdx k) m = if m = k then 1 else 0 := by
  decide

lemma L_coordIdx (k : Fin 5) (y : Vec 5) : L (coordIdx k) y = y k := by
  have h : coef (coordIdx k) = fun m => if m = k then 1 else 0 := funext (coef_coordIdx k)
  rw [L_apply, h]
  fin_cases k <;> simp [dotR]

lemma exists_row_of_bools : ∀ a0 a1 a2 a3 a4 : Bool, ∃ j : Fin 21, ∃ t : Bool,
    sgnZ a0 = sgnZ t * coef j 0 ∧ sgnZ a1 = sgnZ t * coef j 1 ∧ sgnZ a2 = sgnZ t * coef j 2 ∧
    sgnZ a3 = sgnZ t * coef j 3 ∧ sgnZ a4 = sgnZ t * coef j 4 := by decide

/-- Every sign vector is `±` one of the 16 vectors `(1, ε₁, …, ε₄)`. -/
lemma exists_row_of_sign (w : Fin 5 → ℤ) (hw : IsSign w) :
    ∃ j : Fin 21, ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ m, w m = c * coef j m := by
  have hw' : ∀ m, w m = sgnZ (decide (w m = 1)) := by
    intro m
    rcases hw m with h | h <;> simp [sgnZ, h]
  obtain ⟨j, t, h0, h1, h2, h3, h4⟩ := exists_row_of_bools (decide (w 0 = 1))
    (decide (w 1 = 1)) (decide (w 2 = 1)) (decide (w 3 = 1)) (decide (w 4 = 1))
  refine ⟨j, sgnZ t, by cases t <;> simp [sgnZ], fun m => ?_⟩
  fin_cases m
  · exact (hw' _).trans h0
  · exact (hw' _).trans h1
  · exact (hw' _).trans h2
  · exact (hw' _).trans h3
  · exact (hw' _).trans h4

/-- Signed permutations are symmetries of `H₅`. -/
theorem isSymm_sp (σ : Equiv.Perm (Fin 5)) {ε : Fin 5 → ℤ} (hε : IsSign ε) :
    IsSymm (sp σ ε) := by
  intro i
  set w : Fin 5 → ℤ := fun m => coef i (σ.symm m) * ε (σ.symm m) with hwdef
  have hL : ∀ y, L i (sp σ ε y) = ∑ m, (w m : ℝ) * y m := by
    intro y
    rw [L_apply, dotR_eq_sum]
    simp only [sp]
    rw [← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [hwdef, Equiv.apply_symm_apply]
    push_cast
    ring
  obtain ⟨j, c, hc, hw⟩ : ∃ j : Fin 21, ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ m, w m = c * coef j m := by
    rcases coef_cases i with hi | ⟨k0, hk0⟩
    · apply exists_row_of_sign
      intro m
      simp only [hwdef]
      rcases hi (σ.symm m) with h | h <;> rcases hε (σ.symm m) with h' | h' <;> simp [h, h']
    · refine ⟨coordIdx (σ k0), ε k0, hε k0, fun m => ?_⟩
      simp only [hwdef, hk0, coef_coordIdx]
      by_cases hm : m = σ k0
      · subst hm
        simp
      · have : σ.symm m ≠ k0 := fun h => hm (by rw [← h]; simp)
        simp [hm, this]
  refine ⟨j, (c : ℝ), ?_, fun y => ?_⟩
  · rcases hc with rfl | rfl <;> norm_num
  · rw [hL, L_apply, dotR_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hw m]
    push_cast
    ring

lemma isSign_comp {ε : Fin 5 → ℤ} (hε : IsSign ε) (σ : Equiv.Perm (Fin 5)) :
    IsSign (ε ∘ σ.symm) := fun m => hε _

lemma sp_sp_inv (σ : Equiv.Perm (Fin 5)) {ε : Fin 5 → ℤ} (hε : IsSign ε) (y : Vec 5) :
    sp σ ε (sp σ.symm (ε ∘ σ.symm) y) = y := by
  ext k
  simp only [sp, Function.comp_apply, Equiv.symm_apply_apply]
  rcases hε k with h | h <;> simp [h]

lemma sp_inv_sp (σ : Equiv.Perm (Fin 5)) {ε : Fin 5 → ℤ} (hε : IsSign ε) (y : Vec 5) :
    sp σ.symm (ε ∘ σ.symm) (sp σ ε y) = y := by
  ext m
  simp only [sp, Function.comp_apply, Equiv.apply_symm_apply]
  rcases hε (σ.symm m) with h | h <;> simp [h]

/-- Every generic point is sent into the closed sector by a signed permutation (sort the
absolute values with `Tuple.sort`, then fix the signs). -/
theorem exists_sp_sorted {b : Vec 5} (hb : Generic b) :
    ∃ σ ε, IsSign ε ∧ SortedPos (sp σ ε b) := by
  set σ := Tuple.sort (fun k => |b k|) with hσ
  set ε : Fin 5 → ℤ := fun k => if b (σ k) < 0 then -1 else 1 with hεdef
  have hε : IsSign ε := by
    intro k
    simp only [hεdef]
    split_ifs <;> simp
  have hval : ∀ k, sp σ ε b k = |b (σ k)| := by
    intro k
    simp only [sp, hεdef]
    split_ifs with h
    · push_cast
      rw [abs_of_neg h]
      ring
    · push_cast
      rw [abs_of_nonneg (not_lt.1 h)]
      ring
  have hmono : Monotone (fun k => |b (σ k)|) := Tuple.monotone_sort (fun k => |b k|)
  have hne : ∀ k, b k ≠ 0 := fun k => by
    have := hb (coordIdx k)
    rwa [L_coordIdx] at this
  refine ⟨σ, ε, hε, ?_⟩
  simp only [SortedPos, hval]
  exact ⟨abs_pos.2 (hne _), hmono (by decide), hmono (by decide), hmono (by decide),
    hmono (by decide)⟩

end H5
