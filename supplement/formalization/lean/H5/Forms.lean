import H5.SignCells

/-!
# The arrangement `H₅`: defining forms and the point-level poset of regions

(Shared by both proofs.  Extracted verbatim from phase-2 `H5/Basic.lean`; the
certificate checkers of the first proof now live in `H5/ProofA/Checkers.lean`.)

* `coef` is the integer table of the 21 defining forms of `H₅` (Astra's `geometrie/`
  numbering): rows `0‥15` are `x₀ + ε₁x₁ + ε₂x₂ + ε₃x₃ + ε₄x₄` with `εᵢ ∈ {±1}`
  (in the order of `itertools.product((1,-1), repeat=4)`), rows `16‥20` are `x₀,…,x₄`.
* `Generic`, `SepI`, `LeB`, `Obstructed` express, for points of `ℝ⁵`, the poset of
  regions of `H₅` and the existence of a pair without join.  The link with the official
  definitions (connected components, separating hyperplanes, `IsLUB`) is made through
  `BEZ.Presentation` (`H5.Arrangement`).
* `SortedPos` is the closed sector `0 < y₀ ≤ y₁ ≤ y₂ ≤ y₃ ≤ y₄`.
-/

open BEZ

namespace H5

/-- The 21 defining forms of `H₅` (integer coefficient vectors). -/
def coef : Fin 21 → Fin 5 → ℤ :=
  ![![1, 1, 1, 1, 1], ![1, 1, 1, 1, -1], ![1, 1, 1, -1, 1],
    ![1, 1, 1, -1, -1], ![1, 1, -1, 1, 1], ![1, 1, -1, 1, -1],
    ![1, 1, -1, -1, 1], ![1, 1, -1, -1, -1], ![1, -1, 1, 1, 1],
    ![1, -1, 1, 1, -1], ![1, -1, 1, -1, 1], ![1, -1, 1, -1, -1],
    ![1, -1, -1, 1, 1], ![1, -1, -1, 1, -1], ![1, -1, -1, -1, 1],
    ![1, -1, -1, -1, -1], ![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0],
    ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0], ![0, 0, 0, 0, 1]]

/-- Integer dot product. -/
def dotZ (c p : Fin 5 → ℤ) : ℤ := c 0 * p 0 + c 1 * p 1 + c 2 * p 2 + c 3 * p 3 + c 4 * p 4

/-- Dot product of an integer vector with a real vector. -/
noncomputable def dotR (c : Fin 5 → ℤ) (y : Vec 5) : ℝ :=
  (c 0 : ℝ) * y 0 + (c 1 : ℝ) * y 1 + (c 2 : ℝ) * y 2 + (c 3 : ℝ) * y 3 + (c 4 : ℝ) * y 4

lemma dotR_eq_sum (c : Fin 5 → ℤ) (y : Vec 5) : dotR c y = ∑ k, (c k : ℝ) * y k := by
  simp [dotR, Fin.sum_univ_five]

/-- The 21 defining linear forms of `H₅`. -/
noncomputable def L (i : Fin 21) : Module.Dual ℝ (Vec 5) where
  toFun y := dotR (coef i) y
  map_add' y z := by simp only [dotR, Pi.add_apply]; ring
  map_smul' a y := by simp only [dotR, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] lemma L_apply (i : Fin 21) (y : Vec 5) : L i y = dotR (coef i) y := rfl

/-- An integer point, viewed in `ℝ⁵`. -/
def toR (p : Fin 5 → ℤ) : Vec 5 := fun k => (p k : ℝ)

lemma dotR_toR (c p : Fin 5 → ℤ) : dotR c (toR p) = (dotZ c p : ℝ) := by
  simp [dotR, dotZ, toR]

/-! ### Point-level poset of regions -/

/-- `x` lies on no hyperplane of `H₅`. -/
def Generic (x : Vec 5) : Prop := ∀ i, L i x ≠ 0

/-- Hyperplane `i` separates (the regions of) `b` and `x`. -/
def SepI (b x : Vec 5) (i : Fin 21) : Prop := L i b * L i x < 0

/-- `R(x) ≤ R(y)` in the poset of regions based at `R(b)`. -/
def LeB (b x y : Vec 5) : Prop := ∀ i, SepI b x i → SepI b y i

/-- Based at `R(b)`, the regions of `p` and `q` have two common upper bounds `R(u)`,
`R(v)` and no region lies between `{p, q}` and `{u, v}`: hence `R(p)`, `R(q)` have no
join. -/
def Obstructed (b : Vec 5) : Prop :=
  ∃ p q u v : Vec 5, Generic p ∧ Generic q ∧ Generic u ∧ Generic v ∧
    LeB b p u ∧ LeB b q u ∧ LeB b p v ∧ LeB b q v ∧
    ∀ z, Generic z → LeB b p z → LeB b q z → LeB b z u → LeB b z v → False

/-! ### Integer versions -/

def GenericZ (x : Fin 5 → ℤ) : Prop := ∀ i : Fin 21, dotZ (coef i) x ≠ 0
def SepZ (b x : Fin 5 → ℤ) (i : Fin 21) : Prop := dotZ (coef i) b * dotZ (coef i) x < 0
def LeZ (b x y : Fin 5 → ℤ) : Prop := ∀ i : Fin 21, SepZ b x i → SepZ b y i

instance (x : Fin 5 → ℤ) : Decidable (GenericZ x) := by unfold GenericZ; infer_instance
instance (b x : Fin 5 → ℤ) (i : Fin 21) : Decidable (SepZ b x i) := by
  unfold SepZ; infer_instance
instance (b x y : Fin 5 → ℤ) : Decidable (LeZ b x y) := by unfold LeZ; infer_instance

lemma generic_toR {x : Fin 5 → ℤ} : Generic (toR x) ↔ GenericZ x := by
  simp [Generic, GenericZ, dotR_toR]

lemma sepI_toR {b x : Fin 5 → ℤ} {i : Fin 21} : SepI (toR b) (toR x) i ↔ SepZ b x i := by
  simp only [SepI, SepZ, L_apply, dotR_toR]
  norm_cast

lemma leB_toR {b x y : Fin 5 → ℤ} : LeB (toR b) (toR x) (toR y) ↔ LeZ b x y := by
  simp only [LeB, LeZ, sepI_toR]

/-- `±1` from a Boolean. -/
def sgnZ (b : Bool) : ℤ := if b then 1 else -1

/-- The closed sector `0 < y₀ ≤ y₁ ≤ y₂ ≤ y₃ ≤ y₄`. -/
def SortedPos (y : Vec 5) : Prop := 0 < y 0 ∧ y 0 ≤ y 1 ∧ y 1 ≤ y 2 ∧ y 2 ≤ y 3 ∧ y 3 ≤ y 4

end H5
