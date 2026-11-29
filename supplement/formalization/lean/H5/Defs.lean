import Mathlib

/-!
# Hyperplane arrangements, regions, the poset of regions, freeness

This file contains **only definitions** (plus the three closure proofs needed to
define a submodule).  Every notion used in the statement of the main theorem is
defined here, in the most literal form we could find, so that the statement can
be audited without reading any proof.

References.
* [BEZ] A. Björner, P. H. Edelman, G. M. Ziegler, *Hyperplane arrangements with a
  lattice of regions*, Discrete Comput. Geom. 5 (1990) 263–288, §2 (pp. 265–266).
* [OT] P. Orlik, H. Terao, *Arrangements of hyperplanes*, Springer 1992,
  Def. 4.5, Prop. 4.8, Def. 4.15.

Conventions.
* `Vec n = Fin n → ℝ` is `ℝⁿ`; its (product) topology is the Euclidean topology.
* An arrangement is a finite set of *linear* hyperplanes (kernels of nonzero linear
  functionals): this is BEZ's "central arrangement".
* Chambers (= BEZ "regions") are the connected components of the complement.
* `Separates H C D` : `C` and `D` lie in the two opposite open half-spaces of `H`.
* `S(R) = sepSet B R = {H ∈ A | H separates R from B}` and `R₁ ≤ R₂ ↔ S(R₁) ⊆ S(R₂)`
  (BEZ p. 266).
* The polynomial ring is `S = ℝ[x₀,…,x_{n-1}]` (`MvPolynomial (Fin n) ℝ`); a linear
  functional `f` is the degree-one polynomial `∑ f(eᵢ) xᵢ`.
* `D(A) = {θ ∈ Der_ℝ(S) | α_H ∣ θ(α_H) for all H ∈ A}` and `A` is *free* if `D(A)` is a
  free `S`-module ([OT] Def. 4.15, using the characterisation of Prop. 4.8).
-/

open MvPolynomial

namespace BEZ

/-- The real vector space `ℝⁿ`. -/
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- A linear hyperplane of `ℝⁿ`: the kernel of a nonzero linear functional. -/
def IsLinearHyperplane {n : ℕ} (H : Submodule ℝ (Vec n)) : Prop :=
  ∃ f : Module.Dual ℝ (Vec n), f ≠ 0 ∧ H = LinearMap.ker f

/-- A central real hyperplane arrangement in `ℝⁿ`: a finite set of hyperplanes through
the origin. -/
structure Arrangement (n : ℕ) where
  /-- the hyperplanes -/
  hyps : Finset (Submodule ℝ (Vec n))
  /-- each of them is a linear hyperplane -/
  isHyperplane : ∀ H ∈ hyps, IsLinearHyperplane H

/-- `H` separates `C` from `D`: `C` and `D` lie in the two opposite open half-spaces
bounded by `H` (some defining functional is negative on `C` and positive on `D`). -/
def Separates {n : ℕ} (H : Submodule ℝ (Vec n)) (C D : Set (Vec n)) : Prop :=
  ∃ f : Module.Dual ℝ (Vec n), H = LinearMap.ker f ∧ (∀ x ∈ C, f x < 0) ∧ (∀ y ∈ D, 0 < f y)

namespace Arrangement

variable {n : ℕ} (A : Arrangement n)

/-- Rank `n` (BEZ's standing assumption, p. 265): the hyperplanes meet only in `0`. -/
def IsEssential : Prop := ∀ x : Vec n, (∀ H ∈ A.hyps, x ∈ H) → x = 0

/-- The complement `ℝⁿ ∖ ⋃_{H ∈ A} H`. -/
def complement : Set (Vec n) := {x | ∀ H ∈ A.hyps, x ∉ H}

/-- A region (chamber) of `A`: a connected component of the complement. -/
def IsChamber (C : Set (Vec n)) : Prop :=
  ∃ x ∈ A.complement, C = connectedComponentIn A.complement x

/-- The set of regions (chambers) of `A`. -/
def Chamber : Type := {C : Set (Vec n) // A.IsChamber C}

/-- `S(R) = {H ∈ A | H separates R from B}` (BEZ p. 266), for a base region `B`. -/
def sepSet (B R : Set (Vec n)) : Set (Submodule ℝ (Vec n)) :=
  {H | H ∈ A.hyps ∧ Separates H R B}

/-- The poset of regions `P(A, B)`: a type synonym of the set of regions, on which we put
the order `R₁ ≤ R₂ ↔ S(R₁) ⊆ S(R₂)`. -/
def RegionPoset (_B : A.Chamber) : Type := A.Chamber

instance (B : A.Chamber) : Preorder (A.RegionPoset B) where
  le R₁ R₂ := A.sepSet B.1 R₁.1 ⊆ A.sepSet B.1 R₂.1
  le_refl _ := subset_rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂

/-- `P(A, B)` is a lattice: every two regions have a least upper bound (join) and a
greatest lower bound (meet) for the order `R₁ ≤ R₂ ↔ S(R₁) ⊆ S(R₂)`.  (That this order is
antisymmetric, i.e. a genuine partial order, is proved in `H5.SignCells`.) -/
def IsLatticeOfRegions (B : A.Chamber) : Prop :=
  ∀ R₁ R₂ : A.RegionPoset B, (∃ J, IsLUB {R₁, R₂} J) ∧ (∃ M, IsGLB {R₁, R₂} M)

end Arrangement

/-! ### Freeness -/

/-- The polynomial ring `S = ℝ[x₀, …, x_{n-1}]` of polynomial functions on `ℝⁿ`. -/
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

/-- A linear functional `f` viewed as the homogeneous polynomial `∑ᵢ f(eᵢ) xᵢ` of degree
one (so that evaluating it at `x` gives `f x`). -/
noncomputable def linPoly {n : ℕ} (f : Module.Dual ℝ (Vec n)) : Poly n :=
  ∑ i, C (f (Pi.single i 1)) * X i

namespace Arrangement

variable {n : ℕ} (A : Arrangement n)

/-- The module of logarithmic derivations
`D(A) = {θ ∈ Der_ℝ(S) | α_H divides θ(α_H) for every H ∈ A}`,
where `α_H` ranges over *all* linear functionals with kernel `H`. -/
noncomputable def logDerivations : Submodule (Poly n) (Derivation ℝ (Poly n) (Poly n)) where
  carrier := {θ | ∀ H ∈ A.hyps, ∀ f : Module.Dual ℝ (Vec n),
    H = LinearMap.ker f → linPoly f ∣ θ (linPoly f)}
  add_mem' {θ₁ θ₂} h₁ h₂ H hH f hf := by
    simpa using dvd_add (h₁ H hH f hf) (h₂ H hH f hf)
  zero_mem' H _ f _ := by simp
  smul_mem' c θ h H hH f hf := by
    simpa using dvd_mul_of_dvd_right (h H hH f hf) c

/-- Freeness in the sense of Saito–Terao: `D(A)` is a free `S`-module. -/
def IsFree : Prop := Module.Free (Poly n) A.logDerivations

end Arrangement

end BEZ
