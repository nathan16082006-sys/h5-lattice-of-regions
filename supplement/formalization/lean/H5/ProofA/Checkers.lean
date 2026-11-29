import H5.Forms

/-!
# First proof: certificate checkers and their soundness

(Extracted verbatim from phase-2 `H5/Basic.lean`.)

* `NoJoinCert.Valid` and `SectorValid` are decidable checks on integer data; the
  theorems `NoJoinCert.obstructed` and `sector_sound` prove that they imply the
  corresponding real statements.  The data themselves (`H5.ProofA.Certificates`) are
  checked by the kernel in `H5.ProofA.Combinatorics`.
-/

open BEZ

namespace H5

/-! ### Elementary sign lemmas -/

lemma sign_aux1 {s β l : ℝ} (h1 : s * β < 0) (h2 : β * l < 0) : 0 < s * l := by
  rcases lt_trichotomy β 0 with hβ | hβ | hβ
  · have hs : 0 < s := by nlinarith
    have hl : 0 < l := by nlinarith
    positivity
  · subst hβ; simp at h1
  · have hs : s < 0 := by nlinarith
    have hl : l < 0 := by nlinarith
    nlinarith

lemma sign_aux2 {s β l : ℝ} (h1 : 0 < s * β) (h2 : ¬ (β * l < 0)) (hl : l ≠ 0) :
    0 < s * l := by
  push Not at h2
  rcases lt_trichotomy β 0 with hβ | hβ | hβ
  · have hs : s < 0 := by nlinarith
    have hl' : l < 0 := by
      rcases lt_or_gt_of_ne hl with h | h
      · exact h
      · nlinarith
    nlinarith
  · subst hβ; simp at h1
  · have hs : 0 < s := by nlinarith
    have hl' : 0 < l := by
      rcases lt_or_gt_of_ne hl with h | h
      · nlinarith
      · exact h
    positivity

lemma sepI_congr {b b' x : Vec 5} {i : Fin 21} (h : 0 < L i b * L i b') :
    SepI b x i ↔ SepI b' x i := by
  unfold SepI
  rcases lt_trichotomy (L i b) 0 with hb | hb | hb
  · have hb' : L i b' < 0 := by nlinarith
    constructor <;> intro h' <;> nlinarith
  · rw [hb, zero_mul] at h; exact absurd h (lt_irrefl 0)
  · have hb' : 0 < L i b' := by nlinarith
    constructor <;> intro h' <;> nlinarith

/-- `Obstructed` only depends on the sign vector of the base point. -/
theorem obstructed_congr {b b' : Vec 5} (h : ∀ i, 0 < L i b * L i b') (hb' : Obstructed b') :
    Obstructed b := by
  have hle : ∀ x y, LeB b x y ↔ LeB b' x y := fun x y => by
    simp only [LeB, sepI_congr (h _)]
  obtain ⟨p, q, u, v, hp, hq, hu, hv, h1, h2, h3, h4, hz⟩ := hb'
  refine ⟨p, q, u, v, hp, hq, hu, hv, (hle _ _).2 h1, (hle _ _).2 h2, (hle _ _).2 h3,
    (hle _ _).2 h4, fun z hzg a b c d => hz z hzg ((hle _ _).1 a) ((hle _ _).1 b)
    ((hle _ _).1 c) ((hle _ _).1 d)⟩

/-! ### No-join certificates -/

/-- A no-join certificate: base point `b`, two points `p`, `q`, two common upper bounds
`u`, `v`, and a list `(i, s, w)` of oriented forms `s · coef i` with weights `w > 0`. -/
structure NoJoinCert where
  b : Fin 5 → ℤ
  p : Fin 5 → ℤ
  q : Fin 5 → ℤ
  u : Fin 5 → ℤ
  v : Fin 5 → ℤ
  dep : List (Fin 21 × ℤ × ℕ)

/-- Validity of a no-join certificate.  For each dependence entry `(i, s, w)`, the sign
`s · Lᵢ(z) > 0` is **forced** for any region `z` with `p, q ≤ z ≤ u, v`:
either `i` separates `b` from `p` or `q` (so it separates `b` from `z`) and `s` is opposite
to the sign of `Lᵢ(b)`, or `i` fails to separate `b` from `u` or `v` (so it does not
separate `b` from `z`) and `s` is the sign of `Lᵢ(b)`.  The weighted sum of the oriented
forms vanishes, which contradicts the strict inequalities. -/
def NoJoinCert.Valid (c : NoJoinCert) : Prop :=
  GenericZ c.b ∧ GenericZ c.p ∧ GenericZ c.q ∧ GenericZ c.u ∧ GenericZ c.v ∧
  LeZ c.b c.p c.u ∧ LeZ c.b c.q c.u ∧ LeZ c.b c.p c.v ∧ LeZ c.b c.q c.v ∧
  c.dep ≠ [] ∧
  (∀ e ∈ c.dep, 0 < e.2.2 ∧
     (((SepZ c.b c.p e.1 ∨ SepZ c.b c.q e.1) ∧ e.2.1 * dotZ (coef e.1) c.b < 0) ∨
      ((¬ SepZ c.b c.u e.1 ∨ ¬ SepZ c.b c.v e.1) ∧ 0 < e.2.1 * dotZ (coef e.1) c.b))) ∧
  ∀ k : Fin 5, (c.dep.map fun e => (e.2.2 : ℤ) * e.2.1 * coef e.1 k).sum = 0

instance (c : NoJoinCert) : Decidable c.Valid := by unfold NoJoinCert.Valid; infer_instance

lemma dep_sum_eq (l : List (Fin 21 × ℤ × ℕ)) (z : Vec 5) :
    (l.map fun e => (e.2.2 : ℝ) * ((e.2.1 : ℝ) * L e.1 z)).sum =
      dotR (fun k => (l.map fun e => (e.2.2 : ℤ) * e.2.1 * coef e.1 k).sum) z := by
  induction l with
  | nil => simp [dotR]
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp only [dotR, L_apply]
    push_cast
    ring

/-- Soundness of no-join certificates. -/
theorem NoJoinCert.obstructed {c : NoJoinCert} (h : c.Valid) : Obstructed (toR c.b) := by
  obtain ⟨hb, hp, hq, hu, hv, hpu, hqu, hpv, hqv, hne, hdep, hsum⟩ := h
  refine ⟨toR c.p, toR c.q, toR c.u, toR c.v, generic_toR.2 hp, generic_toR.2 hq,
    generic_toR.2 hu, generic_toR.2 hv, leB_toR.2 hpu, leB_toR.2 hqu, leB_toR.2 hpv,
    leB_toR.2 hqv, ?_⟩
  intro z hz hpz hqz hzu hzv
  have hpos : ∀ x ∈ c.dep.map (fun e => (e.2.2 : ℝ) * ((e.2.1 : ℝ) * L e.1 z)), 0 < x := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hw, hcase⟩ := hdep e he
    have hw' : (0 : ℝ) < e.2.2 := by exact_mod_cast hw
    refine mul_pos hw' ?_
    have hβ : L e.1 (toR c.b) = (dotZ (coef e.1) c.b : ℝ) := by simp [dotR_toR]
    rcases hcase with ⟨hsep, hs⟩ | ⟨hnsep, hs⟩
    · have hsepz : L e.1 (toR c.b) * L e.1 z < 0 := by
        rcases hsep with h1 | h1
        · exact hpz e.1 (sepI_toR.2 h1)
        · exact hqz e.1 (sepI_toR.2 h1)
      have hs' : (e.2.1 : ℝ) * L e.1 (toR c.b) < 0 := by rw [hβ]; exact_mod_cast hs
      exact sign_aux1 hs' hsepz
    · have hnz : ¬ (L e.1 (toR c.b) * L e.1 z < 0) := by
        rcases hnsep with h1 | h1
        · exact fun hz' => h1 (sepI_toR.1 (hzu e.1 hz'))
        · exact fun hz' => h1 (sepI_toR.1 (hzv e.1 hz'))
      have hs' : 0 < (e.2.1 : ℝ) * L e.1 (toR c.b) := by rw [hβ]; exact_mod_cast hs
      exact sign_aux2 hs' hnz (hz e.1)
  have hsum_pos := List.sum_pos _ hpos (by simpa using hne)
  rw [dep_sum_eq] at hsum_pos
  have h0 : (fun k => (c.dep.map fun e => (e.2.2 : ℤ) * e.2.1 * coef e.1 k).sum) =
      fun _ => 0 := funext hsum
  rw [h0] at hsum_pos
  simp [dotR] at hsum_pos

/-! ### Sector certificates -/

/-- Rows `0‥4`: the "gap" functionals `y₀, y₁ - y₀, …, y₄ - y₃`. -/
def gapRow : ℕ → Fin 5 → ℤ
  | 0 => ![1, 0, 0, 0, 0]
  | 1 => ![-1, 1, 0, 0, 0]
  | 2 => ![0, -1, 1, 0, 0]
  | 3 => ![0, 0, -1, 1, 0]
  | 4 => ![0, 0, 0, -1, 1]
  | _ => fun _ => 0

/-- Row `j` of the sector system for the sign pattern `pat` of the six varying forms. -/
def sectorRow (vary : Fin 6 → Fin 21) (pat : Fin 6 → Bool) (j : ℕ) : Fin 5 → ℤ :=
  if j < 5 then gapRow j
  else if h : j - 5 < 6 then fun k => sgnZ (pat ⟨j - 5, h⟩) * coef (vary ⟨j - 5, h⟩) k
  else fun _ => 0

/-- The sign pattern encoded by the integer `cfg` (bit `t` = sign of varying form `t`). -/
def patOf (cfg : ℕ) (t : Fin 6) : Bool := cfg.testBit t.val

/-- A certificate that the pattern `cfg` is infeasible on the closed sector: a nonnegative
combination of the rows (rows `1‥4` are `≥ 0`, rows `0` and `5‥10` are `> 0`) vanishing
identically, with some strict row of positive weight. -/
def SectorCertValid (vary : Fin 6 → Fin 21) (cfg : ℕ) (ws : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ ws, 0 < e.2 ∧ e.1 < 11) ∧ (∃ e ∈ ws, e.1 = 0 ∨ 5 ≤ e.1) ∧
  ∀ k : Fin 5, (ws.map fun e => (e.2 : ℤ) * sectorRow vary (patOf cfg) e.1 k).sum = 0

instance (vary : Fin 6 → Fin 21) (cfg : ℕ) (ws : List (ℕ × ℕ)) :
    Decidable (SectorCertValid vary cfg ws) := by unfold SectorCertValid; infer_instance

/-- Sign pattern of an integer point on the six varying forms. -/
def patZ (vary : Fin 6 → Fin 21) (b : Fin 5 → ℤ) (t : Fin 6) : Bool :=
  decide (0 < dotZ (coef (vary t)) b)

/-- All suffix sums are `≥ 0` (the form is `≥ 0` on the closed sector). -/
def SuffixNonneg (c : Fin 5 → ℤ) : Prop :=
  0 ≤ c 4 ∧ 0 ≤ c 3 + c 4 ∧ 0 ≤ c 2 + c 3 + c 4 ∧ 0 ≤ c 1 + c 2 + c 3 + c 4 ∧
    0 ≤ c 0 + c 1 + c 2 + c 3 + c 4

/-- All suffix sums are `≤ 0` (the form is `≤ 0` on the closed sector). -/
def SuffixNonpos (c : Fin 5 → ℤ) : Prop :=
  c 4 ≤ 0 ∧ c 3 + c 4 ≤ 0 ∧ c 2 + c 3 + c 4 ≤ 0 ∧ c 1 + c 2 + c 3 + c 4 ≤ 0 ∧
    c 0 + c 1 + c 2 + c 3 + c 4 ≤ 0

instance (c : Fin 5 → ℤ) : Decidable (SuffixNonneg c) := by unfold SuffixNonneg; infer_instance
instance (c : Fin 5 → ℤ) : Decidable (SuffixNonpos c) := by unfold SuffixNonpos; infer_instance

/-- A base point whose sign on every non-varying form is the one forced on the sector. -/
def BaseOK (vary : Fin 6 → Fin 21) (b : Fin 5 → ℤ) : Prop :=
  GenericZ b ∧ ∀ i : Fin 21, (∃ t, vary t = i) ∨
    (SuffixNonneg (coef i) ∧ 0 < dotZ (coef i) b) ∨ (SuffixNonpos (coef i) ∧ dotZ (coef i) b < 0)

instance (vary : Fin 6 → Fin 21) (b : Fin 5 → ℤ) : Decidable (BaseOK vary b) := by
  unfold BaseOK; infer_instance

/-- The full sector check: every infeasibility certificate is valid, every base point is
correct, and each of the 64 sign patterns is either certified infeasible or realised by
a base point. -/
def SectorValid (vary : Fin 6 → Fin 21) (certs : List (ℕ × List (ℕ × ℕ)))
    (bases : List (Fin 5 → ℤ)) : Prop :=
  (∀ e ∈ certs, SectorCertValid vary e.1 e.2) ∧ (∀ b ∈ bases, BaseOK vary b) ∧
  ∀ a0 a1 a2 a3 a4 a5 : Bool,
    (∃ e ∈ certs, patOf e.1 = ![a0, a1, a2, a3, a4, a5]) ∨
    (∃ b ∈ bases, patZ vary b = ![a0, a1, a2, a3, a4, a5])

instance (vary : Fin 6 → Fin 21) (certs : List (ℕ × List (ℕ × ℕ))) (bases : List (Fin 5 → ℤ)) :
    Decidable (SectorValid vary certs bases) := by unfold SectorValid; infer_instance

/-- Abel summation: a form in terms of the gaps `y₀, y₁ - y₀, …`. -/
lemma dotR_abel (c : Fin 5 → ℤ) (y : Vec 5) :
    dotR c y = ((c 0 + c 1 + c 2 + c 3 + c 4 : ℤ) : ℝ) * y 0 +
      ((c 1 + c 2 + c 3 + c 4 : ℤ) : ℝ) * (y 1 - y 0) + ((c 2 + c 3 + c 4 : ℤ) : ℝ) * (y 2 - y 1) +
      ((c 3 + c 4 : ℤ) : ℝ) * (y 3 - y 2) + ((c 4 : ℤ) : ℝ) * (y 4 - y 3) := by
  simp only [dotR]
  push_cast
  ring

lemma dotR_nonneg_of_suffix {c : Fin 5 → ℤ} (hc : SuffixNonneg c) {y : Vec 5}
    (hy : SortedPos y) : 0 ≤ dotR c y := by
  obtain ⟨h4, h3, h2, h1, h0⟩ := hc
  obtain ⟨y0, y01, y12, y23, y34⟩ := hy
  rw [dotR_abel]
  have e0 : (0 : ℝ) ≤ ((c 0 + c 1 + c 2 + c 3 + c 4 : ℤ) : ℝ) := by exact_mod_cast h0
  have e1 : (0 : ℝ) ≤ ((c 1 + c 2 + c 3 + c 4 : ℤ) : ℝ) := by exact_mod_cast h1
  have e2 : (0 : ℝ) ≤ ((c 2 + c 3 + c 4 : ℤ) : ℝ) := by exact_mod_cast h2
  have e3 : (0 : ℝ) ≤ ((c 3 + c 4 : ℤ) : ℝ) := by exact_mod_cast h3
  have e4 : (0 : ℝ) ≤ ((c 4 : ℤ) : ℝ) := by exact_mod_cast h4
  have := mul_nonneg e0 y0.le
  have := mul_nonneg e1 (sub_nonneg.2 y01)
  have := mul_nonneg e2 (sub_nonneg.2 y12)
  have := mul_nonneg e3 (sub_nonneg.2 y23)
  have := mul_nonneg e4 (sub_nonneg.2 y34)
  linarith

lemma dotR_nonpos_of_suffix {c : Fin 5 → ℤ} (hc : SuffixNonpos c) {y : Vec 5}
    (hy : SortedPos y) : dotR c y ≤ 0 := by
  obtain ⟨h4, h3, h2, h1, h0⟩ := hc
  obtain ⟨y0, y01, y12, y23, y34⟩ := hy
  rw [dotR_abel]
  have e0 : ((c 0 + c 1 + c 2 + c 3 + c 4 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h0
  have e1 : ((c 1 + c 2 + c 3 + c 4 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h1
  have e2 : ((c 2 + c 3 + c 4 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h2
  have e3 : ((c 3 + c 4 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h3
  have e4 : ((c 4 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h4
  have := mul_nonpos_of_nonpos_of_nonneg e0 y0.le
  have := mul_nonpos_of_nonpos_of_nonneg e1 (sub_nonneg.2 y01)
  have := mul_nonpos_of_nonpos_of_nonneg e2 (sub_nonneg.2 y12)
  have := mul_nonpos_of_nonpos_of_nonneg e3 (sub_nonneg.2 y23)
  have := mul_nonpos_of_nonpos_of_nonneg e4 (sub_nonneg.2 y34)
  linarith

/-- Values of the sector rows at a generic point of the closed sector, for the sign
pattern of that point. -/
lemma sectorRow_val (vary : Fin 6 → Fin 21) {y : Vec 5} (hy : Generic y) (hs : SortedPos y)
    {j : ℕ} (hj : j < 11) :
    0 ≤ dotR (sectorRow vary (fun t => decide (0 < L (vary t) y)) j) y ∧
      (j = 0 ∨ 5 ≤ j → 0 < dotR (sectorRow vary (fun t => decide (0 < L (vary t) y)) j) y) := by
  obtain ⟨y0, y01, y12, y23, y34⟩ := hs
  have hform : ∀ t : Fin 6,
      0 < (sgnZ (decide (0 < L (vary t) y)) : ℝ) * L (vary t) y := by
    intro t
    by_cases h : 0 < L (vary t) y
    · rw [decide_eq_true h]
      simp only [sgnZ, ite_true, Int.cast_one, one_mul]
      exact h
    · have h' : L (vary t) y < 0 := lt_of_le_of_ne (not_lt.1 h) (hy _)
      rw [decide_eq_false h]
      simp only [sgnZ, Bool.false_eq_true, ite_false, Int.cast_neg, Int.cast_one]
      linarith
  have hrow : ∀ (t : Fin 6), dotR (fun k => sgnZ (decide (0 < L (vary t) y)) * coef (vary t) k) y =
      (sgnZ (decide (0 < L (vary t) y)) : ℝ) * L (vary t) y := by
    intro t
    simp only [dotR, L_apply]
    push_cast
    ring
  by_cases h5 : j < 5
  · interval_cases j <;> simp only [sectorRow, gapRow, dotR] <;> norm_num <;>
      first | (constructor <;> linarith) | linarith
  · have ht : j - 5 < 6 := by omega
    have hrw : sectorRow vary (fun t => decide (0 < L (vary t) y)) j = fun k =>
        sgnZ (decide (0 < L (vary ⟨j - 5, ht⟩) y)) * coef (vary ⟨j - 5, ht⟩) k := by
      simp only [sectorRow, if_neg h5, dif_pos ht]
    rw [hrw, hrow]
    exact ⟨(hform _).le, fun _ => hform _⟩

lemma sum_pos_of_nonneg_of_mem {l : List ℝ} (h : ∀ x ∈ l, 0 ≤ x) {a : ℝ} (ha : a ∈ l)
    (hpos : 0 < a) : 0 < l.sum :=
  lt_of_lt_of_le hpos (List.single_le_sum h a ha)

lemma sector_sum_eq (vary : Fin 6 → Fin 21) (pat : Fin 6 → Bool) (ws : List (ℕ × ℕ))
    (y : Vec 5) :
    (ws.map fun e => (e.2 : ℝ) * dotR (sectorRow vary pat e.1) y).sum =
      dotR (fun k => (ws.map fun e => (e.2 : ℤ) * sectorRow vary pat e.1 k).sum) y := by
  induction ws with
  | nil => simp [dotR]
  | cons e l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp only [dotR]
    push_cast
    ring

/-- Soundness of the sector check: every generic point of the closed sector has the
sign vector of one of the base points. -/
theorem sector_sound {vary : Fin 6 → Fin 21} {certs : List (ℕ × List (ℕ × ℕ))}
    {bases : List (Fin 5 → ℤ)} (hV : SectorValid vary certs bases) {y : Vec 5}
    (hy : Generic y) (hs : SortedPos y) : ∃ b ∈ bases, ∀ i, 0 < L i y * L i (toR b) := by
  obtain ⟨hcerts, hbases, hcov⟩ := hV
  set pat : Fin 6 → Bool := fun t => decide (0 < L (vary t) y) with hpatdef
  have hpat : ![pat 0, pat 1, pat 2, pat 3, pat 4, pat 5] = pat := by
    ext t; fin_cases t <;> rfl
  rcases hcov (pat 0) (pat 1) (pat 2) (pat 3) (pat 4) (pat 5) with ⟨e, he, hpe⟩ | ⟨b, hb, hpb⟩
  · exfalso
    rw [hpat] at hpe
    obtain ⟨hw, ⟨e0, he0, hstrict⟩, hsum⟩ := hcerts e he
    rw [hpe] at hsum
    have hnonneg : ∀ x ∈ e.2.map (fun f => (f.2 : ℝ) * dotR (sectorRow vary pat f.1) y),
        0 ≤ x := by
      intro x hx
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
      exact mul_nonneg (by positivity) (sectorRow_val vary hy hs (hw f hf).2).1
    have hpos : 0 < (e0.2 : ℝ) * dotR (sectorRow vary pat e0.1) y := by
      have hw0 : (0 : ℝ) < e0.2 := by exact_mod_cast (hw e0 he0).1
      exact mul_pos hw0 ((sectorRow_val vary hy hs (hw e0 he0).2).2 hstrict)
    have htot := sum_pos_of_nonneg_of_mem hnonneg (List.mem_map_of_mem he0) hpos
    rw [sector_sum_eq] at htot
    have h0 : (fun k => (e.2.map fun f => (f.2 : ℤ) * sectorRow vary pat f.1 k).sum) =
        fun _ => 0 := funext hsum
    rw [h0] at htot
    simp [dotR] at htot
  · refine ⟨b, hb, fun i => ?_⟩
    obtain ⟨hbgen, hbi⟩ := hbases b hb
    have hLb : L i (toR b) = (dotZ (coef i) b : ℝ) := by simp [dotR_toR]
    have hbne : (dotZ (coef i) b : ℝ) ≠ 0 := by exact_mod_cast hbgen i
    rcases hbi i with ⟨t, rfl⟩ | ⟨hsuf, hpos⟩ | ⟨hsuf, hneg⟩
    · have ht := congrFun hpb t
      rw [hpat] at ht
      simp only [patZ, hpatdef] at ht
      rw [hLb]
      have hiff : (0 < dotZ (coef (vary t)) b) ↔ 0 < L (vary t) y := decide_eq_decide.1 ht
      rcases lt_or_gt_of_ne (hy (vary t)) with hl | hl
      · have hb' : ¬ (0 < dotZ (coef (vary t)) b) := fun h => absurd (hiff.1 h) (not_lt.2 hl.le)
        have hb'' : (dotZ (coef (vary t)) b : ℝ) < 0 := by
          have := lt_of_le_of_ne (not_lt.1 hb') (hbgen _)
          exact_mod_cast this
        exact mul_pos_of_neg_of_neg hl hb''
      · have hb'' : (0 : ℝ) < dotZ (coef (vary t)) b := by exact_mod_cast hiff.2 hl
        exact mul_pos hl hb''
    · have h1 : 0 ≤ L i y := dotR_nonneg_of_suffix hsuf hs
      have h2 : 0 < L i y := lt_of_le_of_ne h1 (hy i).symm
      rw [hLb]
      exact mul_pos h2 (by exact_mod_cast hpos)
    · have h1 : L i y ≤ 0 := dotR_nonpos_of_suffix hsuf hs
      have h2 : L i y < 0 := lt_of_le_of_ne h1 (hy i)
      rw [hLb]
      exact mul_pos_of_neg_of_neg h2 (by exact_mod_cast hneg)

end H5
