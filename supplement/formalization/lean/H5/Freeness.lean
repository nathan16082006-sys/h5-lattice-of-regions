import H5.FreenessData
import H5.Saito

/-!
# Freeness of `H₅`

Basis of `D(H₅)` (Saito's criterion, `BEZ.saito_free`):
* `θ₀` : the Euler derivation `∑ xₖ ∂ₖ`;
* `θ_{j+1}` (`j = 0‥3`) : `xₖ ↦ xₖ · quad j k` for `k ≤ 3`, `x₄ ↦ 0`, where
  `quad j k = ∑_{a ≤ b} thetaTbl j k (a,b) · x_a² x_b²` (Astra's integer coefficients).

Checked in Lean:
* membership in `D(H₅)`: coordinate hyperplanes by the factor `xₖ`; the 16 hyperplanes
  `∑ εₖ xₖ = 0` from one explicit polynomial identity per derivation
  (`(x₀+⋯+x₄) · quotⱼ = ∑ₖ xₖ · quad j k`) transported by the substitution `xₖ ↦ εₖ xₖ`,
  which fixes every `quad j k` (a polynomial in the squares);
* `deg det M ≤ 1 + 5 + 5 + 5 + 5 = 21 = |H₅|`;
* `det M ≠ 0` (its value at `(1,1,1,1,1)` is `-524880`).
-/

open MvPolynomial BEZ

namespace H5

/-- `quad j k = ∑_{a ≤ b} thetaTbl j k (a,b) · x_a² · x_b²`. -/
noncomputable def quad (j : Fin 4) (k : Fin 4) : Poly 5 :=
  ∑ p : Fin 15, (thetaTbl j k p : Poly 5) * X (pairA p) ^ 2 * X (pairB p) ^ 2

/-- Coordinates of `θ_{j+1}`: `xₖ · quad j k` for `k ≤ 3`, and `0` for `k = 4`. -/
noncomputable def comp (j : Fin 4) (k : Fin 5) : Poly 5 :=
  if h : k.val < 4 then X k * quad j ⟨k.val, h⟩ else 0

/-- The Euler derivation. -/
noncomputable def euler : Derivation ℝ (Poly 5) (Poly 5) := mkDerivation ℝ fun k => X k

/-- The five derivations. -/
noncomputable def theta : Fin 5 → Derivation ℝ (Poly 5) (Poly 5) :=
  Fin.cons euler fun j => mkDerivation ℝ (comp j)

lemma theta_zero_X (k : Fin 5) : theta 0 (X k) = X k := by
  simp [theta, euler, mkDerivation_X]

lemma theta_succ_X (j : Fin 4) (k : Fin 5) : theta j.succ (X k) = comp j k := by
  simp [theta, mkDerivation_X]

lemma comp_0 (j : Fin 4) : comp j 0 = X 0 * quad j 0 := rfl
lemma comp_1 (j : Fin 4) : comp j 1 = X 1 * quad j 1 := rfl
lemma comp_2 (j : Fin 4) : comp j 2 = X 2 * quad j 2 := rfl
lemma comp_3 (j : Fin 4) : comp j 3 = X 3 * quad j 3 := rfl
lemma comp_4 (j : Fin 4) : comp j 4 = 0 := rfl

/-! ### Degree bound -/

lemma totalDegree_intCast (c : ℤ) : (c : Poly 5).totalDegree = 0 := by
  rw [← map_intCast (C : ℝ →+* Poly 5)]
  exact totalDegree_C _

lemma totalDegree_quad (j k : Fin 4) : (quad j k).totalDegree ≤ 4 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ => ?_)
  have h1 := totalDegree_mul ((thetaTbl j k p : Poly 5) * X (pairA p) ^ 2) (X (pairB p) ^ 2)
  have h2 := totalDegree_mul (thetaTbl j k p : Poly 5) (X (pairA p) ^ 2)
  rw [totalDegree_intCast, totalDegree_X_pow] at h2
  rw [totalDegree_X_pow] at h1
  omega

lemma totalDegree_comp (j : Fin 4) (k : Fin 5) : (comp j k).totalDegree ≤ 5 := by
  unfold comp
  split_ifs with h
  · have h1 := totalDegree_mul (X k : Poly 5) (quad j ⟨k.val, h⟩)
    rw [totalDegree_X] at h1
    have := totalDegree_quad j ⟨k.val, h⟩
    omega
  · simp

lemma totalDegree_det_theta : (derivMatrix theta).det.totalDegree ≤ 21 := by
  have h := totalDegree_det_le (derivMatrix theta) (fun j => if j = 0 then 1 else 5) (by
    intro k j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [derivMatrix, Matrix.of_apply, theta_zero_X, totalDegree_X]
      simp
    · simp only [derivMatrix, Matrix.of_apply, theta_succ_X, Fin.succ_ne_zero, if_false]
      exact totalDegree_comp j k)
  simpa [Fin.sum_univ_five] using h

/-! ### Membership in `D(H₅)` -/

/-- The quotients, indexed by the derivation. -/
noncomputable def quot : Fin 4 → Poly 5 :=
  ![polyOfTerms quotTerms0, polyOfTerms quotTerms1, polyOfTerms quotTerms2, polyOfTerms quotTerms3]

set_option maxHeartbeats 4000000 in
/-- The four basic polynomial identities (checked by `ring`). -/
theorem base_identity (j : Fin 4) :
    (X 0 + X 1 + X 2 + X 3 + X 4) * quot j =
      X 0 * quad j 0 + X 1 * quad j 1 + X 2 * quad j 2 + X 3 * quad j 3 := by
  fin_cases j <;>
  · simp only [quot, quad, polyOfTerms, quotTerms0, quotTerms1, quotTerms2, quotTerms3,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.sum_univ_succ,
      Fin.sum_univ_zero, thetaTbl, pairA, pairB, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Matrix.cons_val_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue]
    push_cast
    ring

/-- The substitution `xₖ ↦ εₖ xₖ`. -/
noncomputable def signSubst (ε : Fin 5 → ℤ) : Poly 5 →ₐ[ℝ] Poly 5 :=
  aeval fun k => ((ε k : ℤ) : Poly 5) * X k

lemma signSubst_X (ε : Fin 5 → ℤ) (k : Fin 5) : signSubst ε (X k) = (ε k : Poly 5) * X k := by
  simp [signSubst]

lemma signSubst_X_sq {ε : Fin 5 → ℤ} (hε : IsSign ε) (k : Fin 5) :
    signSubst ε (X k ^ 2) = X k ^ 2 := by
  rw [map_pow, signSubst_X]
  rcases hε k with h | h <;> simp [h, mul_pow]

lemma signSubst_quad {ε : Fin 5 → ℤ} (hε : IsSign ε) (j k : Fin 4) :
    signSubst ε (quad j k) = quad j k := by
  simp only [quad, map_sum, map_mul, map_intCast, signSubst_X_sq hε]

lemma signed_dvd {ε : Fin 5 → ℤ} (hε : IsSign ε) (j : Fin 4) :
    ((ε 0 : Poly 5) * X 0 + (ε 1 : Poly 5) * X 1 + (ε 2 : Poly 5) * X 2 + (ε 3 : Poly 5) * X 3 +
        (ε 4 : Poly 5) * X 4) ∣
      (ε 0 : Poly 5) * X 0 * quad j 0 + (ε 1 : Poly 5) * X 1 * quad j 1 +
        (ε 2 : Poly 5) * X 2 * quad j 2 + (ε 3 : Poly 5) * X 3 * quad j 3 := by
  have h := congrArg (signSubst ε) (base_identity j)
  simp only [map_add, map_mul, signSubst_X, signSubst_quad hε] at h
  exact ⟨_, h.symm⟩

lemma linPoly_L (i : Fin 21) : linPoly (L i) = ∑ k, (coef i k : Poly 5) * X k := by
  simp only [linPoly, L_single, map_intCast]

lemma theta_mem (j : Fin 5) : theta j ∈ arrangement.logDerivations := by
  apply mem_logDerivations_of_presentation presentation
  intro i
  change linPoly (L i) ∣ theta j (linPoly (L i))
  rw [deriv_linPoly]
  simp only [L_single, map_intCast]
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [theta_zero_X]
    rw [linPoly_L]
  · simp only [theta_succ_X]
    rcases coef_cases i with hi | ⟨k0, hk0⟩
    · rw [linPoly_L, Fin.sum_univ_five, Fin.sum_univ_five, comp_0, comp_1, comp_2, comp_3,
        comp_4, mul_zero, add_zero]
      have := signed_dvd (ε := coef i) hi j
      simpa only [mul_assoc] using this
    · have hlin : linPoly (L i) = X k0 := by
        rw [linPoly_L]
        simp [hk0]
      rw [hlin]
      simp only [hk0, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      unfold comp
      split_ifs
      · exact dvd_mul_right _ _
      · exact dvd_zero _

/-! ### Nonvanishing of the determinant -/

/-- Kernel check: `evalMat * evalAdj = evalDet • 1`. -/
theorem evalMat_mul_evalAdj : evalMat * evalAdj = Matrix.diagonal fun _ => evalDet := by
  decide +kernel

lemma evalMat_det_ne_zero : evalMat.det ≠ 0 := by
  intro h
  have := congrArg Matrix.det evalMat_mul_evalAdj
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_diagonal] at this
  norm_num [Fin.prod_univ_five, evalDet] at this

lemma theta_one_X (k : Fin 5) : theta 1 (X k) = comp 0 k := theta_succ_X 0 k
lemma theta_two_X (k : Fin 5) : theta 2 (X k) = comp 1 k := theta_succ_X 1 k
lemma theta_three_X (k : Fin 5) : theta 3 (X k) = comp 2 k := theta_succ_X 2 k
lemma theta_four_X (k : Fin 5) : theta 4 (X k) = comp 3 k := theta_succ_X 3 k

set_option maxHeartbeats 4000000 in
/-- The matrix `[θⱼ(xₖ)]` evaluated at `(1,1,1,1,1)` is `evalMat`. -/
lemma eval_derivMatrix :
    (eval (fun _ => (1 : ℝ))).mapMatrix (derivMatrix theta) = evalMat.map (Int.cast : ℤ → ℝ) := by
  ext k j
  fin_cases k <;> fin_cases j <;>
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, derivMatrix, Matrix.of_apply,
      theta_zero_X, theta_one_X, theta_two_X, theta_three_X, theta_four_X, comp_0, comp_1, comp_2,
      comp_3, comp_4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    norm_num [quad, evalMat, thetaTbl, pairA, pairB, Fin.sum_univ_succ]

theorem det_theta_ne_zero : (derivMatrix theta).det ≠ 0 := by
  intro h
  have h1 := RingHom.map_det (eval (fun _ => (1 : ℝ))) (derivMatrix theta)
  rw [h, map_zero, eval_derivMatrix] at h1
  have h2 := RingHom.map_det (Int.castRingHom ℝ) evalMat
  simp only [RingHom.mapMatrix_apply, Int.coe_castRingHom] at h2
  rw [← h2] at h1
  exact evalMat_det_ne_zero (by exact_mod_cast h1.symm)

/-! ### Freeness -/

/-- **`H₅` is free** (Saito's criterion with the explicit basis `theta`). -/
theorem isFree : arrangement.IsFree :=
  saito_free presentation theta theta_mem det_theta_ne_zero (by
    simpa using totalDegree_det_theta)

end H5
