import SPR.N7.LastWordFlatHeights
import SPR.N7.LastWordEarlyRootDistance
import SPR.N7.LastWordOriginalSourceReadouts

/-!
# Interpolation of the same residual distance at the three actual poles

The signed upper cubic and the product of the two late factors
agree with one quadratic distance interpolant at all three poles.
The resulting affine quotient keeps the second divided difference
as its actual linear coefficient.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

/-- The signed upper cubic uses all three actual lower-source contacts. -/
noncomputable def lastWordEvenUpperCubic (s a f : ℝ) : ℝ[X] :=
  (X - C s) * (X - C a) * (C f - X)

/-- The connecting affine distance and its exact second divided difference. -/
noncomputable def lastWordEvenDistanceLinear (x y Sx Sy : ℝ) : ℝ[X] :=
  C Sx + C ((Sy - Sx) / (y - x)) * (X - C x)

/-- The unique degree-at-most-two distance interpolant at the genuine poles. -/
noncomputable def lastWordEvenDistanceQuadratic (x y z Sx Sy Sz : ℝ) : ℝ[X] :=
  lastWordEvenDistanceLinear x y Sx Sy +
    C (((Sz - Sy) / (z - y) - (Sy - Sx) / (y - x)) / (z - x)) * (X - C x) * (X - C y)

/-- The first two readings recover the same values, and the third
uses the exact difference of the two secants. -/
theorem lastWordEvenDistanceQuadratic_eval {x y z Sx Sy Sz : ℝ}
    (hxy : x < y) (hyz : y < z) :
    let J := lastWordEvenDistanceQuadratic x y z Sx Sy Sz
    J.eval x = Sx ∧ J.eval y = Sy ∧ J.eval z = Sz := by
  let J := lastWordEvenDistanceQuadratic x y z Sx Sy Sz
  refine ⟨?_, ?_, ?_⟩
  · simp [J, lastWordEvenDistanceQuadratic, lastWordEvenDistanceLinear]
  · simp only [J, lastWordEvenDistanceQuadratic, lastWordEvenDistanceLinear,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, add_zero]
    field_simp [(sub_pos.mpr hxy).ne']
    ring
  · simp only [J, lastWordEvenDistanceQuadratic, lastWordEvenDistanceLinear,
      eval_add, eval_mul, eval_sub, eval_X, eval_C]
    field_simp [(sub_pos.mpr hxy).ne', (sub_pos.mpr hyz).ne',
      (sub_pos.mpr (hxy.trans hyz)).ne']
    ring

/-- The normalization of the true contact factors gives the affine
remainder and keeps the real second divided difference exactly. -/
theorem lastWordEven_distance_decomposition {x y z s a d e f Sx Sy Sz : ℝ}
    (hxy : x < y) (hyz : y < z)
    (hPₓ : (x - s) * (x - a) * (f - x) = (x - d) * (x - e) * Sx)
    (hPᵧ : (y - s) * (y - a) * (f - y) = (y - d) * (y - e) * Sy)
    (hP_z : (z - s) * (z - a) * (f - z) = (z - d) * (z - e) * Sz) :
    let P := lastWordEvenUpperCubic s a f
    let D := (X - C d) * (X - C e)
    let B := sourceTriple x y z
    let J := lastWordEvenDistanceQuadratic x y z Sx Sy Sz
    let j := ((Sz - Sy) / (z - y) - (Sy - Sx) / (y - x)) / (z - x)
    ∃ Q : ℝ[X], Q.natDegree ≤ 1 ∧ Q.coeff 1 = j ∧ P = D * J + B * Q := by
  let P := lastWordEvenUpperCubic s a f
  let D : ℝ[X] := (X - C d) * (X - C e)
  let B := sourceTriple x y z
  let J := lastWordEvenDistanceQuadratic x y z Sx Sy Sz
  let v : Fin 3 → ℝ := ![x, y, z]
  let j := ((Sz - Sy) / (z - y) - (Sy - Sx) / (y - x)) / (z - x)
  let R := P - D * J
  have hv : Function.Injective v := by
    apply StrictMono.injective
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hxy
    · exact hyz
  have hD : D.natDegree = 2 := by
    unfold D
    rw [(monic_X_sub_C _).natDegree_mul (monic_X_sub_C _)]
    simp
  have hJ : J.natDegree ≤ 2 := by unfold J lastWordEvenDistanceQuadratic lastWordEvenDistanceLinear; compute_degree
  have hP : P.natDegree ≤ 3 := by unfold P lastWordEvenUpperCubic; compute_degree
  have hR : R.natDegree ≤ 4 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (hP.trans (by decide)) ((natDegree_mul_le : (D * J).natDegree ≤ D.natDegree + J.natDegree).trans (by omega))
  obtain ⟨hJₓ, hJᵧ, hJ_z⟩ := lastWordEvenDistanceQuadratic_eval (Sx := Sx) (Sy := Sy) (Sz := Sz) hxy hyz
  have hzero (i : Fin 3) : R.eval (v i) = 0 := by
    have he (t : ℝ) :
        R.eval t = (t - s) * (t - a) * (f - t) - (t - d) * (t - e) * J.eval t := by
      simp only [R, P, D, lastWordEvenUpperCubic, eval_sub, eval_mul, eval_C, eval_X, mul_assoc]
    rw [he]
    fin_cases i
    · change _ - _ * J.eval x = 0
      rw [hJₓ]
      exact sub_eq_zero.mpr hPₓ
    · change _ - _ * J.eval y = 0
      rw [hJᵧ]
      exact sub_eq_zero.mpr hPᵧ
    · change _ - _ * J.eval z = 0
      rw [hJ_z]
      exact sub_eq_zero.mpr hP_z
  obtain ⟨q, hq⟩ := nodeProduct_dvd hv hzero
  have hN : (nodeProduct v).natDegree = 3 := by simp [nodeProduct_degree]
  have hqd : q.natDegree ≤ 1 := by
    by_cases hq₀ : q = 0
    · simp [hq₀]
    rw [hq, natDegree_mul (nodeProduct_monic _).ne_zero hq₀, hN] at hR
    omega
  let Q := -q
  have hB : B = -nodeProduct v := by
    unfold B
    rw [sourceTriple_factors, sourceTriple_lc, map_neg, C_1, neg_mul, one_mul]
  have hshape : P = D * J + B * Q := by
    rw [hB]
    unfold Q
    rw [neg_mul_neg]
    rw [← hq]
    unfold R
    ring
  have hQd : Q.natDegree ≤ 1 := by simpa [Q] using hqd
  have hJtop : J.coeff 2 = j := by
    have he : J = lastWordEvenDistanceLinear x y Sx Sy + C j * ((X - C x) * (X - C y)) := by
      unfold J lastWordEvenDistanceQuadratic j
      ring
    rw [he, coeff_add, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (by unfold lastWordEvenDistanceLinear; compute_degree <;> decide)]
    have htop : ((X - C x) * (X - C y) : ℝ[X]).coeff 2 = 1 := by
      simp only [sub_mul, mul_sub, coeff_sub, coeff_mul_C, coeff_C_mul, coeff_X]
      norm_num [show (X : ℝ[X]) * X = X ^ 2 from (pow_two X).symm, coeff_X_pow, coeff_C]
    rw [htop, mul_one, zero_add]
  have hDtop : D.coeff 2 = 1 := by
    have hm : D.Monic := (monic_X_sub_C _).mul (monic_X_sub_C _)
    exact (congrArg D.coeff hD).symm.trans hm.leadingCoeff
  have hBd : B.natDegree = 3 := by
    rw [hB, natDegree_neg, hN]
  have hBtop : B.coeff 3 = -1 := (congrArg B.coeff hBd).symm.trans (sourceTriple_lc _ _ _)
  have hread := congrArg (fun F : ℝ[X] ↦ F.coeff 4) hshape
  dsimp only at hread
  rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt (by decide)), coeff_add,
    show (D * J).coeff 4 = D.coeff 2 * J.coeff 2 from coeff_mul_add_eq_of_natDegree_le hD.le hJ,
    show (B * Q).coeff 4 = B.coeff 3 * Q.coeff 1 from coeff_mul_add_eq_of_natDegree_le hBd.le hQd,
    hJtop, hDtop, hBtop] at hread
  exact ⟨Q, hQd, by linarith only [hread], hshape⟩

end SPR.N7
