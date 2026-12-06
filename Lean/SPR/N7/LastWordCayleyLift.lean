import Mathlib.Analysis.SpecialFunctions.Sqrt
import SPR.General.RadiusBound.PartialFractions
import Mathlib.Tactic

/-!
# The exact two sheets of the lower positive-definite spectrum

A single normalized positive-definite residual gives an ordinary
sextic after the positive Cayley substitution. Both evaluation
sheets share the same original frequency. The three genuine
reference roots divide the same sextic.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound Set

/-- The positive Cayley parameter of one original squared frequency. -/
noncomputable def lastWordCayleyCoordinate (A t : ℝ) : ℝ :=
  (t - A + Real.sqrt ((t - A) ^ 2 + 4)) / 2

/-- The original squared frequency expressed in the real sheet parameter. -/
noncomputable def lastWordCayleyFrequency (A q : ℝ) : ℝ := A + q - q⁻¹

/-- The inverse coordinate is explicitly positive at every real reading. -/
theorem lastWordCayleyCoordinate_pos (A t : ℝ) : 0 < lastWordCayleyCoordinate A t := by
  have hS : Real.sqrt ((t - A) ^ 2 + 4) ^ 2 = (t - A) ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  have hin : |t - A| < Real.sqrt ((t - A) ^ 2 + 4) := by
    apply (sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs, hS]
    linarith
  unfold lastWordCayleyCoordinate
  linarith only [(abs_lt.mp hin).1]

/-- The exact lifted parameter recovers the same original squared frequency. -/
theorem lastWordCayleyFrequency_coordinate (A t : ℝ) :
    lastWordCayleyFrequency A (lastWordCayleyCoordinate A t) = t := by
  let q := lastWordCayleyCoordinate A t
  have hq : 0 < q := lastWordCayleyCoordinate_pos A t
  have hs : Real.sqrt ((t - A) ^ 2 + 4) ^ 2 = (t - A) ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  change A + q - q⁻¹ = t
  have he : (A + q - t) * q = 1 := by
    unfold q lastWordCayleyCoordinate
    linear_combination hs / 4
  apply mul_right_cancel₀ hq.ne'
  rw [sub_mul, inv_mul_cancel₀ hq.ne']
  linear_combination he

/-- The positive Cayley substitution preserves strict root order. -/
theorem lastWordCayleyFrequency_strictMono (A : ℝ) :
    StrictMonoOn (lastWordCayleyFrequency A) (Ioi 0) := by
  intro q hq v hv hqv
  have hi := (inv_lt_inv₀ hv hq).mpr hqv
  unfold lastWordCayleyFrequency
  linarith only [hi, hqv]

/-- Strict frequency order gives strict order of the positive parameters. -/
theorem lastWordCayleyCoordinate_strictMono (A : ℝ) :
    StrictMono (lastWordCayleyCoordinate A) := by
  intro s t hst
  by_contra! hcontra
  have h := (lastWordCayleyFrequency_strictMono A).monotoneOn
    (lastWordCayleyCoordinate_pos A t) (lastWordCayleyCoordinate_pos A s) hcontra
  rw [lastWordCayleyFrequency_coordinate, lastWordCayleyFrequency_coordinate] at h
  exact hst.not_ge h

/-- An ordinary affine frequency factor multiplied through by the sheet parameter. -/
noncomputable def lastWordCayleyFactor (A a : ℝ) : ℝ[X] :=
  X ^ 2 + (C (A - a) * X - 1)

/-- The ordinary quadratic has a fixed monic top term. -/
theorem lastWordCayleyFactor_monic (A a : ℝ) : (lastWordCayleyFactor A a).Monic := by
  unfold lastWordCayleyFactor
  apply monic_X_pow_add
  have h : (C (A - a) * X - 1 : ℝ[X]).natDegree ≤ 1 := by compute_degree
  exact degree_le_natDegree.trans_lt (by exact_mod_cast (show _ ≤ 1 from h) |>.trans_lt (by norm_num))

/-- The ordinary quadratic has degree two even when the linear term vanishes. -/
theorem lastWordCayleyFactor_degree (A a : ℝ) : (lastWordCayleyFactor A a).natDegree = 2 := by
  unfold lastWordCayleyFactor
  have h : (C (A - a) * X - 1 : ℝ[X]).natDegree ≤ 1 := by compute_degree
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simpa using h.trans_lt (by decide : 1 < 2)

/-- Evaluation of the homogeneous lift, with the exact positive multiplier. -/
theorem lastWordCayleyFactor_eval (A a : ℝ) {q : ℝ} (hq : q ≠ 0) :
    (lastWordCayleyFactor A a).eval q = q * (lastWordCayleyFrequency A q - a) := by
  simp only [lastWordCayleyFactor, eval_sub, eval_one, eval_add, eval_mul, eval_pow,
    eval_X, eval_C, lastWordCayleyFrequency]
  field_simp [hq]
  ring

/-- The two original lower spectra determine one actual sextic lift. -/
noncomputable def lastWordCayleySextic (A s a d e f k : ℝ) : ℝ[X] :=
  -(lastWordCayleyFactor A s * lastWordCayleyFactor A a * lastWordCayleyFactor A f) -
    C k * ((X ^ 2 + 1) * lastWordCayleyFactor A d * lastWordCayleyFactor A e)

/-- The exact two-sheet evaluation retains the same frequency and both contact products. -/
theorem lastWordCayleySextic_eval (A s a d e f k : ℝ) {q : ℝ} (hq : q ≠ 0) :
    let t := lastWordCayleyFrequency A q
    (lastWordCayleySextic A s a d e f k).eval q =
      q ^ 3 * (-(t - s) * (t - a) * (t - f) - k * (t - d) * (t - e) * (q + q⁻¹)) := by
  let t := lastWordCayleyFrequency A q
  simp only [lastWordCayleySextic, eval_sub, eval_neg, eval_mul, eval_C, eval_add, eval_pow,
    eval_X, eval_one, lastWordCayleyFactor_eval _ _ hq]
  change -((q * (t - s)) * (q * (t - a)) * (q * (t - f))) -
    k * ((q ^ 2 + 1) * (q * (t - d)) * (q * (t - e))) = _
  have he : q * (q + q⁻¹) = q ^ 2 + 1 := by
    rw [mul_add, mul_inv_cancel₀ hq, pow_two]
  calc
    _ = q ^ 3 * (-(t - s) * (t - a) * (t - f)) -
        k * (q ^ 2 + 1) * q ^ 2 * (t - d) * (t - e) := by ring
    _ = _ := by rw [← he]; ring

/-- The physical leading gain determines exactly the highest
coefficient of this ordinary sextic. -/
theorem lastWordCayleySextic_top (A s a d e f k : ℝ) :
    (lastWordCayleySextic A s a d e f k).natDegree ≤ 6 ∧
      (lastWordCayleySextic A s a d e f k).coeff 6 = -(1 + k) := by
  let L := lastWordCayleyFactor A s * lastWordCayleyFactor A a * lastWordCayleyFactor A f
  let R := (X ^ 2 + 1) * lastWordCayleyFactor A d * lastWordCayleyFactor A e
  have hLm : L.Monic := ((lastWordCayleyFactor_monic _ _).mul
    (lastWordCayleyFactor_monic _ _)).mul (lastWordCayleyFactor_monic _ _)
  have hX : (X ^ 2 + 1 : ℝ[X]).Monic := by
    simpa only [map_one] using (monic_X_pow_add_C (1 : ℝ) (by decide : 2 ≠ 0))
  have hRm : R.Monic := (hX.mul (lastWordCayleyFactor_monic _ _)).mul
    (lastWordCayleyFactor_monic _ _)
  have hLd : L.natDegree = 6 := by
    unfold L
    rw [natDegree_mul ((lastWordCayleyFactor_monic _ _).mul
      (lastWordCayleyFactor_monic _ _)).ne_zero (lastWordCayleyFactor_monic _ _).ne_zero,
      natDegree_mul (lastWordCayleyFactor_monic _ _).ne_zero (lastWordCayleyFactor_monic _ _).ne_zero,
      lastWordCayleyFactor_degree, lastWordCayleyFactor_degree, lastWordCayleyFactor_degree]
  have hRd : R.natDegree = 6 := by
    unfold R
    rw [natDegree_mul (hX.mul (lastWordCayleyFactor_monic _ _)).ne_zero
      (lastWordCayleyFactor_monic _ _).ne_zero,
      natDegree_mul hX.ne_zero (lastWordCayleyFactor_monic _ _).ne_zero,
      lastWordCayleyFactor_degree, lastWordCayleyFactor_degree]
    have hXd : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by
      simpa only [map_one] using (natDegree_X_pow_add_C (R := ℝ) (n := 2) (r := 1))
    rw [hXd]
  change (-L - C k * R).natDegree ≤ 6 ∧ (-L - C k * R).coeff 6 = _
  constructor
  · exact (natDegree_sub_le _ _).trans (max_le (by rw [natDegree_neg, hLd])
      ((natDegree_C_mul_le _ _).trans hRd.le))
  · have hl : L.coeff 6 = 1 := hLd ▸ hLm.coeff_natDegree
    have hr : R.coeff 6 = 1 := hRd ▸ hRm.coeff_natDegree
    rw [coeff_sub, coeff_neg, coeff_C_mul, hl, hr]
    ring

/-- The three actual reference zeros leave a monic cubic factor
after extracting the one fixed leading multiplier. -/
theorem lastWordCayleySextic_factor {A s a d e f k : ℝ} (hk : 0 < k) {r : Fin 3 → ℝ}
    (hr : Function.Injective r) (hz : ∀ i, (lastWordCayleySextic A s a d e f k).eval (r i) = 0) :
    ∃ R : ℝ[X], R.Monic ∧ R.natDegree = 3 ∧
      lastWordCayleySextic A s a d e f k = C (-(1 + k)) * nodeProduct r * R := by
  let P := lastWordCayleySextic A s a d e f k
  obtain ⟨hd, hc⟩ := lastWordCayleySextic_top A s a d e f k
  have hscale : -(1 + k) ≠ 0 := (neg_lt_zero.mpr (by positivity : 0 < 1 + k)).ne
  have hPdeg : P.natDegree = 6 := by
    have hle := le_natDegree_of_ne_zero (hc.trans_ne hscale)
    exact le_antisymm hd hle
  obtain ⟨Q, hQ⟩ := nodeProduct_dvd hr hz
  change P = nodeProduct r * Q at hQ
  have hQ₀ : Q ≠ 0 := by
    intro he
    rw [hQ, he, mul_zero, natDegree_zero] at hPdeg
    exact (by decide : (0 : ℕ) ≠ 6) hPdeg
  have hQtop : Q.leadingCoeff = -(1 + k) := by
    have h := congrArg leadingCoeff hQ
    rw [leadingCoeff_mul, (nodeProduct_monic r).leadingCoeff, one_mul] at h
    change P.leadingCoeff = _ at h
    rw [← coeff_natDegree, hPdeg, hc] at h
    exact h.symm
  let R := C ((-(1 + k))⁻¹) * Q
  have hRm : R.Monic := by
    unfold R Monic
    rw [leadingCoeff_mul, leadingCoeff_C, hQtop, inv_mul_cancel₀ hscale]
  have hRdeg : R.natDegree = 3 := by
    have h := congrArg natDegree hQ
    rw [natDegree_mul (nodeProduct_monic r).ne_zero hQ₀,
      nodeProduct_degree, Fintype.card_fin, hPdeg] at h
    unfold R
    rw [natDegree_C_mul (inv_ne_zero hscale)]
    omega
  refine ⟨R, hRm, hRdeg, ?_⟩
  change P = C (-(1 + k)) * nodeProduct r * R
  unfold R
  rw [hQ]
  have he : C (-(1 + k)) * C ((-(1 + k))⁻¹) = (1 : ℝ[X]) := by
    rw [← C_mul, mul_inv_cancel₀ hscale, map_one]
  calc
    _ = (C (-(1 + k)) * C ((-(1 + k))⁻¹)) * (nodeProduct r * Q) := by rw [he, one_mul]
    _ = _ := by ring

end SPR.N7
