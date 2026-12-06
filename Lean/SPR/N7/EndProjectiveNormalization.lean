import SPR.N7.EndProjectiveSpectra
import SPR.N7.EndFourHeightShape

/-!
# The same three spectral prices in the single-pole chart

The ratio of the physical contact factors carries the same
positive scale at each pole. Its remaining multiplier is the
square of the local projective scale.
-/

namespace SPR.N7

open Polynomial

/-- The contact ratio once the last double contact is at infinity. -/
noncomputable def singlePoleRatio (l m c x : ℝ) : ℝ :=
  (c - x) / ((x - l) * (x - m))

/-- The original price at any earlier regular node is exactly the
single-pole price up to the common and local positive scales. -/
theorem growthProjective_ratio_value {l m c d t : ℝ} {H : ℝ[X]}
    (hd : 0 < d) (hl : l < d) (hm : m < d) (hc : c < d) (ht : t < d)
    (htl : t ≠ l) (htm : t ≠ m) (hH : H.natDegree ≤ 2) :
    let φ := growthToProjective d
    let a (y : ℝ) := 1 - y / d
    let H' := C (d ^ 2 * a c ^ 2) * growthProjectiveQuadratic d H
    singlePoleRatio (φ l) (φ m) (φ c) (φ t) * H'.eval (φ t) =
      (d * a c * a l * a m) * growthProjectiveScale d (φ t) ^ 2 *
        (fourHeightRatio l m c d t * H.eval t) := by
  let φ := growthToProjective d
  let a (y : ℝ) := 1 - y / d
  let J := growthProjectiveScale d (φ t)
  obtain ⟨hJform, htform⟩ := growthProjective_inverse hd ht
  have hJ : 0 < J := by rw [show J = d / (d - t) from hJform]; exact div_pos hd (sub_pos.mpr ht)
  have ha {p : ℝ} (hp : p < d) : 0 < a p :=
    sub_pos.mpr ((div_lt_one hd).mpr hp)
  have hfac {p : ℝ} (hp : p < d) : φ t - φ p = J * (t - p) / a p := by
    have he := growthProjective_factor hd.ne' hp.ne hJ.ne'
    rw [htform] at he
    apply (eq_div_iff (ha hp).ne').mpr
    exact (mul_comm (φ t - φ p) (a p)).trans he.symm
  have hend : t - d = -d / J := by
    have he := growthProjective_last_factor hd.ne' hJ.ne'
    rw [htform] at he
    apply (eq_div_iff hJ.ne').mpr
    exact (mul_comm (t - d) J).trans he
  change singlePoleRatio (φ l) (φ m) (φ c) (φ t) *
      (C (d ^ 2 * a c ^ 2) * growthProjectiveQuadratic d H).eval (φ t) = _
  rw [eval_mul, eval_C, growthProjectiveQuadratic_eval hH hJ.ne', htform]
  unfold singlePoleRatio fourHeightRatio
  rw [← neg_sub (φ t) (φ c), hfac hc, hfac hl, hfac hm]
  change -(J * (t - c) / a c) / ((J * (t - l) / a l) * (J * (t - m) / a m)) *
      (d ^ 2 * a c ^ 2 * (J ^ 2 * H.eval t)) =
    (d * a c * a l * a m) * J ^ 2 * (((t - c) * (t - d)) / ((t - l) * (t - m)) * H.eval t)
  rw [hend]
  field_simp [hJ.ne', (ha hl).ne', (ha hm).ne', (ha hc).ne',
    sub_ne_zero.mpr htl, sub_ne_zero.mpr htm]

end SPR.N7

/-!
# Using the surviving contact as the common frequency unit

A single positive rescaling puts that contact at one and gives
the transported ordinary width value one there. Real evaluations
and every ordinary coefficient retain their exact scale.
-/

namespace SPR.N7

open Polynomial

/-- Evaluate at the new common frequency scale and apply the
given output multiplier. -/
noncomputable def growthRescale (s k : ℝ) (P : ℝ[X]) : ℝ[X] :=
  C k * P.comp (C s * X)

/-- A frequency rescaling has the exact evaluation formula. -/
theorem growthRescale_eval (s k t : ℝ) (P : ℝ[X]) :
    (growthRescale s k P).eval t = k * P.eval (s * t) := by
  simp only [growthRescale, eval_mul, eval_C, eval_comp, eval_X]

/-- Every ordinary coefficient has its own prescribed power
of the common frequency scale. -/
theorem growthRescale_coeff (s k : ℝ) (P : ℝ[X]) (i : ℕ) :
    (growthRescale s k P).coeff i = k * (s ^ i * P.coeff i) := by
  rw [growthRescale, coeff_C_mul, comp_C_mul_X_coeff, mul_comm (P.coeff i)]

/-- The rescaling preserves the degree bound. -/
theorem growthRescale_degree_le (s k : ℝ) (P : ℝ[X]) :
    (growthRescale s k P).natDegree ≤ P.natDegree := by
  have h : (C s * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans_eq natDegree_X
  exact (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans
    (by simpa only [mul_one] using Nat.mul_le_mul_left P.natDegree h))

/-- The spectral identity is transported by the common frequency
unit and the normalization of the same ordinary width. -/
theorem growth_singlePole_normalized_identity {l m u v c : ℝ} {H I U : ℝ[X]}
    (hc : 0 < c) (hU : 0 < U.eval c)
    (hS : (X - C c) ^ 2 * H + X * ((X - C u) * (X - C v)) * U =
      ((X - C l) * (X - C m)) ^ 2 * I) :
    let k := (U.eval c)⁻¹
    let H' := growthRescale c (k / c) H
    let I' := growthRescale c (k * c) I
    let U' := growthRescale c k U
    U'.eval 1 = 1 ∧ (1 - X) ^ 2 * H' +
        X * ((X - C (u / c)) * (X - C (v / c))) * U' =
          ((X - C (l / c)) * (X - C (m / c))) ^ 2 * I' := by
  let k := (U.eval c)⁻¹
  let H' := growthRescale c (k / c) H
  let I' := growthRescale c (k * c) I
  let U' := growthRescale c k U
  refine ⟨?_, ?_⟩
  · rw [growthRescale_eval, mul_one, inv_mul_cancel₀ hU.ne']
  · apply Polynomial.funext
    intro t
    have he := congrArg (eval (c * t)) hS
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_C, eval_X] at he
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_C, eval_X, eval_one,
      growthRescale_eval]
    have e (z : ℝ) : t - z / c = (c * t - z) / c := by
      field_simp [hc.ne']
    rw [e u, e v, e l, e m]
    have e₁ : 1 - t = -(c * t - c) / c := by
      field_simp [hc.ne']
      ring
    rw [e₁]
    calc
      _ = (k / c ^ 3) * (((c * t - c) ^ 2) * H.eval (c * t) +
            c * t * ((c * t - u) * (c * t - v)) * U.eval (c * t)) := by
        unfold k
        field_simp [hc.ne', hU.ne']
      _ = (k / c ^ 3) * ((c * t - l) * (c * t - m)) ^ 2 * I.eval (c * t) := by
        rw [he, mul_assoc]
      _ = _ := by
        unfold k
        field_simp [hc.ne', hU.ne']

end SPR.N7
