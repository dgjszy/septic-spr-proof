import SPR.N7.LastWordCayleyLift

/-!
# Genuine reference roots on one original frequency sheet

The partner sheet has the same physical frequency. Its
amplitude is the exact negative of the first sheet amplitude.
The lower-spectrum difference therefore determines the product
of the two sextic values at every positive sheet parameter.
-/

namespace SPR.N7

open Polynomial

/-- The partner coordinate has the same frequency on the other sheet. -/
theorem lastWordCayleyFrequency_partner (A q : ℝ) :
    lastWordCayleyFrequency A (-q⁻¹) = lastWordCayleyFrequency A q := by
  simp only [lastWordCayleyFrequency, inv_neg, inv_inv]
  ring

/-- The two-squares difference is represented by the product
of the two sheet values of the same physical Cayley sextic. -/
theorem lastWordCayleySextic_partner_product {A s a d e f k : ℝ} {q : ℝ} (hq : q ≠ 0) :
    let t := lastWordCayleyFrequency A q
    (lastWordCayleySextic A s a d e f k).eval q *
      (lastWordCayleySextic A s a d e f k).eval (-q⁻¹) =
      -(((t - s) * (t - a) * (t - f)) ^ 2 -
        ((t - d) * (t - e)) ^ 2 * (k ^ 2 * ((t - A) ^ 2 + 4))) := by
  let t := lastWordCayleyFrequency A q
  have hpartner : (-q⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hq)
  rw [lastWordCayleySextic_eval _ _ _ _ _ _ _ hq,
    lastWordCayleySextic_eval _ _ _ _ _ _ _ hpartner, lastWordCayleyFrequency_partner]
  simp only [inv_neg, inv_inv]
  change q ^ 3 * (-(t - s) * (t - a) * (t - f) - k * (t - d) * (t - e) * (q + q⁻¹)) *
      ((-q⁻¹) ^ 3 * (-(t - s) * (t - a) * (t - f) -
        k * (t - d) * (t - e) * (-q⁻¹ + -q))) = _
  have hSq : (q + q⁻¹) ^ 2 = (t - A) ^ 2 + 4 := by
    unfold t lastWordCayleyFrequency
    field_simp [hq]
    ring
  have hscale : q ^ 3 * (-q⁻¹) ^ 3 = -1 := by rw [← mul_pow, mul_neg, mul_inv_cancel₀ hq]; norm_num
  have hsign : -q⁻¹ + -q = -(q + q⁻¹) := by ring
  rw [hsign]
  calc
    _ = (q ^ 3 * (-q⁻¹) ^ 3) *
        (((t - s) * (t - a) * (t - f)) ^ 2 -
          ((t - d) * (t - e)) ^ 2 * (k ^ 2 * (q + q⁻¹) ^ 2)) := by ring
    _ = _ := by rw [hscale, hSq]; ring

/-- A physical equality with the genuine positive signs puts the zero
on the positive sheet. The partner sextic has its prescribed strict sign. -/
theorem lastWordCayleySextic_contact {A s a d e f k t : ℝ} (hk : 0 < k)
    (hP : 0 < -(t - s) * (t - a) * (t - f)) (hD : 0 < (t - d) * (t - e))
    (hS : ((t - s) * (t - a) * (t - f)) ^ 2 =
      ((t - d) * (t - e)) ^ 2 * (k ^ 2 * ((t - A) ^ 2 + 4))) :
    let q := lastWordCayleyCoordinate A t
    (lastWordCayleySextic A s a d e f k).eval q = 0 ∧
      (lastWordCayleySextic A s a d e f k).eval (-q⁻¹) < 0 := by
  let q := lastWordCayleyCoordinate A t
  have hq : 0 < q := lastWordCayleyCoordinate_pos A t
  have hF : lastWordCayleyFrequency A q = t := lastWordCayleyFrequency_coordinate A t
  have hs : (q + q⁻¹) ^ 2 = (t - A) ^ 2 + 4 := by
    rw [← hF]
    unfold lastWordCayleyFrequency
    field_simp [hq.ne']
    ring
  have hpos : 0 < k * (t - d) * (t - e) * (q + q⁻¹) := by
    rw [mul_assoc k]
    exact mul_pos (mul_pos hk hD) (add_pos hq (inv_pos.mpr hq))
  have he : -(t - s) * (t - a) * (t - f) = k * (t - d) * (t - e) * (q + q⁻¹) := by
    apply (sq_eq_sq₀ hP.le hpos.le).mp
    simp only [mul_pow, neg_sq, hs]
    linear_combination hS
  constructor
  · rw [lastWordCayleySextic_eval _ _ _ _ _ _ _ hq.ne', hF, he, sub_self, mul_zero]
  · rw [lastWordCayleySextic_eval _ _ _ _ _ _ _ (neg_ne_zero.mpr (inv_ne_zero hq.ne')),
      lastWordCayleyFrequency_partner, hF]
    simp only [inv_neg, inv_inv]
    have hf : -q⁻¹ + -q = -(q + q⁻¹) := by ring
    rw [hf, mul_neg, sub_neg_eq_add]
    have hn := neg_neg_of_pos (inv_pos.mpr hq)
    have hc : (-q⁻¹) ^ 3 < 0 := by
      nlinarith only [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hn.ne) hn]
    exact mul_neg_of_neg_of_pos hc (add_pos hP hpos)

end SPR.N7
