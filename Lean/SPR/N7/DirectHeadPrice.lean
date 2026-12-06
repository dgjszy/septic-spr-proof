import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two last head-price terms on the direct endpoint chart

In the coordinate `q - q⁻¹`, the last two pole weights have a common
positive factor. The remaining product strictly decreases beyond the
second pole. This is the algebraic price comparison of G04.
-/

namespace SPR.N7

/-- The real pole coordinate in the endpoint normalization. -/
noncomputable def headCoordinate (q : ℝ) : ℝ := q - q⁻¹

/-- The product left after cancelling the common factor of the last two terms. -/
noncomputable def directHeadPrice (q₁ v o d s q : ℝ) : ℝ :=
  (q + q⁻¹) / (q - q₁) * ((q + q⁻¹) / (headCoordinate q - v)) *
    ((d * q - s + q⁻¹) / (headCoordinate q - o))

private theorem headCoordinate_lt {q r : ℝ} (hq : 0 < q) (hqr : q < r) :
    headCoordinate q < headCoordinate r := by
  have hi := (inv_lt_inv₀ (hq.trans hqr) hq).mpr hqr
  unfold headCoordinate
  linarith

private theorem div_pos_strict_compare {a b x y : ℝ}
    (hb : 0 < b) (hab : b < a) (hx : 0 < x) (hxy : x < y) : b / y < a / x := by
  calc
    b / y < b / x := (div_lt_div_iff_of_pos_left hb (hx.trans hxy) hx).mpr hxy
    _ < a / x := (div_lt_div_iff_of_pos_right hx).mpr hab

/-- The positive product decreases strictly between any two head poles to
the right of the early contact. The ordinary width derivative supplies `hgate`. -/
theorem directHeadPrice_strict_compare {q₁ v o d s q r : ℝ}
    (hq₁ : 0 < q₁) (hq : q₁ < q) (hqr : q < r) (hv : 0 < v)
    (hvq : v < headCoordinate q) (ho : o < 0) (hd : 0 ≤ d) (hs : s ≤ 0)
    (hgate : 0 ≤ 2 * d * o + s * (d - 1)) :
    directHeadPrice q₁ v o d s r < directHeadPrice q₁ v o d s q := by
  have hq₀ := hq₁.trans hq
  have hr₀ := hq₀.trans hqr
  have hinvq : 0 < q⁻¹ := inv_pos.mpr hq₀
  have hinvr : 0 < r⁻¹ := inv_pos.mpr hr₀
  have hi := (inv_lt_inv₀ hr₀ hq₀).mpr hqr
  have ht := headCoordinate_lt hq₀ hqr
  have hoc : o < headCoordinate q := ho.trans (hv.trans hvq)
  have hds : 0 ≤ d * o - s := by
    have hsd := mul_nonpos_of_nonpos_of_nonneg hs (show 0 ≤ 1 + d by linarith)
    nlinarith only [hgate, hsd]
  have h₁ : (r + r⁻¹) / (r - q₁) < (q + q⁻¹) / (q - q₁) := by
    have split (x : ℝ) (hx : q₁ < x) :
        (x + x⁻¹) / (x - q₁) = 1 + (q₁ + x⁻¹) / (x - q₁) := by
      have hn := sub_ne_zero.mpr hx.ne.symm
      rw [div_eq_iff hn, add_mul, one_mul, div_mul_cancel₀ _ hn]
      ring
    rw [split r (hq.trans hqr), split q hq, add_lt_add_iff_left]
    exact div_pos_strict_compare (by positivity) (by linarith) (by linarith) (by linarith)
  have h₂ : (r + r⁻¹) / (headCoordinate r - v) < (q + q⁻¹) / (headCoordinate q - v) := by
    have split (x : ℝ) (hx : v < headCoordinate x) :
        (x + x⁻¹) / (headCoordinate x - v) =
          1 + (v + 2 * x⁻¹) / (headCoordinate x - v) := by
      have hn := sub_ne_zero.mpr hx.ne.symm
      rw [div_eq_iff hn, add_mul, one_mul, div_mul_cancel₀ _ hn]
      unfold headCoordinate
      ring
    rw [split r (hvq.trans ht), split q hvq, add_lt_add_iff_left]
    exact div_pos_strict_compare (by positivity) (by linarith) (by linarith) (by linarith)
  have h₃ : (d * r - s + r⁻¹) / (headCoordinate r - o) <
      (d * q - s + q⁻¹) / (headCoordinate q - o) := by
    have split (x : ℝ) (hx : o < headCoordinate x) :
        (d * x - s + x⁻¹) / (headCoordinate x - o) =
          d + ((1 + d) * x⁻¹ + d * o - s) / (headCoordinate x - o) := by
      have hn := sub_ne_zero.mpr hx.ne.symm
      rw [div_eq_iff hn, add_mul, div_mul_cancel₀ _ hn]
      unfold headCoordinate
      ring
    rw [split r (hoc.trans ht), split q hoc, add_lt_add_iff_left]
    have h1d : 0 < 1 + d := by linarith
    have hmul := mul_lt_mul_of_pos_left hi h1d
    have hprod := mul_pos h1d hinvr
    exact div_pos_strict_compare (by linarith) (by linarith) (by linarith) (by linarith)
  have h₁r : 0 < (r + r⁻¹) / (r - q₁) :=
    div_pos (add_pos hr₀ hinvr) (sub_pos.mpr (hq.trans hqr))
  have h₂r : 0 < (r + r⁻¹) / (headCoordinate r - v) :=
    div_pos (add_pos hr₀ hinvr) (sub_pos.mpr (hvq.trans ht))
  have h₃r : 0 < (d * r - s + r⁻¹) / (headCoordinate r - o) := by
    apply div_pos _ (sub_pos.mpr (hoc.trans ht))
    linarith only [mul_nonneg hd hr₀.le, hs, hinvr]
  unfold directHeadPrice
  gcongr

/-- A last-pole residue with the derivative factors written in terms of
the two pole spacings. The factor `gap` is the shared last-pole spacing. -/
noncomputable def directHeadResidue (q₁ v o d s gap q other : ℝ) : ℝ :=
  ((1 + q * q₁) * (1 + q * other) / q ^ 2 * (1 - s * q + d * q ^ 2)) *
      (q + q⁻¹) ^ 2 /
    ((headCoordinate q - headCoordinate q₁) * gap * (headCoordinate q - v) *
      (headCoordinate q - o))

private theorem headCoordinate_sub {q₁ q : ℝ} (h₁ : q₁ ≠ 0) (hq : q ≠ 0) :
    headCoordinate q - headCoordinate q₁ = (q - q₁) * (1 + q * q₁) / (q * q₁) := by
  unfold headCoordinate
  field_simp [h₁, hq]
  ring

/-- The actual derivative and contact denominators cancel to a common
positive multiplier of the decreasing head price. -/
theorem directHeadResidue_eq {q₁ v o d s gap q other : ℝ}
    (hq₁ : 0 < q₁) (hq : q₁ < q) (hgap : 0 < gap)
    (hv : v < headCoordinate q) (ho : o < headCoordinate q) :
    directHeadResidue q₁ v o d s gap q other =
      (q₁ * (1 + q * other) / gap) * directHeadPrice q₁ v o d s q := by
  have hq₀ := hq₁.trans hq
  have hfactor : 0 < 1 + q * q₁ := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hq₀.le hq₁.le)
  unfold directHeadResidue directHeadPrice
  rw [headCoordinate_sub hq₁.ne' hq₀.ne']
  field_simp [hq₁.ne', hq₀.ne', hgap.ne', hfactor.ne', sub_ne_zero.mpr hq.ne.symm,
    sub_ne_zero.mpr hv.ne.symm, sub_ne_zero.mpr ho.ne.symm]
  ring

/-- The contribution of the third pole is strictly smaller than the
contribution of the second pole, at the same physical origin. -/
theorem directHeadResidue_strict_compare {q₁ v o d s q r : ℝ}
    (hq₁ : 0 < q₁) (hq : q₁ < q) (hqr : q < r) (hv : 0 < v)
    (hvq : v < headCoordinate q) (ho : o < 0) (hd : 0 ≤ d) (hs : s ≤ 0)
    (hgate : 0 ≤ 2 * d * o + s * (d - 1)) :
    let gap := headCoordinate r - headCoordinate q
    directHeadResidue q₁ v o d s gap r q < directHeadResidue q₁ v o d s gap q r := by
  let gap := headCoordinate r - headCoordinate q
  change directHeadResidue q₁ v o d s gap r q < directHeadResidue q₁ v o d s gap q r
  have hq₀ := hq₁.trans hq
  have hr₀ := hq₀.trans hqr
  have ht := headCoordinate_lt hq₀ hqr
  have hg : 0 < gap := sub_pos.mpr ht
  have hoq := ho.trans (hv.trans hvq)
  rw [directHeadResidue_eq hq₁ (hq.trans hqr) hg (hvq.trans ht) (hoq.trans ht),
    directHeadResidue_eq hq₁ hq hg hvq hoq, mul_comm r q]
  have hm : 0 < q₁ * (1 + q * r) / gap :=
    div_pos (mul_pos hq₁ (add_pos zero_lt_one (mul_pos hq₀ hr₀))) hg
  exact mul_lt_mul_of_pos_left (directHeadPrice_strict_compare hq₁ hq hqr hv hvq ho hd hs hgate) hm

end SPR.N7
