import SPR.N7.PoleInterpolation
import SPR.N7.EndFourHeightBenchmark

/-!
# The signed growth price from one secant

For a cubic over the three reference poles, subtracting the two
actual readings cancels the polynomial part. The strict sign of
the secant determines the full three-pole sum.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

/-- A cubic that is positive at both contact endpoints of the indicated
gaps gives a strictly negative sum of its three signed pole fractions. -/
theorem fourHeight_secant_pole_sum {B : ℝ[X]} {u v l d : ℝ}
    (hB : B.natDegree ≤ 3) (hu : 0 < u) (hul : u < l) (hlv : l < v) (hvd : v < d)
    (hl : 0 < B.eval l) (hd : 0 < B.eval d) :
    B.eval 0 / (u * v * l * d) -
      B.eval u / (u * (v - u) * (l - u) * (d - u)) +
      B.eval v / (v * (v - u) * (l - v) * (d - v)) < 0 := by
  let p : Fin 3 → ℝ := ![0, u, v]
  let A := nodeProduct p
  have huv := hul.trans hlv
  have hlpos := hu.trans hul
  have hdpos := (hlpos.trans hlv).trans hvd
  have hld := hlv.trans hvd
  have hp : StrictMono p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
    · exact hu
    · exact hu.trans huv
    · exact huv
  have hId : A = X * (X - C u) * (X - C v) := by
    unfold A
    rw [nodeProduct, Fin.prod_univ_three]
    simp [p]
  have hAm : A.Monic := nodeProduct_monic p
  have hAf : A = C A.leadingCoeff * nodeProduct p := by
    rw [hAm.leadingCoeff, map_one, one_mul]
  have hAl : A.eval l < 0 := by
    rw [hId]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    exact mul_neg_of_pos_of_neg (mul_pos hlpos (sub_pos.mpr hul)) (sub_neg.mpr hlv)
  have hAd : 0 < A.eval d := by
    rw [hId]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    exact mul_pos (mul_pos hdpos (sub_pos.mpr (huv.trans hvd))) (sub_pos.mpr hvd)
  have hln (i : Fin 3) : l ≠ p i := by
    fin_cases i
    · exact hlpos.ne'
    · exact hul.ne.symm
    · exact hlv.ne
  have hdn (i : Fin 3) : d ≠ p i := by
    fin_cases i
    · exact hdpos.ne'
    · exact (huv.trans hvd).ne.symm
    · exact hvd.ne.symm
  have hBs : B.natDegree ≤ Fintype.card (Fin 3) + 1 := by simpa using hB.trans (by decide)
  have he := secant_eval_div_eq_slope_sub_residues hp.injective hAm.ne_zero hAf hBs
    hAl.ne hAd.ne' hld.ne hln hdn
  rw [coeff_eq_zero_of_natDegree_lt (show B.natDegree < Fintype.card (Fin 3) + 1 by
    simpa using Nat.lt_succ_of_le hB), zero_div, zero_sub] at he
  have hNs : 0 < (B.eval d / A.eval d - B.eval l / A.eval l) / (d - l) :=
    div_pos (sub_pos.mpr ((div_neg_of_pos_of_neg hl hAl).trans (div_pos hd hAd)))
      (sub_pos.mpr hld)
  rw [he] at hNs
  have hD₀ : A.derivative.eval 0 = u * v := by
    rw [hId]
    simp [derivative_mul, derivative_sub]
  have hD₁ : A.derivative.eval u = -(u * (v - u)) := by
    rw [hId]
    simp [derivative_mul, derivative_sub]
    ring
  have hD₂ : A.derivative.eval v = v * (v - u) := by
    rw [hId]
    simp [derivative_mul, derivative_sub]
  have hs := neg_pos.mp hNs
  rw [Fin.sum_univ_three] at hs
  change B.eval 0 / A.derivative.eval 0 / ((l - 0) * (d - 0)) +
    B.eval u / A.derivative.eval u / ((l - u) * (d - u)) +
    B.eval v / A.derivative.eval v / ((l - v) * (d - v)) < 0 at hs
  simp only [sub_zero] at hs
  simpa only [hD₀, hD₁, hD₂, div_div, neg_mul, div_neg, neg_div,
    sub_eq_add_neg, mul_assoc] using hs

end SPR.N7

/-!
# The strict benchmark from the same actual source readings

The three products of the reference and the source are measured at
the same poles. Cancelling their two common contact factors and
using the open source root intervals leaves the strict benchmark.
-/

namespace SPR.N7

private theorem growthPrice_cancel_contact_factors {f j m c s l d α B z q t : ℝ}
    (hq : q ≠ 0) (hf : f ≠ t) (hj : j ≠ t) (hs : s ≠ t) (hl : l ≠ t) (hd : d ≠ t)
    (he : (α * B) * ((f - t) * (j - t) * (s - t)) =
      (l - t) * (m - t) * (c - t) * (d - t) * z) :
    α * B / (q * (l - t) * (d - t)) = growthRootDiscount j m c s t * z / (q * (f - t)) := by
  have hf' := sub_ne_zero.mpr hf
  have hj' := sub_ne_zero.mpr hj
  have hs' := sub_ne_zero.mpr hs
  have hA := (eq_div_iff (mul_ne_zero (mul_ne_zero hf' hj') hs')).mpr he
  rw [hA]
  unfold growthRootDiscount
  field_simp [hq, hf', hj', hs', sub_ne_zero.mpr hl, sub_ne_zero.mpr hd]

/-- The same three signed secant terms and the source root intervals
give the strict four-height benchmark without changing the source. -/
theorem fourHeight_price_of_source_roots {f u l j m v c s d α B₀ B₁ B₂ z₀ z₁ z₂ : ℝ}
    (hf : 0 < f) (hfu : f < u) (hul : u < l) (hlj : l < j)
    (hjm : j < m) (hmv : m < v) (hvc : v < c) (hcs : c < s) (hsd : s < d)
    (hα : 0 < α) (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁) (hz₂ : 0 ≤ z₂)
    (h₀ : (α * B₀) * (f * j * s) = l * m * c * d * z₀)
    (h₁ : (α * B₁) * ((f - u) * (j - u) * (s - u)) =
      (l - u) * (m - u) * (c - u) * (d - u) * z₁)
    (h₂ : (α * B₂) * ((f - v) * (j - v) * (s - v)) =
      (l - v) * (m - v) * (c - v) * (d - v) * z₂)
    (hsec : B₀ / (u * v * l * d) - B₁ / (u * (v - u) * (l - u) * (d - u)) +
      B₂ / (v * (v - u) * (l - v) * (d - v)) < 0) :
    (v - u) * Real.sqrt z₀ + v * Real.sqrt z₁ < u * Real.sqrt z₂ := by
  have hu := hf.trans hfu
  have hju := hul.trans hlj
  have hjv := hjm.trans hmv
  have huv := hju.trans hjv
  have hv := hu.trans huv
  have hvs := hvc.trans hcs
  have hvd := hvs.trans hsd
  have hvu := sub_pos.mpr huv
  have huf := sub_pos.mpr hfu
  let r := growthRootDiscount j m c s
  let a := z₀ / (u * v * f)
  let b := z₁ / (u * (v - u) * (u - f))
  let e := z₂ / (v * (v - u) * (v - f))
  have hq₀ := mul_pos hu hv
  have hq₁ := mul_pos hu hvu
  have hq₂ := mul_pos hv hvu
  have he₀ : α * B₀ / (u * v * l * d) = r 0 * a := by
    have he := growthPrice_cancel_contact_factors hq₀.ne'
      hf.ne' (hu.trans hju).ne' (hv.trans hvs).ne' (hu.trans hul).ne' (hv.trans hvd).ne'
      (by simpa only [sub_zero] using h₀)
    simpa only [r, a, sub_zero, mul_div_assoc] using he
  have he₁ : α * B₁ / (u * (v - u) * (l - u) * (d - u)) = -(r u * b) := by
    have h := growthPrice_cancel_contact_factors hq₁.ne'
      hfu.ne hju.ne.symm (huv.trans hvs).ne.symm hul.ne.symm (huv.trans hvd).ne.symm h₁
    rw [← neg_sub u f, mul_neg, div_neg] at h
    simpa only [r, b, mul_div_assoc] using h
  have he₂ : α * B₂ / (v * (v - u) * (l - v) * (d - v)) = -(r v * e) := by
    have h := growthPrice_cancel_contact_factors hq₂.ne' (hfu.trans huv).ne hjv.ne
      hvs.ne.symm (hlj.trans hjv).ne hvd.ne.symm h₂
    rw [← neg_sub v f, mul_neg, div_neg] at h
    simpa only [r, e, mul_div_assoc] using h
  have hp : r 0 * a + r u * b - r v * e < 0 := by
    have he := mul_neg_of_pos_of_neg hα hsec
    rw [mul_add, mul_sub, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, he₀, he₁, he₂] at he
    linarith only [he]
  have ha : 0 ≤ a := div_nonneg hz₀ (mul_nonneg hq₀.le hf.le)
  have hb : 0 ≤ b := div_nonneg hz₁ (mul_nonneg hq₁.le huf.le)
  exact fourHeight_price_of_signed_sum hf hfu huv hz₀ hz₁ hz₂
    (undiscount_three_term_price ha hb (growthRootDiscount_late_pos hjm hmv hvc hcs)
      (growthRootDiscount_early_gt (hu.trans hju) hjm hmv hvc hcs).le
      (growthRootDiscount_early_gt hju hjm hmv hvc hcs).le hp)

end SPR.N7
