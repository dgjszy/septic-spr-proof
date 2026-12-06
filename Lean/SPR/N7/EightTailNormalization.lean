import SPR.N7.EightTailChart
import SPR.N7.RootChart

/-!
# From the original corner spectrum to the chart price

Each linear factor of the original spectrum is divided by its value
at the pole. The powers of the common projective denominator leave
one factor `x - 1` in the price denominator.
-/

namespace SPR.N7

open Polynomial SPR.General

/-- Price of an upper-even spectrum with two specified double contacts
and a remaining real root and conjugate pair. The last three denominator
factors are the roots of the reference even axis, with its sign reversed. -/
noncomputable def eightTailRawPrice (b c p q τ r : ℝ) (ζ : ℂ) (t : ℝ) : ℝ :=
  (t - r) * (t - b) ^ 2 * (t - c) ^ 2 * ‖(t : ℂ) - ζ‖ ^ 2 /
    (t ^ 3 * (t - p) * (t - q) * (t - τ))

private theorem cancel_chart_powers {d a b c n k p q r : ℝ} (hd : d ≠ 0) :
    (a / d * (b / d) ^ 2 * (c / d) ^ 2 * (n / d ^ 2)) /
      ((k / d) ^ 3 * (p / d) * (q / d) * (r / d)) =
        a * b ^ 2 * c ^ 2 * n / (d * k ^ 3 * p * q * r) := by
  have hNum : a / d * (b / d) ^ 2 * (c / d) ^ 2 * (n / d ^ 2) =
      a * b ^ 2 * c ^ 2 * n / d ^ 7 := by
    simp only [div_pow, ← mul_div_mul_comm]
    congr 1
    ring
  have hDen : (k / d) ^ 3 * (p / d) * (q / d) * (r / d) =
      k ^ 3 * p * q * r / d ^ 6 := by
    simp only [div_pow, ← mul_div_mul_comm]
    congr 1
  have hRatio : d ^ 7 / d ^ 6 = d := by
    rw [pow_succ d 6, mul_comm (d ^ 6) d, mul_div_assoc,
      div_self (pow_ne_zero 6 hd), mul_one]
  rw [hNum, hDen, div_div_div_comm, hRatio, div_div]
  congr 1
  ring

/-- The ratio of the original price to its value at the pole is precisely
the price in the two-reference-root chart. -/
theorem eightTailRawPrice_normalization {u v t b c p q τ r : ℝ} {ζ : ℂ}
    (huv : u ≠ v) (hv : 0 < v) (htv : t ≠ v)
    (hb : b ≠ v) (hc : c ≠ v) (hp : p ≠ v) (hq : q ≠ v) (hτ : τ ≠ v) (hr : r ≠ v)
    (hζ : ζ ≠ (v : ℂ)) :
    eightTailRawPrice b c p q τ r ζ t / eightTailRawPrice b c p q τ r ζ v =
      eightTailChartPrice (-rootChart u v b) (-rootChart u v c) (-rootChart u v p)
        (rootChart u v q) (rootChart u v τ) (rootChart u v 0) (rootChart u v r)
        (rootChart (u : ℂ) (v : ℂ) ζ) (rootChart u v t) := by
  let x := rootChart u v t
  have lin (a : ℝ) (ha : a ≠ v) :
      (t - a) / (v - a) = (x - rootChart u v a) / (x - 1) :=
    (rootChart_linear_factor huv htv ha).symm
  have h₀ : t / v = (x - rootChart u v 0) / (x - 1) := by
    simpa only [sub_zero] using lin 0 hv.ne
  have hx : x - 1 ≠ 0 := by
    change rootChart u v t - 1 ≠ 0
    rw [rootChart_sub_one htv]
    exact div_ne_zero (sub_ne_zero.mpr huv.symm) (sub_ne_zero.mpr htv)
  calc
    _ = ((t - r) / (v - r) * ((t - b) / (v - b)) ^ 2 * ((t - c) / (v - c)) ^ 2 *
        (‖(t : ℂ) - ζ‖ / ‖(v : ℂ) - ζ‖) ^ 2) /
        ((t / v) ^ 3 * ((t - p) / (v - p)) * ((t - q) / (v - q)) * ((t - τ) / (v - τ))) := by
      unfold eightTailRawPrice
      rw [div_div_div_comm]
      simp only [mul_div_mul_comm, ← div_pow]
    _ = _ := by
      rw [lin r hr, lin b hb, lin c hc, lin p hp, lin q hq, lin τ hτ, h₀,
        rootChart_norm_linear_factor huv htv hζ]
      unfold eightTailChartPrice
      simp only [← sub_eq_add_neg]
      exact cancel_chart_powers hx

/-- With the modulus budget from the two reference zeros, every tail
point has a cheaper reflected point on the original corner spectrum. -/
theorem eightTailRawPrice_reflection {u v b c p q τ r z : ℝ} {ζ : ℂ}
    (hr : r < 0) (hu : 0 < u) (hub : u < b) (hbc : b < c) (hcp : c < p)
    (hpv : p < v) (hvq : v < q) (hqτ : q < τ) (hτz : τ < z) (hζ : ζ ≠ (v : ℂ))
    (hM : rootChart u v τ * (-rootChart u v p) / (-rootChart u v c) ≤
      ‖rootChart (u : ℂ) (v : ℂ) ζ‖) :
    ∃ d : ℝ, p < d ∧ d < v ∧
      eightTailRawPrice b c p q τ r ζ d < eightTailRawPrice b c p q τ r ζ z := by
  have huv := hub.trans (hbc.trans (hcp.trans hpv))
  have hbv := hbc.trans (hcp.trans hpv)
  have hcv := hcp.trans hpv
  have hv := hu.trans huv
  have hrv := hr.trans hv
  have hB : 0 < -rootChart u v b := neg_pos.mpr
    (div_neg_of_pos_of_neg (sub_pos.mpr hub) (sub_neg.mpr hbv))
  have hBD := neg_lt_neg (rootChart_lt_below huv hbc hcv)
  have hDP := neg_lt_neg (rootChart_lt_below huv hcp hpv)
  have hk : 0 < rootChart u v 0 :=
    div_pos_of_neg_of_neg (sub_neg.mpr hu) (sub_neg.mpr hv)
  have hkg := rootChart_lt_below huv hr hv
  have hg : rootChart u v r < 1 := by
    have e := rootChart_sub_one (u := u) hrv.ne
    have h := div_neg_of_pos_of_neg (sub_pos.mpr huv) (sub_neg.mpr hrv)
    linarith only [e, h]
  obtain ⟨hZ, hZT⟩ := rootChart_tail huv (hvq.trans hqτ) hτz
  have hTQ := (rootChart_tail huv hvq hqτ).2
  let P := -rootChart u v p
  let T := rootChart u v τ
  let Z := rootChart u v z
  have hXP : P < T * P / Z := by
    have hP : 0 < P := hB.trans (hBD.trans hDP)
    have hz : 0 < Z := zero_lt_one.trans hZ
    apply (lt_div_iff₀ hz).mpr
    simpa only [mul_comm] using mul_lt_mul_of_pos_right hZT hP
  obtain ⟨d, hd, hdv, hdchart⟩ := rootChart_early (hub.trans (hbc.trans hcp)) hpv hXP
  have hζnorm : 0 < ‖(v : ℂ) - ζ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ.symm)
  have hvprice : 0 < eightTailRawPrice b c p q τ r ζ v := by
    unfold eightTailRawPrice
    have hvsubr := sub_pos.mpr hrv
    have hvsubp := sub_pos.mpr hpv
    refine div_pos (by positivity) ?_
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hvq))
      (sub_neg.mpr (hvq.trans hqτ))
  have hn₁ := eightTailRawPrice_normalization huv.ne hv hdv.ne hbv.ne hcv.ne hpv.ne
    hvq.ne' (hvq.trans hqτ).ne' hrv.ne hζ
  have hn₂ := eightTailRawPrice_normalization huv.ne hv ((hvq.trans hqτ).trans hτz).ne'
    hbv.ne hcv.ne hpv.ne hvq.ne' (hvq.trans hqτ).ne' hrv.ne hζ
  refine ⟨d, hd, hdv, (div_lt_div_iff_of_pos_right hvprice).mp ?_⟩
  rw [hn₁, hn₂, hdchart]
  exact eightTailChartPrice_reflection _ hB hBD hDP hk hkg hg hZ hZT hTQ hM

/-- The chart modulus budget rules out the tail contact on the same
upper corner whenever the original spectra have the indicated factors. -/
theorem eightTail_no_tail_contact {K : Box 7} {P₀ S : ℝ[X]}
    {u v b c p q τ r z : ℝ} {ζ : ℂ}
    (hr : r < 0) (hu : 0 < u) (hub : u < b) (hbc : b < c) (hcp : c < p)
    (hpv : p < v) (hvq : v < q) (hqτ : q < τ) (hτz : τ < z) (hζ : ζ ≠ (v : ℂ))
    (hM : rootChart u v τ * (-rootChart u v p) / (-rootChart u v c) ≤
      ‖rootChart (u : ℂ) (v : ℂ) ζ‖)
    (hP : ∀ t : ℝ, P₀.eval t = (p - t) * (q - t) * (τ - t))
    (hS : ∀ t : ℝ, S.eval t = (t - r) * (t - b) ^ 2 * (t - c) ^ 2 * ‖(t : ℂ) - ζ‖ ^ 2)
    (hweak : ∀ t : ℝ, 0 < t → 0 ≤ S.eval t + t * P₀.eval t * (oddWidth K).eval t)
    (hcontact : S.eval z + z * P₀.eval z * (oddWidth K).eval z = 0) : False := by
  obtain ⟨d, hpd, hdv, hprice⟩ :=
    eightTailRawPrice_reflection hr hu hub hbc hcp hpv hvq hqτ hτz hζ hM
  have hd : 0 < d := hu.trans (hub.trans (hbc.trans (hcp.trans hpd)))
  have hdq := hdv.trans hvq
  have hdz := hdq.trans (hqτ.trans hτz)
  have hPd : P₀.eval d < 0 := by
    rw [hP]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hpd) (sub_pos.mpr hdq))
      (sub_pos.mpr (hdq.trans hqτ))
  have hPz : P₀.eval z < 0 := by
    rw [hP]
    exact mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (sub_neg.mpr (hpv.trans (hvq.trans (hqτ.trans hτz))))
        (sub_neg.mpr (hqτ.trans hτz))) (sub_neg.mpr hτz)
  have hraw (t : ℝ) : S.eval t / (-t ^ 3 * P₀.eval t) = eightTailRawPrice b c p q τ r ζ t := by
    rw [hP, hS, eightTailRawPrice]
    congr 1
    ring
  exact eightTail_width_contradiction hd hdz hPd hPz (hweak d hd) hcontact (by
    rw [hraw d, hraw z]
    exact hprice)

end SPR.N7
