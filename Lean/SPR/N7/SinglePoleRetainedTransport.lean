import SPR.N7.SinglePoleEnvelope
import SPR.N7.RetainedFourHeightPrice

/-!
# The retained three-price sum in one normalized coordinate

All three terms acquire the same positive scale, even though the
three reference derivatives acquire different local factors.
The first and last roots used by the tail test stay fixed.
-/

namespace SPR.N7

open Polynomial

/-- The difference of two finite projective coordinates includes
one positive scale from each endpoint. -/
theorem growthProjective_coordinate_sub {d t q : ℝ} (hd : 0 < d)
    (ht : t < d) (hq : q < d) :
    let φ := growthToProjective d
    let J (p : ℝ) := growthProjectiveScale d (φ p)
    φ t - φ q = J t * J q * (t - q) := by
  dsimp only
  rw [(growthProjective_inverse hd ht).1, (growthProjective_inverse hd hq).1]
  unfold growthToProjective
  field_simp [sub_ne_zero.mpr ht.ne.symm, sub_ne_zero.mpr hq.ne.symm]
  ring

private theorem projective_retained_term {d b k c l m f s t q r : ℝ} {H : ℝ[X]}
    (hd : 0 < d) (hb : 0 < b) (hc : c < d) (hl : l < d) (hm : m < d)
    (hf : 0 < f) (hfd : f < d) (hs : 0 < s) (hsd : s < d)
    (ht : t < d) (hq : q < d) (hr : r < d)
    (htl : t ≠ l) (htm : t ≠ m) (htf : t ≠ f) (hts : t ≠ s)
    (htq : t ≠ q) (htr : t ≠ r)
    (hb' : b = growthToProjective d c) (hH : H.natDegree ≤ 2) :
    let φ := growthToProjective d
    let J (p : ℝ) := growthProjectiveScale d (φ p)
    let a (p : ℝ) := 1 - p / d
    let P (p : ℝ) := φ p / b
    let H' := growthRescale b (k / b) (C (d ^ 2 * a c ^ 2) * growthProjectiveQuadratic d H)
    singlePolePriceMass (P l) (P m) H' (P t) ((P q - P t) * (P r - P t)) /
        ((1 - P t / P f) * (1 - P t / P s)) =
      (k * d * a l * a m * b * f * s / (J t * J q * J r)) *
        (retainedGrowthPrice l m c d s H t / (((q - t) * (r - t)) * (f - t))) := by
  let φ := growthToProjective d
  let J (p : ℝ) := growthProjectiveScale d (φ p)
  let a (p : ℝ) := 1 - p / d
  let P (p : ℝ) := φ p / b
  let H' := growthRescale b (k / b) (C (d ^ 2 * a c ^ 2) * growthProjectiveQuadratic d H)
  have hJ {p : ℝ} (hp : p < d) : 0 < J p := by
    rw [show J p = d / (d - p) from (growthProjective_inverse hd hp).1]
    exact div_pos hd (sub_pos.mpr hp)
  have ha {p : ℝ} (hp : p < d) : a p * J p = 1 := by
    rw [show J p = d / (d - p) from (growthProjective_inverse hd hp).1]
    unfold a
    field_simp [hd.ne', sub_ne_zero.mpr hp.ne.symm]
  have hpa {p : ℝ} (hp : p < d) : P p = p * J p / b := by
    rw [show J p = d / (d - p) from (growthProjective_inverse hd hp).1]
    unfold P φ growthToProjective
    ring
  have hsub {t q : ℝ} (ht : t < d) (hq : q < d) :
      P t - P q = J t * J q * (t - q) / b := by
    unfold P
    rw [← sub_div]
    exact congrArg (fun x : ℝ ↦ x / b) (growthProjective_coordinate_sub hd ht hq)
  have hOne : 1 - P t = J c * J t * (c - t) / b := by
    have hc' : P c = 1 := by unfold P φ; rw [← hb', div_self hb.ne']
    rw [← hc']
    exact hsub hc ht
  have hval : H'.eval (P t) = (k / b) * (d ^ 2 * a c ^ 2) * J t ^ 2 * H.eval t := by
    unfold H'
    rw [growthRescale_eval]
    have hp : b * P t = φ t := by unfold P; field_simp [hb.ne']
    rw [hp, eval_mul, eval_C, growthProjectiveQuadratic_eval hH (hJ ht).ne',
      (growthProjective_inverse hd ht).2]
    ring
  have hroot {p : ℝ} (hp : p < d) (hp₀ : p ≠ 0) :
      1 - P t / P p = J t * (p - t) / p := by
    have hPn : P p ≠ 0 := by rw [hpa hp]; exact div_ne_zero (mul_ne_zero hp₀ (hJ hp).ne') hb.ne'
    calc
      _ = (P p - P t) / P p := by rw [sub_div, div_self hPn]
      _ = _ := by
        rw [hsub hp ht, hpa hp]
        field_simp [hb.ne', hp₀, (hJ hp).ne']
  have hdT : d - t = d / J t := by
    rw [show J t = d / (d - t) from (growthProjective_inverse hd ht).1]
    field_simp [hd.ne', sub_ne_zero.mpr ht.ne.symm]
  have hJc : J c = 1 / a c := by
    have h := ha hc
    have ha₀ : a c ≠ 0 := left_ne_zero_of_mul (by rw [h]; norm_num)
    apply (eq_div_iff ha₀).mpr
    rwa [mul_comm]
  have hal : a l = 1 / J l := by apply (eq_div_iff (hJ hl).ne').mpr; exact ha hl
  have ham : a m = 1 / J m := by apply (eq_div_iff (hJ hm).ne').mpr; exact ha hm
  have hac : a c ≠ 0 := (sub_pos.mpr ((div_lt_one hd).mpr hc)).ne'
  change singlePolePriceMass (P l) (P m) H' (P t) ((P q - P t) * (P r - P t)) /
      ((1 - P t / P f) * (1 - P t / P s)) =
      (k * d * a l * a m * b * f * s / (J t * J q * J r)) *
        (retainedGrowthPrice l m c d s H t / (((q - t) * (r - t)) * (f - t)))
  unfold singlePolePriceMass retainedGrowthPrice
  rw [hOne, hval, hsub ht hl, hsub ht hm, hsub hq ht, hsub hr ht, hroot hfd hf.ne',
    hroot hsd hs.ne', hdT, hJc, hal, ham]
  field_simp [hb.ne', hf.ne', hs.ne', hac, (hJ ht).ne', (hJ hq).ne', (hJ hr).ne',
    (hJ hl).ne', (hJ hm).ne', sub_ne_zero.mpr htl, sub_ne_zero.mpr htm,
    sub_ne_zero.mpr htf.symm, sub_ne_zero.mpr hts.symm, sub_ne_zero.mpr htq.symm,
    sub_ne_zero.mpr htr.symm]
  ring

/-- One sign-preserving transport converts the retained secant
price to the joint inequality on the normalized masses. -/
theorem growth_normalized_retained_price {d b k c l m f s u v : ℝ} {H : ℝ[X]}
    (hk : 0 < k) (hf : 0 < f) (hfu : f < u) (hul : u < l)
    (hlm : l < m) (hmv : m < v) (hvc : v < c) (hcs : c < s) (hsd : s < d)
    (hb' : b = growthToProjective d c) (hH : H.natDegree ≤ 2)
    (hprice : let Z := retainedGrowthPrice l m c d s H
      Z 0 / (u * v * f) + Z u / (u * (v - u) * (u - f)) -
        Z v / (v * (v - u) * (v - f)) < 0) :
    let φ := growthToProjective d
    let a (p : ℝ) := 1 - p / d
    let P (p : ℝ) := φ p / b
    let H' := growthRescale b (k / b) (C (d ^ 2 * a c ^ 2) * growthProjectiveQuadratic d H)
    let A₀ := singlePolePriceMass (P l) (P m) H' 0 (P u * P v)
    let A₁ := singlePolePriceMass (P l) (P m) H' (P u) (P u * (P v - P u))
    let A₂ := singlePolePriceMass (P l) (P m) H' (P v) (P v * (P v - P u))
    let x := (P u / P f - 1) * (1 - P u / P s)
    let y := (P v / P f - 1) * (1 - P v / P s)
    A₀ + A₁ / x < A₂ / y := by
  let Z := retainedGrowthPrice l m c d s H
  let φ := growthToProjective d
  let J (p : ℝ) := growthProjectiveScale d (φ p)
  let a (p : ℝ) := 1 - p / d
  let P (p : ℝ) := φ p / b
  let H' := growthRescale b (k / b) (C (d ^ 2 * a c ^ 2) * growthProjectiveQuadratic d H)
  let M := singlePolePriceMass (P l) (P m) H'
  let x := (P u / P f - 1) * (1 - P u / P s)
  let y := (P v / P f - 1) * (1 - P v / P s)
  let C₀ := k * d * a l * a m * b * f * s / (J u * J v)
  have hu := hf.trans hfu
  have hl := hu.trans hul
  have hm := hl.trans hlm
  have hv := hm.trans hmv
  have hc := hv.trans hvc
  have hs := hc.trans hcs
  have hd := hs.trans hsd
  have huv := hul.trans (hlm.trans hmv)
  have hcd := hcs.trans hsd
  have hvd := hvc.trans hcd
  have hmd := hmv.trans hvd
  have hld := hlm.trans hmd
  have hud := hul.trans hld
  have hfd := hfu.trans hud
  have hb : 0 < b := by rw [hb']; exact div_pos (mul_pos hd hc) (sub_pos.mpr hcd)
  have hJ {p : ℝ} (hp : p < d) : 0 < J p := by
    rw [show J p = d / (d - p) from (growthProjective_inverse hd hp).1]
    exact div_pos hd (sub_pos.mpr hp)
  have ha {p : ℝ} (hp : p < d) : 0 < a p :=
    sub_pos.mpr ((div_lt_one hd).mpr hp)
  have hC : 0 < C₀ := div_pos
    (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hk hd) (ha hld)) (ha hmd)) hb) hf) hs)
    (mul_pos (hJ hud) (hJ hvd))
  have hP₀ : P 0 = 0 := by simp [P, φ, growthToProjective]
  have hJ₀ : J 0 = 1 := by simp [J, φ, growthToProjective, growthProjectiveScale]
  have hterm {t q r : ℝ} (ht : t < d) (hq : q < d) (hr : r < d)
      (htl : t ≠ l) (htm : t ≠ m) (htf : t ≠ f) (hts : t ≠ s)
      (htq : t ≠ q) (htr : t ≠ r) :=
    projective_retained_term (k := k) hd hb hcd hld hmd hf hfd hs hsd ht hq hr
      htl htm htf hts htq htr hb' hH
  have h₀ := hterm hd hud hvd hl.ne hm.ne hf.ne hs.ne hu.ne hv.ne
  change M (P 0) ((P u - P 0) * (P v - P 0)) /
      ((1 - P 0 / P f) * (1 - P 0 / P s)) =
      (k * d * a l * a m * b * f * s / (J 0 * J u * J v)) *
        (Z 0 / (((u - 0) * (v - 0)) * (f - 0))) at h₀
  simp only [hP₀, hJ₀, sub_zero, zero_div, one_mul, mul_one, div_one] at h₀
  have h₁ := hterm hud hd hvd hul.ne (hul.trans hlm).ne hfu.ne.symm
    (huv.trans (hvc.trans hcs)).ne hu.ne' huv.ne
  change M (P u) ((P 0 - P u) * (P v - P u)) /
      ((1 - P u / P f) * (1 - P u / P s)) =
      (k * d * a l * a m * b * f * s / (J u * J 0 * J v)) *
        (Z u / (((0 - u) * (v - u)) * (f - u))) at h₁
  have hmass_neg (t D : ℝ) : M t (-D) = -(M t D) := by
    unfold M singlePolePriceMass
    simp only [mul_neg, div_neg]
  have hDu : (P 0 - P u) * (P v - P u) = -(P u * (P v - P u)) := by
    rw [hP₀]
    ring
  have hdx : (1 - P u / P f) * (1 - P u / P s) = -x := by unfold x; ring
  have hdu : ((0 - u) * (v - u)) * (f - u) = u * (v - u) * (u - f) := by ring
  rw [hDu, hdx, hmass_neg, neg_div_neg_eq, hdu, hJ₀, mul_one] at h₁
  have h₂ := hterm hvd hd hud (hlm.trans hmv).ne.symm hmv.ne.symm
    (hfu.trans huv).ne.symm (hvc.trans hcs).ne hv.ne' huv.ne.symm
  change M (P v) ((P 0 - P v) * (P u - P v)) /
      ((1 - P v / P f) * (1 - P v / P s)) =
      (k * d * a l * a m * b * f * s / (J v * J 0 * J u)) *
        (Z v / (((0 - v) * (u - v)) * (f - v))) at h₂
  have hDv : (P 0 - P v) * (P u - P v) = P v * (P v - P u) := by
    rw [hP₀]
    ring
  have hdy : (1 - P v / P f) * (1 - P v / P s) = -y := by unfold y; ring
  have hdv : ((0 - v) * (u - v)) * (f - v) = -(v * (v - u) * (v - f)) := by ring
  rw [hDv, hdy, hdv, hJ₀, mul_one, mul_comm (J v) (J u)] at h₂
  simp only [div_neg, mul_neg, neg_inj] at h₂
  change M 0 (P u * P v) + M (P u) (P u * (P v - P u)) / x <
    M (P v) (P v * (P v - P u)) / y
  rw [h₀, h₁, h₂, ← mul_add]
  apply mul_lt_mul_of_pos_left _ hC
  exact sub_neg.mp hprice

end SPR.N7
