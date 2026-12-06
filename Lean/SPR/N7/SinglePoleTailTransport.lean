import SPR.N7.EndProjectiveCoordinate
import SPR.N7.TwoExchangePrice

/-!
# Transporting the same last source root and its tail budget

The original strict tail comparison first moves the reading from
the last contact to the projective pole. Moving only the middle
source root preserves the strict comparison. Its projective image
is a normalized tail product for the original exterior roots.
-/

namespace SPR.N7

open Polynomial

/-- The projective image of a root ratio has the same strict
comparison up to the root's positive projective scale. -/
theorem growthProjective_one_sub_ratio {d u a : ℝ}
    (hd : 0 < d) (hu : 0 < u) (hud : u < d) (had : a < d) :
    1 - growthToProjective d a / growthToProjective d u =
      (1 - a / u) / (1 - a / d) := by
  have hd₁ := sub_pos.mpr hud
  have hd₂ := sub_pos.mpr had
  have hd₃ : 1 - a / d ≠ 0 := (sub_pos.mpr ((div_lt_one hd).mpr had)).ne'
  unfold growthToProjective
  field_simp [hd.ne', hu.ne', hd₁.ne', hd₂.ne', hd₃]
  ring

private theorem source_neg_div_cube (f j s : ℝ) {t : ℝ} (ht : 0 < t) :
    -(sourceTriple f j s).eval t / t ^ 3 =
      (1 - f / t) * ((j / t - 1) * (s / t - 1)) := by
  rw [sourceTriple_eval]
  field_simp [ht.ne']
  ring

/-- The strict original tail payment implies the strict transformed
product with the same first and last roots, after moving the middle
source root to the later early contact. -/
theorem growth_tail_projective_product {f u j m s d r : ℝ}
    (hf : 0 < f) (hfu : f < u) (huj : u < j) (hjm : j < m)
    (hms : m < s) (hsd : s < d) (hdr : d < r)
    (hprice : -(sourceTriple f j s).eval r / r ^ 3 <
      -(sourceTriple f j s).eval u / u ^ 3) :
    let φ := growthToProjective d
    1 < (1 - φ f / φ u) * (φ m / φ u - 1) * (φ s / φ u - 1) := by
  let φ := growthToProjective d
  let a (t x : ℝ) := 1 - x / t
  have hu := hf.trans hfu
  have hj := hu.trans huj
  have hm := hj.trans hjm
  have hs := hm.trans hms
  have hd := hs.trans hsd
  have hr := hd.trans hdr
  have hud := huj.trans (hjm.trans (hms.trans hsd))
  have hum := huj.trans hjm
  have hus := hum.trans hms
  have hmd := hms.trans hsd
  have hfd := hfu.trans hud
  have hp {p : ℝ} (hp : p < d) : 0 < a d p :=
    sub_pos.mpr ((div_lt_one hd).mpr hp)
  have hmon {p : ℝ} (hp : 0 ≤ p) : a d p ≤ a r p :=
    sub_le_sub_left (div_le_div_of_nonneg_left hp hd hdr.le) 1
  have hpF := hp hfd
  have hpJ := hp (hjm.trans hmd)
  have hpM := hp hmd
  have hpS := hp hsd
  have hfmono := hmon hf.le
  have hjmono := hmon hj.le
  have hsmono := hmon hs.le
  have hleft₁ : a d f * (a d j * a d s) ≤ a r f * (a r j * a r s) :=
    mul_le_mul hfmono (mul_le_mul hjmono hsmono hpS.le (hpJ.le.trans hjmono))
      (mul_nonneg hpJ.le hpS.le) (hpF.le.trans hfmono)
  have hleft₂ : a d f * (a d m * a d s) ≤ a d f * (a d j * a d s) := by
    have h : a d m ≤ a d j :=
      sub_le_sub_left (div_le_div_of_nonneg_right hjm.le hd.le) 1
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hpS.le) hpF.le
  have hright : (1 - f / u) * ((j / u - 1) * (s / u - 1)) ≤
      (1 - f / u) * ((m / u - 1) * (s / u - 1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (div_le_div_of_nonneg_right hjm.le hu.le) 1)
      (sub_nonneg.mpr ((one_le_div₀ hu).mpr hus.le)))
      (sub_nonneg.mpr ((div_le_one hu).mpr hfu.le))
  rw [source_neg_div_cube f j s hr, source_neg_div_cube f j s hu] at hprice
  have hright₀ : (1 - f / r) * ((j / r - 1) * (s / r - 1)) =
      a r f * (a r j * a r s) := by unfold a; ring
  rw [hright₀] at hprice
  have hpay := (hleft₂.trans hleft₁).trans_lt (hprice.trans_le hright)
  have hF := growthProjective_one_sub_ratio hd hu hud hfd
  have hM : φ m / φ u - 1 = (m / u - 1) / a d m := by
    have h := growthProjective_one_sub_ratio hd hu hud hmd
    change 1 - φ m / φ u = (1 - m / u) / a d m at h
    simpa only [← neg_div, neg_sub] using congrArg (fun x : ℝ ↦ -x) h
  have hS : φ s / φ u - 1 = (s / u - 1) / a d s := by
    have h := growthProjective_one_sub_ratio hd hu hud hsd
    change 1 - φ s / φ u = (1 - s / u) / a d s at h
    simpa only [← neg_div, neg_sub] using congrArg (fun x : ℝ ↦ -x) h
  change 1 < (1 - φ f / φ u) * (φ m / φ u - 1) * (φ s / φ u - 1)
  rw [hF, hM, hS, div_mul_div_comm, div_mul_div_comm]
  apply (lt_div_iff₀ (mul_pos (mul_pos hpF hpM) hpS)).mpr
  simpa only [one_mul, mul_assoc] using hpay

end SPR.N7
