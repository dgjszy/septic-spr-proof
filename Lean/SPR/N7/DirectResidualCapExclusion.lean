import SPR.N7.DirectResidualCapQuadratic
import SPR.N7.DirectResidualCapOrdinary

/-!
# The true late cap cannot exceed one in the large-root branch

The smaller endpoint of the positive numerator window gives a
strictly positive value of the cleared quadratic. Its exact
increase preserves that value throughout the physical window.
-/

namespace SPR.N7

/-- A positive discriminant gap makes the conjugate-factor
denominator strictly positive at all real sheet parameters. -/
theorem directResidual_quadratic_den_pos {s d : ℝ} (hd : 0 < d)
    (hs : s ^ 2 < 4 * d) (q : ℝ) : 0 < 1 - s * q + d * q ^ 2 := by
  have he : 0 < (2 * d * q - s) ^ 2 + 4 * d - s ^ 2 := by
    linarith only [sq_nonneg (2 * d * q - s), hs]
  have h : 0 < (4 * d) * (1 - s * q + d * q ^ 2) := by
    nlinarith only [he]
  exact pos_of_mul_pos_right h (by positivity)

/-- A positive actual late cap lies on the strictly increasing part
of the cleared quadratic once the joint parameter exceeds one fifth. -/
theorem directCapProfile_strictMono {r h d s : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hA : 0 < h⁻¹ - h) (hp : 1 / 5 < r * h * d) (hp₁ : r * h * d < 1)
    (hs : (1 - d) * s = d * ((r⁻¹ - r) - 3 * (h⁻¹ - h))) :
    StrictMonoOn (directCapProfile (h⁻¹ - h) r h d s) (Set.Ioi ((h⁻¹ - h) / 2)) := by
  let A := h⁻¹ - h
  let p := r * h * d
  intro t ht u hu htu
  have ht' : A / 2 < t := ht
  have hu' : A / 2 < u := hu
  have hgap := sub_pos.mpr hp₁
  have hpbound : (1 - p) ^ 2 < (4 / 5 : ℝ) ^ 2 :=
    (sq_lt_sq₀ hgap.le (by norm_num)).mpr (by change (1 / 5 : ℝ) < p at hp; linarith only [hp])
  have hpp : 0 < p := lt_trans (by norm_num) hp
  have hcomp : 0 < 2 * p * (u + t) - A * (1 - p) ^ 2 / 2 := by
    have hsum : A < u + t := by linarith only [ht', hu']
    have hprod := mul_lt_mul_of_pos_left hsum (mul_pos (by norm_num : (0 : ℝ) < 2) hpp)
    have hcap : (1 - p) ^ 2 < 4 * p := by
      change (1 / 5 : ℝ) < p at hp
      linarith only [hpbound, hp]
    have hh := mul_lt_mul_of_pos_left hcap hA
    linarith only [hprod, hh]
  have hf := mul_pos (sub_pos.mpr htu) hcomp
  have h₁ := directCapProfile_expand (t := t) hr hh hs
  have h₂ := directCapProfile_expand (t := u) hr hh hs
  change directCapProfile A r h d s t - directCapProfile A r h d s 0 =
    2 * p * t ^ 2 - A * (1 - p) ^ 2 / 2 * t at h₁
  change directCapProfile A r h d s u - directCapProfile A r h d s 0 =
    2 * p * u ^ 2 - A * (1 - p) ^ 2 / 2 * u at h₂
  change directCapProfile A r h d s t < directCapProfile A r h d s u
  nlinarith only [hf, h₁, h₂]

set_option maxHeartbeats 1600000 in
/-- The exact cleared late cap is incompatible with the strict
actual contact reading whenever the joint parameter exceeds one fifth. -/
theorem directResidual_cap_impossible {r h d s q : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hd : 0 < d) (hσ : s ^ 2 < 4 * d)
    (hA : 0 < h⁻¹ - h) (hp₅ : 1 / 5 < r * h * d) (hp₁ : r * h * d < 1) (hq : 0 < q)
    (hs : (1 - d) * s = d * ((r⁻¹ - r) - 3 * (h⁻¹ - h)))
    (hn : 0 < directCapNumerator (h⁻¹ - h) (r * h * d) q)
    (hgt : 1 < directCayley r q * directCayley h q *
        ((q ^ 2 + s * q + d) / (1 - s * q + d * q ^ 2)) *
          (directCapNumerator (h⁻¹ - h) (r * h * d) q /
            directCapDenominator (h⁻¹ - h) (r * h * d) q)) : False := by
  let A := h⁻¹ - h
  let p := r * h * d
  have hp : 0 < p := lt_trans (by norm_num) hp₅
  obtain ⟨q₀, hq₀, hq₀q, hn₀, ht₀⟩ := directCap_left_edge hA hp hp₁ hq hn
  let t₀ := lastWordCayleyFrequency A q₀
  let t := lastWordCayleyFrequency A q
  have ht : t₀ < t := (lastWordCayleyFrequency_strictMono A) hq₀ hq hq₀q
  let V (x : ℝ) := (1 + r * x) * (1 + h * x) * (1 - s * x + d * x ^ 2)
  have hV {x : ℝ} (hx : 0 < x) : 0 < V x := by
    unfold V
    exact mul_pos (mul_pos (by positivity) (by positivity)) (directResidual_quadratic_den_pos hd hσ x)
  have hD {x : ℝ} (hx : 0 < x) : 0 < directCapDenominator A p x := by
    have hpn := sub_pos.mpr hp₁
    unfold directCapDenominator
    positivity
  have h₀ := directCap_profile_gap (A := A) (r := r) (h := h) (d := d) (s := s) hq₀
  dsimp only at h₀
  change directCapDenominator A p q₀ * V q₀ - directCapNumerator A p q₀ * _ =
    2 * q₀ ^ 2 * (q₀ ^ 2 + 1) * directCapProfile A r h d s t₀ at h₀
  rw [hn₀, zero_mul, sub_zero] at h₀
  have hprof₀ : 0 < directCapProfile A r h d s t₀ := by
    have hpos := mul_pos (hD hq₀) (hV hq₀)
    rw [h₀] at hpos
    exact pos_of_mul_pos_right hpos (by positivity)
  have hprof := hprof₀.trans
    ((directCapProfile_strictMono hr hh hA hp₅ hp₁ hs) ht₀ (ht₀.trans ht) ht)
  have h₁ := directCap_profile_gap (A := A) (r := r) (h := h) (d := d) (s := s) hq
  dsimp only at h₁
  let U := (q - r) * (q - h) * (q ^ 2 + s * q + d)
  change directCapDenominator A p q * V q - directCapNumerator A p q * U =
    2 * q ^ 2 * (q ^ 2 + 1) * directCapProfile A r h d s t at h₁
  have hrat : directCayley r q * directCayley h q *
      ((q ^ 2 + s * q + d) / (1 - s * q + d * q ^ 2)) *
        (directCapNumerator A p q / directCapDenominator A p q) =
      directCapNumerator A p q * U / (directCapDenominator A p q * V q) := by
    unfold directCayley U V
    field_simp [((hD hq).ne'), (directResidual_quadratic_den_pos hd hσ q).ne',
      (show 0 < 1 + r * q by positivity).ne', (show 0 < 1 + h * q by positivity).ne']
  rw [hrat] at hgt
  have hn' := (one_lt_div (mul_pos (hD hq) (hV hq))).mp hgt
  have hneg := sub_neg.mpr hn'
  rw [h₁] at hneg
  exact hneg.not_gt (mul_pos (by positivity) hprof)

end SPR.N7
