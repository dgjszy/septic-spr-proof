import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The actual two early roots bound the same late height ratio

At the first two reference poles the same cubic and quadratic read
the same amplitude. The two early factors then have a strict product
bound. Their sum gives the late distance inequality by the
arithmetic-geometric mean inequality.
-/

namespace SPR.N7

/-- A late root leaves a strict gain in the two-end comparison. -/
theorem lastWord_early_root_extra_ratio {x y e f : ℝ}
    (hxy : x < y) (hye : y < e) (hef : e < f) :
    1 < (e - x) * (f - y) / ((e - y) * (f - x)) := by
  have hD := mul_pos (sub_pos.mpr hye) (sub_pos.mpr (hxy.trans (hye.trans hef)))
  apply (one_lt_div hD).mpr
  nlinarith only [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr hef)]

/-- The AM-GM inequality bounds the real late distance product. -/
theorem lastWord_late_distance_product_gt {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) (hprod : r ^ 2 < a * b) :
    (1 + r) ^ 2 < (1 + a) * (1 + b) := by
  have hsq : (2 * r) ^ 2 < (a + b) ^ 2 := by
    nlinarith only [hprod, sq_nonneg (a - b)]
  have hsum := (sq_lt_sq₀ (by positivity : 0 ≤ 2 * r) (add_pos ha hb).le).mp hsq
  nlinarith only [hsum, hprod]

/-- The two actual early roots yield the lower bound in the exact
late root distance comparison. The common amplitude multiplier is
the same at both poles and cancels from their ratio. -/
theorem lastWord_early_root_distance_gt {x s a y d e f Sx Sy k : ℝ}
    (hxs : x < s) (hsa : s < a) (hay : a < y) (hyd : y < d)
    (hde : d < e) (hef : e < f) (hSx : 0 < Sx) (hSy : 0 < Sy) (hk : 0 < k)
    (hX : (s - x) * (a - x) * (f - x) = k * (d - x) * (e - x) * Sx)
    (hY : (y - s) * (y - a) * (f - y) = k * (d - y) * (e - y) * Sy) :
    let U := fun t ↦ (t - s) * (t - a) / (t - x)
    let lam := (d - y) / (y - x)
    let r := Sx / Sy
    let B := √(r * lam / (1 + lam))
    (1 + lam) * (1 + B) ^ 2 < U d / U y := by
  let U := fun t ↦ (t - s) * (t - a) / (t - x)
  let lam := (d - y) / (y - x)
  let r := Sx / Sy
  let B := √(r * lam / (1 + lam))
  let A₁ := (s - x) / (y - s)
  let A₂ := (a - x) / (y - a)
  let K := (e - x) * (f - y) / ((e - y) * (f - x))
  have hxy := hxs.trans (hsa.trans hay)
  have hxd := hxy.trans hyd
  have hye := hyd.trans hde
  have hyf := hye.trans hef
  have hxf := hxy.trans hyf
  have hA₁ : 0 < A₁ := div_pos (sub_pos.mpr hxs) (sub_pos.mpr (hsa.trans hay))
  have hA₂ : 0 < A₂ := div_pos (sub_pos.mpr (hxs.trans hsa)) (sub_pos.mpr hay)
  have hlam : 0 < lam := div_pos (sub_pos.mpr hyd) (sub_pos.mpr hxy)
  have hr : 0 < r := div_pos hSx hSy
  have hlam₁ := add_pos zero_lt_one hlam
  have hμ : 0 < lam / (1 + lam) := div_pos hlam hlam₁
  have hK : 1 < K := lastWord_early_root_extra_ratio hxy hye hef
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hB₂ : B ^ 2 = r * lam / (1 + lam) :=
    Real.sq_sqrt (div_nonneg (mul_pos hr hlam).le hlam₁.le)
  have hprod : A₁ * A₂ = r * ((1 + lam) / lam) * K := by
    have hlameq : (1 + lam) / lam = (d - x) / (d - y) := by
      unfold lam
      field_simp [sub_ne_zero.mpr hxy.ne', sub_ne_zero.mpr hyd.ne']
      ring
    rw [hlameq]
    unfold A₁ A₂ r K
    field_simp [hSy.ne', sub_ne_zero.mpr (hsa.trans hay).ne', sub_ne_zero.mpr hay.ne',
      sub_ne_zero.mpr hyd.ne', sub_ne_zero.mpr hye.ne', sub_ne_zero.mpr hxf.ne']
    linear_combination (Sy * (d - y) * (e - y)) * hX -
      ((d - x) * (e - x) * Sx) * hY
  have hp : (lam / (1 + lam) * A₁) * (lam / (1 + lam) * A₂) = B ^ 2 * K := by
    calc
      _ = (lam / (1 + lam)) ^ 2 * (A₁ * A₂) := by ring
      _ = _ := by
        rw [hprod, hB₂]
        field_simp [hlam.ne', hlam₁.ne']
  have hBp : 0 < B ^ 2 := by rw [hB₂]; positivity
  have hstrict : B ^ 2 < (lam / (1 + lam) * A₁) * (lam / (1 + lam) * A₂) := by
    rw [hp]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hK hBp
  have hbig := lastWord_late_distance_product_gt (mul_pos hμ hA₁) (mul_pos hμ hA₂) hB hstrict
  have hU : U d / U y = (1 + lam) *
      ((1 + lam / (1 + lam) * A₁) * (1 + lam / (1 + lam) * A₂)) := by
    have hA : (1 + lam) * (y - x) = d - x := by
      unfold lam
      field_simp [sub_ne_zero.mpr hxy.ne']
      ring
    have h₁ : (1 + lam) * (1 + lam / (1 + lam) * A₁) = (d - s) / (y - s) := by
      field_simp [hlam₁.ne']
      unfold lam A₁
      field_simp [sub_ne_zero.mpr hxy.ne', sub_ne_zero.mpr (hsa.trans hay).ne']
      ring
    have h₂ : (1 + lam) * (1 + lam / (1 + lam) * A₂) = (d - a) / (y - a) := by
      field_simp [hlam₁.ne']
      unfold lam A₂
      field_simp [sub_ne_zero.mpr hxy.ne', sub_ne_zero.mpr hay.ne']
      ring
    calc
      _ = ((d - s) / (y - s)) * ((d - a) / (y - a)) / (1 + lam) := by
        unfold U
        rw [← hA]
        field_simp [sub_ne_zero.mpr hxy.ne', sub_ne_zero.mpr (hsa.trans hay).ne',
          sub_ne_zero.mpr hay.ne', hlam₁.ne']
      _ = _ := by
        rw [← h₁, ← h₂]
        field_simp [hlam₁.ne']
  change (1 + lam) * (1 + B) ^ 2 < U d / U y
  rw [hU]
  exact mul_lt_mul_of_pos_left hbig hlam₁

end SPR.N7
