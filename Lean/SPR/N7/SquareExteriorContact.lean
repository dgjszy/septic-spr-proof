import SPR.N7.SquarePriceContactReadout
import SPR.N7.SquarePriceBudgetMotion

/-!
# The exterior contact family at fixed three genuine prices

The coefficient path uses the inverse exterior coordinate.
The inverse parameter reaches zero in a compact interval,
where all three contact values retain exact polynomial limits.
-/

namespace SPR.N7

open Polynomial Set

/-- The fixed contact ratios at zero and the interior pole. -/
structure SquareExteriorPrices where
  t : ℝ
  P : ℝ
  Q : ℝ
  t_pos : 0 < t
  t_lt_one : t < 1
  P_gt_one : 1 < P
  Q_pos : 0 < Q
  Q_lt_one : Q < 1

namespace SquareExteriorPrices

variable (C₀ : SquareExteriorPrices)

/-- The leading coefficient of the contact polynomial at infinity. -/
noncomputable def k₂ : ℝ :=
  (C₀.t + (1 - C₀.t) * C₀.P - C₀.Q) / (C₀.t * (1 - C₀.t))

/-- The linear coefficient of the contact polynomial at infinity. -/
noncomputable def k₁ : ℝ := 1 - C₀.P - C₀.k₂

/-- The correction to the linear coefficient at finite exterior position. -/
noncomputable def gap₁ : ℝ := C₀.P - C₀.t * C₀.k₂

/-- The correction to the leading coefficient at finite exterior position. -/
noncomputable def gap₂ : ℝ := C₀.k₁ + (1 + C₀.t) * C₀.k₂

/-- Degree two and degree one at the inverse exterior coordinate. -/
noncomputable def g₂ (r : ℝ) : ℝ := C₀.k₂ - r * C₀.gap₂
noncomputable def g₁ (r : ℝ) : ℝ := C₀.k₁ - r * C₀.gap₁

/-- The contact sum normalized by its actual leading coefficient. -/
noncomputable def rootSum (r : ℝ) : ℝ := -C₀.g₁ r / C₀.g₂ r

/-- The analogous normalized constant coefficient. -/
noncomputable def rootProd (r : ℝ) : ℝ := C₀.P / C₀.g₂ r

/-- The determinant controlling both contact coefficients. -/
noncomputable def det : ℝ := C₀.gap₁ * C₀.k₂ - C₀.k₁ * C₀.gap₂

/-- The common slope of the normalized constant and linear coefficients. -/
noncomputable def slope : ℝ := C₀.P * C₀.gap₂ / C₀.det

/-- The exact affine relation defining the leading contact coefficient. -/
theorem k₂_mul : C₀.k₂ * (C₀.t * (1 - C₀.t)) =
    C₀.t + (1 - C₀.t) * C₀.P - C₀.Q :=
  div_mul_cancel₀ _ (mul_pos C₀.t_pos (sub_pos.mpr C₀.t_lt_one)).ne'

/-- Both corrections have exact finite values at the exterior boundary. -/
theorem gap₂_eq : C₀.gap₂ = (1 - C₀.Q) / (1 - C₀.t) := by
  apply (eq_div_iff (sub_pos.mpr C₀.t_lt_one).ne').mpr
  unfold gap₂ k₁
  linear_combination C₀.k₂_mul

/-- The leading correction is strictly positive. -/
theorem gap₂_pos : 0 < C₀.gap₂ := by
  rw [C₀.gap₂_eq]
  exact div_pos (sub_pos.mpr C₀.Q_lt_one) (sub_pos.mpr C₀.t_lt_one)

/-- The leading term remains positive up to the closed inverse
endpoint. The stronger bound at the other end is explicit. -/
theorem g₂_pos {r : ℝ} (hr : r ≤ 1) : 0 < C₀.g₂ r := by
  have hlast : C₀.k₂ - C₀.gap₂ = (C₀.P - C₀.Q) / C₀.t := by
    apply (eq_div_iff C₀.t_pos.ne').mpr
    apply mul_right_cancel₀ (sub_pos.mpr C₀.t_lt_one).ne'
    have hg := (eq_div_iff (sub_pos.mpr C₀.t_lt_one).ne').mp C₀.gap₂_eq
    linear_combination C₀.k₂_mul - C₀.t * hg
  have hpq : C₀.Q < C₀.P := C₀.Q_lt_one.trans C₀.P_gt_one
  have h : 0 < C₀.k₂ - C₀.gap₂ := hlast.symm ▸ div_pos (sub_pos.mpr hpq) C₀.t_pos
  have hgain := mul_nonneg (sub_nonneg.mpr hr) C₀.gap₂_pos.le
  unfold g₂
  nlinarith only [h, hgain]

/-- The exact determinant for the normalized contact sum and product. -/
theorem det_eq :
    C₀.det = (C₀.P - C₀.Q * (1 - C₀.t + C₀.t * C₀.P)) / (C₀.t * (1 - C₀.t)) := by
  have hd := mul_pos C₀.t_pos (sub_pos.mpr C₀.t_lt_one)
  apply (eq_div_iff hd.ne').mpr
  unfold det gap₁ gap₂ k₁
  linear_combination (1 + C₀.t * (C₀.P - 1)) * C₀.k₂_mul

/-- The determinant is strictly positive, allowing its use as
a common scale without losing either price sign. -/
theorem det_pos : 0 < C₀.det := by
  rw [C₀.det_eq]
  have hq : 0 < 1 - C₀.t + C₀.t * C₀.P := by
    exact add_pos (sub_pos.mpr C₀.t_lt_one) (mul_pos C₀.t_pos (zero_lt_one.trans C₀.P_gt_one))
  have hp : 1 - C₀.t + C₀.t * C₀.P < C₀.P := by
    have h := mul_pos (sub_pos.mpr C₀.t_lt_one) (sub_pos.mpr C₀.P_gt_one)
    linarith only [h]
  have hQ := mul_lt_mul_of_pos_right C₀.Q_lt_one hq
  rw [one_mul] at hQ
  exact div_pos (sub_pos.mpr (hQ.trans hp))
    (mul_pos C₀.t_pos (sub_pos.mpr C₀.t_lt_one))

/-- The normalized contact sum is always strictly above one. -/
theorem rootSum_gt_one {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) : 1 < C₀.rootSum r := by
  have ha : C₀.gap₁ + C₀.gap₂ = 1 := by unfold gap₁ gap₂ k₁; ring
  unfold rootSum
  apply (one_lt_div (C₀.g₂_pos hr₁)).mpr
  have hb : C₀.g₁ r + C₀.g₂ r = 1 - C₀.P - r := by
    unfold g₁ g₂
    have hk : C₀.k₁ + C₀.k₂ = 1 - C₀.P := by unfold k₁; ring
    linear_combination hk - r * ha
  linarith only [hb, hr₀, C₀.P_gt_one]

/-- At inverse exterior zero the normalized contact sum is
strictly below one plus the first pole. -/
theorem rootSum_at_zero : C₀.rootSum 0 < 1 + C₀.t := by
  have hg : C₀.g₂ 0 = C₀.k₂ := by simp [g₂]
  have hg₁ : C₀.g₁ 0 = 1 - C₀.P - C₀.k₂ := by simp [g₁, k₁]
  have hk₂ : 0 < C₀.k₂ := hg ▸ C₀.g₂_pos (by norm_num : (0 : ℝ) ≤ 1)
  unfold rootSum
  rw [hg, hg₁]
  apply (div_lt_iff₀ hk₂).mpr
  have hd := (sub_pos.mpr C₀.t_lt_one).ne'
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr C₀.t_lt_one.le)
  have h := C₀.k₂_mul
  nlinarith only [h, C₀.Q_lt_one]

/-- The exact finite difference for the root sum. -/
theorem rootSum_sub {r s : ℝ} (hr : r ≤ 1) (hs : s ≤ 1) :
    C₀.rootSum r - C₀.rootSum s =
      (r - s) * C₀.det / (C₀.g₂ r * C₀.g₂ s) := by
  have hrn := (C₀.g₂_pos hr).ne'
  have hsn := (C₀.g₂_pos hs).ne'
  unfold rootSum
  field_simp [hrn, hsn]
  unfold g₁ g₂ det
  ring

/-- The root sum is strictly increasing in the inverse exterior
coordinate, including its zero endpoint. -/
theorem rootSum_strictMonoOn : StrictMonoOn C₀.rootSum (Iic 1) := by
  intro r hr s hs hrs
  apply sub_pos.mp
  rw [C₀.rootSum_sub hs hr]
  exact div_pos (mul_pos (sub_pos.mpr hrs) C₀.det_pos)
    (mul_pos (C₀.g₂_pos hs) (C₀.g₂_pos hr))

/-- The normalized constant coefficient has the same exact
finite difference with the fixed proportionality factor. -/
theorem rootProd_sub {r s : ℝ} (hr : r ≤ 1) (hs : s ≤ 1) :
    C₀.rootProd r - C₀.rootProd s = C₀.slope * (C₀.rootSum r - C₀.rootSum s) := by
  rw [C₀.rootSum_sub hr hs]
  have hd := C₀.det_pos.ne'
  unfold rootProd slope
  field_simp [hd, (C₀.g₂_pos hr).ne', (C₀.g₂_pos hs).ne']
  unfold g₂
  ring

end SquareExteriorPrices

end SPR.N7
