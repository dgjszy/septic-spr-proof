import SPR.N7.ProjectiveHermite

/-!
# The additional pole of a cubic width in the projective chart

The pole at minus one has a nonnegative residue bounded by the affine
coefficient. This bounds the third Hermite difference of the reciprocal
price, even though the affine constant can have either sign.
-/

namespace SPR.N7

open scoped Topology

noncomputable section

/-- The projective width with its two simple poles displayed. -/
def projectiveCubicWidth (A D E J x : ℝ) : ℝ := A * x + D + E / x + J / (1 + x)

private theorem projectiveCubicWidth_hasDerivAt {A D E J x : ℝ} (hx : 0 < x) :
    HasDerivAt (projectiveCubicWidth A D E J) (A - E / x ^ 2 - J / (1 + x) ^ 2) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ A * t + D) A x := by
    simpa using ((hasDerivAt_id x).const_mul A).add_const D
  have h₁ : HasDerivAt (fun t : ℝ ↦ E / t) (-(E / x ^ 2)) x := by
    simpa only [zero_mul, mul_one, zero_sub, neg_div] using
      (hasDerivAt_const x E).div (hasDerivAt_id x) hx.ne'
  have h₂ : HasDerivAt (fun t : ℝ ↦ J / (1 + t)) (-(J / (1 + x) ^ 2)) x := by
    simpa only [zero_mul, mul_one, zero_sub, neg_div] using
      (hasDerivAt_const x J).div ((hasDerivAt_id x).const_add 1) (add_pos zero_lt_one hx).ne'
  simpa only [sub_eq_add_neg, projectiveCubicWidth] using (hlin.add h₁).add h₂

/-- Derivative of the projective reciprocal price at a positive node. -/
theorem cubic_price_hasDerivAt {A D E J x : ℝ} (hx : 0 < x)
    (hg : projectiveCubicWidth A D E J x ≠ 0) :
    HasDerivAt (fun t ↦ t / projectiveCubicWidth A D E J t)
      ((projectiveCubicWidth A D E J x - x * (A - E / x ^ 2 - J / (1 + x) ^ 2)) /
        projectiveCubicWidth A D E J x ^ 2) x := by
  simpa only [one_mul] using
    (hasDerivAt_id x).div (projectiveCubicWidth_hasDerivAt hx) hg

private theorem cubic_price_numerator {s t X Y k M N : ℝ} (hst : s < t)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hrel : X - Y = k * (t - s)) :
    X ^ 2 * Y ^ 2 * (((X - s * (-k - (t - s) * M)) / X ^ 2 +
      (Y - t * (-k + (t - s) * N)) / Y ^ 2 - 2 * (t / Y - s / X) / (t - s))) / (t - s) =
      k ^ 2 * (t * X - s * Y) + s * M * Y ^ 2 - t * N * X ^ 2 := by
  field_simp [hX, hY, (sub_pos.mpr hst).ne']
  rw [show X = Y + k * (t - s) by linarith only [hrel]]
  ring

/-- If the two projective widths decrease, the reciprocal price has strict
elasticity at the first node and a nonpositive third Hermite difference. -/
theorem projectiveCubicWidth_decrease_signs {A D E J u v : ℝ}
    (hE : 0 < E) (hJ : 0 ≤ J) (hJA : J ≤ A) (hu : 0 < u) (huv : u < v)
    (hwidthU : 0 < projectiveCubicWidth A D E J u)
    (hwidthV : 0 < projectiveCubicWidth A D E J v)
    (hmass : u * projectiveCubicWidth A D E J u < v * projectiveCubicWidth A D E J v)
    (hdec : projectiveCubicWidth A D E J v ≤ projectiveCubicWidth A D E J u) :
    let f (t : ℝ) := t / projectiveCubicWidth A D E J t
    0 < f u ∧ f u < u * deriv f u ∧ cubicHermite f u v ≤ 0 := by
  let g := projectiveCubicWidth A D E J
  let f (t : ℝ) := t / g t
  let X := g u
  let Y := g v
  let d := v - u
  let k := (X - Y) / d
  let M := E / (u ^ 2 * v) + J / ((1 + u) ^ 2 * (1 + v))
  let N := E / (u * v ^ 2) + J / ((1 + u) * (1 + v) ^ 2)
  have hX : 0 < X := hwidthU
  have hY : 0 < Y := hwidthV
  have hv := hu.trans huv
  have hd : 0 < d := sub_pos.mpr huv
  have hu₁ := add_pos zero_lt_one hu
  have hv₁ := add_pos zero_lt_one hv
  have hrel : X - Y = k * d := (div_mul_cancel₀ _ hd.ne').symm
  have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr hdec) hd.le
  have hkform : k = E / (u * v) + J / ((1 + u) * (1 + v)) - A := by
    dsimp only [k, X, Y, g, projectiveCubicWidth, d]
    field_simp [hu.ne', hv.ne', hu₁.ne', hv₁.ne', (sub_pos.mpr huv).ne']
    ring
  have hdu : A - E / u ^ 2 - J / (1 + u) ^ 2 = -k - d * M := by
    rw [hkform]
    dsimp only [d, M]
    field_simp [hu.ne', hv.ne', hu₁.ne', hv₁.ne']
    ring
  have hdv : A - E / v ^ 2 - J / (1 + v) ^ 2 = -k + d * N := by
    rw [hkform]
    dsimp only [d, N]
    field_simp [hu.ne', hv.ne', hu₁.ne', hv₁.ne']
    ring
  have hderU : deriv f u = (X - u * (-k - d * M)) / X ^ 2 := by
    exact ((cubic_price_hasDerivAt hu hX.ne').deriv).trans (by rw [hdu])
  have hderV : deriv f v = (Y - v * (-k + d * N)) / Y ^ 2 := by
    exact ((cubic_price_hasDerivAt hv hY.ne').deriv).trans (by rw [hdv])
  have hM : 0 < M := add_pos_of_pos_of_nonneg (div_pos hE (mul_pos (sq_pos_of_pos hu) hv))
    (div_nonneg hJ (mul_nonneg (sq_nonneg _) hv₁.le))
  have hNeg : -k - d * M < 0 := by linarith only [hk, mul_pos hd hM]
  refine ⟨div_pos hu hX, ?_, ?_⟩
  · rw [hderU]
    change u / X < u * ((X - u * (-k - d * M)) / X ^ 2)
    rw [← mul_div_assoc]
    apply (div_lt_div_iff₀ hX (sq_pos_of_pos hX)).mpr
    nlinarith only [mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hu) hX) hNeg]
  · have hMN : u * M ≤ v * N := by
      have he : v * N - u * M = J * (v - u) / ((1 + u) ^ 2 * (1 + v) ^ 2) := by
        dsimp only [M, N]
        field_simp [hu.ne', hv.ne', hu₁.ne', hv₁.ne']
        ring
      apply sub_nonneg.mp
      rw [he]
      positivity
    have hNk : k ≤ v * N := by
      have he : v * N - k = A - J / ((1 + u) * (1 + v) ^ 2) := by
        rw [hkform]
        dsimp only [N]
        field_simp [hu.ne', hv.ne', hu₁.ne', hv₁.ne']
        ring
      have hden : 1 ≤ (1 + u) * (1 + v) ^ 2 := by
        nlinarith only [hu, hv, sq_nonneg v, mul_nonneg hu.le (sq_nonneg v), mul_pos hu hv]
      apply sub_nonneg.mp
      rw [he]
      exact sub_nonneg.mpr (((div_le_iff₀ (mul_pos hu₁ (sq_pos_of_pos hv₁))).mpr
        (by simpa using mul_le_mul_of_nonneg_left hden hJ)).trans hJA)
    have hgap : 0 ≤ X ^ 2 - Y ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hY.le hdec 2)
    have hstep : k ^ 2 * (v * X - u * Y) + u * M * Y ^ 2 - v * N * X ^ 2 ≤
        k ^ 2 * (u * X - v * Y) := by
      have he : k ^ 2 * (v * X - u * Y) - k * (X ^ 2 - Y ^ 2) =
          k ^ 2 * (u * X - v * Y) := by
        rw [show X = Y + k * d by linarith only [hrel]]
        dsimp only [d]
        ring
      nlinarith only [mul_le_mul_of_nonneg_right hMN (sq_nonneg Y),
        mul_le_mul_of_nonneg_right hNk hgap, he]
    have hnum := cubic_price_numerator (M := M) (N := N) huv hX.ne' hY.ne' hrel
    change cubicHermite f u v ≤ 0
    unfold cubicHermite
    rw [hderU, hderV]
    change (((X - u * (-k - d * M)) / X ^ 2 + (Y - v * (-k + d * N)) / Y ^ 2 -
      2 * (v / Y - u / X) / d) / d ^ 2) ≤ 0
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg d)
    apply nonpos_of_mul_nonpos_right ?_ (mul_pos (sq_pos_of_pos hX) (sq_pos_of_pos hY))
    have hs : k ^ 2 * (v * X - u * Y) + u * M * Y ^ 2 - v * N * X ^ 2 ≤ 0 :=
      hstep.trans (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) (sub_nonpos.mpr hmass.le))
    rw [← hnum] at hs
    simpa only [zero_mul] using (div_le_iff₀ hd).mp hs

end

end SPR.N7
