import SPR.N7.EndpointCertificate.ZeroWidthCubePacked

/-!
# The half-distance sign in the actual open chart

The original sign comparison has the verified ordinary power expansion.
Clearing the two positive denominators and removing a positive factor
preserves its nonpositive sign.
-/

namespace SPR.N7.EndpointCertificate

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
-- The fixed expanded power form is compared with the actual price expression.
/-- The original half-distance polynomial and its fixed ordinary coefficients agree. -/
theorem zeroPriceSignB_eval (a d m : ℝ) : zeroPriceSignB.eval a d m = zeroWidthSignB a d m := by
  simp only [zeroPriceSignB, PowerBasis.eval, weighted_cons, weighted_nil, PowerBasis.power,
    zeroWidthSignB]
  norm_num
  ring

set_option maxRecDepth 20000 in
/-- The actual nonpositive sign transfers to the exact ordinary cube coefficients. -/
theorem zeroPriceCubeB_nonpos {x y z : ℝ}
    (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1)
    (h : zeroWidthSignB (x ^ 2) (zeroWidthCubeD x y)
      (z * ((1 - x) ^ 2 * (1 + x) * (1 - y) * (1 + x + (1 - x) * y)) /
        (2 * x + (1 - x) * y) ^ 2) ≤ 0) : zeroPriceCubeB.eval x y z ≤ 0 := by
  obtain ⟨hdpos, hmpos, hde, hme⟩ := priceCube_arguments (z := z) hx hy
  have hd : ∀ a ∈ zeroPriceSignB.terms, a.index.2.1 ≤ 8 := by decide +kernel
  have hm : ∀ a ∈ zeroPriceSignB.terms, a.index.2.2 ≤ 4 := by decide +kernel
  have hP : priceCubeX.eval x y z = x := by simp [priceCubeX, PowerBasis.power]
  have he := clearPower_eval (priceCubeX ^ 2) priceCubeD priceCubeM 8 4 zeroPriceSignB.terms
    hd hm x y z hdpos.ne' hmpos.ne'
  rw [zeroPriceCubeB_value, PowerBasis.eval_pow, hP, hde, hme] at he
  change (1 + x) ^ 6 * zeroPriceCubeB.eval x y z = _ * zeroPriceSignB.eval _ _ _ at he
  rw [zeroPriceSignB_eval] at he
  have hscale := mul_nonneg (pow_nonneg hdpos.le 8) (pow_nonneg hmpos.le 4)
  have hh := mul_nonpos_of_nonneg_of_nonpos hscale h
  rw [← he] at hh
  exact nonpos_of_mul_nonpos_right hh (pow_pos (add_pos zero_lt_one hx.1) 6)

end SPR.N7.EndpointCertificate
