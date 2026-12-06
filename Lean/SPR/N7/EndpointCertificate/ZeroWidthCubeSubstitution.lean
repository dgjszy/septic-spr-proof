import SPR.N7.ZeroWidthPriceCube
import SPR.N7.ZeroWidthSignPolynomials
import SPR.N7.EndpointCertificate.BernsteinClearDenominators

/-!
# The denominator-cleared substitution for the actual three prices

The open-amplitude chart has two positive denominators.
Every weighted comparison is transferred by the exact common
monomial powers and the explicitly removed factor `1 + X`.
-/

namespace SPR.N7.EndpointCertificate

/-- The coordinate powers used by the three-price chart. -/
def priceCubeX : PowerBasis := PowerBasis.monomial (1, 0, 0)
def priceCubeY : PowerBasis := PowerBasis.monomial (0, 1, 0)
def priceCubeZ : PowerBasis := PowerBasis.monomial (0, 0, 1)

/-- The second early price as an exact rational function on the cube. -/
def priceCubeD : PowerFraction :=
  ⟨1 + priceCubeX, (1 - priceCubeY) * (1 + priceCubeX + (1 - priceCubeX) * priceCubeY)⟩

/-- The remaining price as an exact rational function on the cube. -/
def priceCubeM : PowerFraction :=
  ⟨priceCubeZ * (1 - priceCubeX) ^ 2 * (1 + priceCubeX) * priceCubeD.denominator,
    (2 * priceCubeX + (1 - priceCubeX) * priceCubeY) ^ 2⟩

private theorem priceCubeX_eval (x y z : ℝ) : priceCubeX.eval x y z = x := by
  simp [priceCubeX, PowerBasis.power]
private theorem priceCubeY_eval (x y z : ℝ) : priceCubeY.eval x y z = y := by
  simp [priceCubeY, PowerBasis.power]
private theorem priceCubeZ_eval (x y z : ℝ) : priceCubeZ.eval x y z = z := by
  simp [priceCubeZ, PowerBasis.power]

/-- All physically relevant comparison arguments and denominator
values occur in the corresponding exact sparse expressions. -/
theorem priceCube_arguments {x y z : ℝ}
    (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    let d := zeroWidthCubeD x y
    let m := z * ((1 - x) ^ 2 * (1 + x) * (1 - y) * (1 + x + (1 - x) * y)) /
      (2 * x + (1 - x) * y) ^ 2
    let dx := priceCubeD.denominator.eval x y z
    let mx := priceCubeM.denominator.eval x y z
    0 < dx ∧ 0 < mx ∧
      priceCubeD.numerator.eval x y z / dx = d ∧ priceCubeM.numerator.eval x y z / mx = m := by
  simp only [priceCubeD, priceCubeM, zeroWidthCubeD, PowerBasis.eval_add, PowerBasis.eval_sub,
    PowerBasis.eval_mul, PowerBasis.eval_pow, PowerBasis.eval_nat 1 x y z, PowerBasis.eval_nat 2 x y z,
    Nat.cast_one, Nat.cast_ofNat, priceCubeX_eval,
    priceCubeY_eval, priceCubeZ_eval]
  have hprod : 0 < (1 - x) * y := mul_pos (sub_pos.mpr hx.2) hy.1
  refine ⟨?_, ?_, True.intro, ?_⟩
  · exact mul_pos (sub_pos.mpr hy.2)
      (add_pos (add_pos zero_lt_one hx.1) hprod)
  · exact sq_pos_of_pos (add_pos (mul_pos (by norm_num) hx.1) hprod)
  · congr 1
    ring

/-- The fixed sign on the price cube has the same sign as the actual
price comparison after multiplication by the two positive denominators
and the exact positive factor removed from the numerator. -/
theorem priceCube_sign_equiv {p q : PowerBasis} {d₀ d₁ e : ℕ}
    (hd : ∀ a ∈ p.terms, a.index.2.1 ≤ d₀)
    (hm : ∀ a ∈ p.terms, a.index.2.2 ≤ d₁)
    (he : (clearPower (priceCubeX ^ 2) priceCubeD priceCubeM d₀ d₁ p.terms).trim =
      (((1 + priceCubeX) ^ e) * q).trim)
    {x y z : ℝ} (hx : x ∈ Set.Ioo 0 1) (hy : y ∈ Set.Ioo 0 1) :
    0 ≤ q.eval x y z ↔
      0 ≤ p.eval (x ^ 2) (zeroWidthCubeD x y)
        (z * ((1 - x) ^ 2 * (1 + x) * (1 - y) * (1 + x + (1 - x) * y)) /
          (2 * x + (1 - x) * y) ^ 2) := by
  obtain ⟨hdpos, hmpos, hde, hme⟩ := priceCube_arguments (z := z) hx hy
  have hvalue := clearPower_eval (priceCubeX ^ 2) priceCubeD priceCubeM d₀ d₁ p.terms hd hm
    x y z hdpos.ne' hmpos.ne'
  rw [PowerBasis.eval_pow, priceCubeX_eval, hde, hme] at hvalue
  have hpoly := congrArg (fun t : PowerBasis ↦ t.eval x y z) he
  simp only [PowerBasis.eval_trim, PowerBasis.eval_mul, PowerBasis.eval_pow, PowerBasis.eval_add,
    PowerBasis.eval_nat 1 x y z, Nat.cast_one, priceCubeX_eval] at hpoly
  rw [hvalue] at hpoly
  change priceCubeD.denominator.eval x y z ^ d₀ * priceCubeM.denominator.eval x y z ^ d₁ *
    p.eval (x ^ 2) (zeroWidthCubeD x y)
      (z * ((1 - x) ^ 2 * (1 + x) * (1 - y) * (1 + x + (1 - x) * y)) /
        (2 * x + (1 - x) * y) ^ 2) = (1 + x) ^ e * q.eval x y z at hpoly
  have hf : 0 < (1 + x) ^ e := pow_pos (add_pos zero_lt_one hx.1) e
  have hg := mul_pos (pow_pos hdpos d₀) (pow_pos hmpos d₁)
  constructor
  · intro h
    have hpos := mul_nonneg hf.le h
    rw [← hpoly] at hpos
    exact nonneg_of_mul_nonneg_right hpos hg
  · intro h
    have hpos := mul_nonneg hg.le h
    rw [hpoly] at hpos
    exact nonneg_of_mul_nonneg_right hpos hf

end SPR.N7.EndpointCertificate
