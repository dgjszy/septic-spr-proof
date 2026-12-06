import SPR.N7.DirectHeadPrice
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Real inequalities for the reciprocal quadratic factors

The two bounds depend on the ordinary width derivative at the physical
origin. Expanding the reciprocal quadratic cross-products makes the
needed comparison on the real parameter axis.
-/

namespace SPR.N7

open Set Filter

/-- The ordinary quadratic cofactor in the positive parameter. -/
def contactCofactor (s d q : ℝ) : ℝ := q ^ 2 + s * q + d

/-- Its reciprocal quadratic, after clearing the negative inverse. -/
def reciprocalCofactor (s d q : ℝ) : ℝ := 1 - s * q + d * q ^ 2

private theorem coordinate_positiveMono {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    headCoordinate x < headCoordinate y := by
  have hi := (inv_lt_inv₀ (hx.trans hxy) hx).mpr hxy
  unfold headCoordinate
  linarith only [hxy, hi]

private theorem large_cofactor_origin_square {h s d : ℝ} (hh : 0 < h)
    (hd : 1 < d) (hgate : 0 ≤ 2 * d * headCoordinate h + s * (d - 1))
    (hn : ∀ q > h, 0 < reciprocalCofactor s d q) : 1 ≤ d * h ^ 2 := by
  have hdpos := zero_lt_one.trans hd
  let A := Real.sqrt d
  have hA : 0 < A := Real.sqrt_pos.mpr hdpos
  have hAsq : A ^ 2 = d := Real.sq_sqrt hdpos.le
  have hInv : 0 < A⁻¹ := inv_pos.mpr hA
  have hInvSq : d * (A⁻¹) ^ 2 = 1 := by
    rw [← hAsq]
    field_simp [hA.ne']
  have hep : A⁻¹ ≤ h := by
    by_cases hsmall : s ≤ 2 * A
    · have he : 2 * d * headCoordinate A⁻¹ = -2 * A * (d - 1) := by
        unfold headCoordinate
        rw [inv_inv, ← hAsq]
        field_simp [hA.ne']
        ring
      have hs := mul_le_mul_of_nonneg_right hsmall (sub_nonneg.mpr hd.le)
      have hle : headCoordinate A⁻¹ ≤ headCoordinate h := by
        apply le_of_mul_le_mul_left ?_ (mul_pos (by norm_num : (0 : ℝ) < 2) hdpos)
        rw [he]
        linarith only [hs, hgate]
      by_contra! hh'
      exact hle.not_gt (coordinate_positiveMono hh hh')
    · have hl : 2 * A < s := lt_of_not_ge hsmall
      have hD : 0 < s ^ 2 - 4 * d := by
        have hSq := (sq_lt_sq₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA.le)
          ((mul_pos (by norm_num : (0 : ℝ) < 2) hA).trans hl).le).mpr hl
        nlinarith only [hSq, hAsq]
      let Δ := Real.sqrt (s ^ 2 - 4 * d)
      let r := (s + Δ) / (2 * d)
      have hΔ : 0 < Δ := Real.sqrt_pos.mpr hD
      have hΔsq : Δ ^ 2 = s ^ 2 - 4 * d := Real.sq_sqrt hD.le
      have hroot : reciprocalCofactor s d r = 0 := by
        unfold reciprocalCofactor r
        field_simp [hdpos.ne']
        nlinarith only [hΔsq]
      have hr : r ≤ h := by
        by_contra! hh'
        exact (hn r hh').ne' hroot
      have hir : A⁻¹ < r := by
        unfold r
        apply (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hdpos)).mpr
        have he : A⁻¹ * (2 * d) = 2 * A := by
          rw [← hAsq]
          field_simp [hA.ne']
        rw [he]
        exact hl.trans (lt_add_of_pos_right _ hΔ)
      exact hir.le.trans hr
  have hsq := (sq_le_sq₀ hInv.le hh.le).mpr hep
  calc
    1 = d * (A⁻¹) ^ 2 := hInvSq.symm
    _ ≤ d * h ^ 2 := mul_le_mul_of_nonneg_left hsq hdpos.le

/-- For a cofactor of leading width coefficient greater than one,
the cross-product comparison at any larger parameter is controlled
by the physical origin. -/
theorem large_reciprocal_cofactor_bound {h s d q : ℝ}
    (hh : 0 < h)
    (hd : 1 < d) (hgate : 0 ≤ 2 * d * headCoordinate h + s * (d - 1))
    (hn : ∀ q > h, 0 < reciprocalCofactor s d q) (hhq : h < q) :
    (q - h) ^ 2 * contactCofactor s d q ≤
      (1 + q * h) ^ 2 * reciprocalCofactor s d q := by
  have hhs := large_cofactor_origin_square hh hd hgate hn
  have hq := hh.trans hhq
  have hQh : 0 ≤ reciprocalCofactor s d h := by
    have hc : Continuous (reciprocalCofactor s d) := by unfold reciprocalCofactor; fun_prop
    apply ge_of_tendsto (hc.continuousAt.continuousWithinAt (s := Ioi h))
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (hn q hq).le
  let K := d * h ^ 2 - 1
  let S := 2 * h * (d + 1) - s * (1 + h ^ 2)
  have hK : 0 ≤ K := sub_nonneg.mpr hhs
  have hfactor {t : ℝ} (ht : t ≠ 0) :
      (1 + t * h) ^ 2 * reciprocalCofactor s d t - (t - h) ^ 2 * contactCofactor s d t =
        (t ^ 2 + 1) * t * (K * headCoordinate t + S) := by
    unfold reciprocalCofactor contactCofactor K S headCoordinate
    field_simp [ht]
    ring
  have hbase : 0 ≤ K * headCoordinate h + S := by
    have he := hfactor hh.ne'
    rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] at he
    have hn' : 0 ≤ (h ^ 2 + 1) * h * (K * headCoordinate h + S) := by
      rw [← he]
      exact mul_nonneg (sq_nonneg _) hQh
    exact nonneg_of_mul_nonneg_right hn' (mul_pos (by positivity) hh)
  have hshift : K * headCoordinate h + S ≤ K * headCoordinate q + S :=
    add_le_add (mul_le_mul_of_nonneg_left (coordinate_positiveMono hh hhq).le hK) le_rfl
  apply sub_nonneg.mp
  rw [hfactor hq.ne']
  exact mul_nonneg (mul_nonneg (by positivity) hq.le) (hbase.trans hshift)

/-- A width coefficient below one forces a nonpositive cofactor linear
coefficient and an upper bound by the square of the parameter. -/
theorem small_reciprocal_cofactor_bound {o s d q : ℝ} (ho : o < 0)
    (hd : 0 ≤ d) (hd' : d < 1) (hgate : 0 ≤ 2 * d * o + s * (d - 1))
    (hq : 0 < q) (hoq : o ≤ headCoordinate q) :
    s ≤ 0 ∧ contactCofactor s d q ≤ q ^ 2 * reciprocalCofactor s d q := by
  have hs : s ≤ 0 := by
    by_contra! h
    have he := mul_neg_of_pos_of_neg h (sub_neg.mpr hd')
    have ho' := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * d) ho.le
    linarith only [hgate, he, ho']
  refine ⟨hs, ?_⟩
  have hdo : s ≤ d * o := by
    have he := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 1 + d) hs
    nlinarith only [he, hgate]
  have hdt : s ≤ d * headCoordinate q :=
    hdo.trans (mul_le_mul_of_nonneg_left hoq hd)
  have he : q ^ 2 * reciprocalCofactor s d q - contactCofactor s d q =
      (q ^ 2 + 1) * q * (d * headCoordinate q - s) := by
    unfold reciprocalCofactor contactCofactor headCoordinate
    field_simp [hq.ne']
    ring
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (mul_nonneg (by positivity) hq.le) (sub_nonneg.mpr hdt)

end SPR.N7
