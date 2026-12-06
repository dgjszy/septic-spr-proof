import SPR.General.RadiusBound.Axes

/-!
# Coprimality of the two parity polynomials

A common complex parity root would give two opposite roots of the
original polynomial. A single factor at the origin is harmless
because in that case the odd axis there has nonzero constant term.
-/

namespace SPR.General

open Polynomial Complex
open RadiusBound (evenAxis oddAxis assemble assemble_axes coeff_oddAxis)

noncomputable section

/-- The two signed axes reconstruct complex evaluation at any argument. -/
theorem value_from_axes (p : ℝ[X]) (z : ℂ) :
    Segment.value p z =
      (evenAxis p).eval₂ (algebraMap ℝ ℂ) (-(z ^ 2)) +
        z * (oddAxis p).eval₂ (algebraMap ℝ ℂ) (-(z ^ 2)) := by
  conv_lhs => rw [← assemble_axes p]
  change aeval z (assemble (evenAxis p) (oddAxis p)) =
    aeval (-(z ^ 2)) (evenAxis p) + z * aeval (-(z ^ 2)) (oddAxis p)
  have h (q : ℝ[X]) :
      aeval z (expand ℝ 2 (q.comp (-X))) = aeval (-(z ^ 2)) q := by
    rw [expand_aeval, aeval_comp, map_neg, aeval_X]
  simp only [assemble, map_add, map_mul, aeval_X, h]

private theorem value_factor (d : ℝ[X]) (e : ℕ) (z : ℂ) :
    Segment.value (X ^ e * d) z = z ^ e * Segment.value d z := by
  simp [Segment.value, eval₂_mul]

/-- The parity axes are coprime for a Hurwitz polynomial with at most
one additional root at the origin. -/
theorem isCoprime_axes_of_hurwitz_factor {b d : ℝ[X]} {e : ℕ}
    (he : e ≤ 1) (hb : b = X ^ e * d) (hd : IsHurwitz d) :
    IsCoprime (evenAxis b) (oddAxis b) := by
  classical
  let F := (evenAxis b).map (algebraMap ℝ ℂ)
  let G := (oddAxis b).map (algebraMap ℝ ℂ)
  apply (Polynomial.isCoprime_map (algebraMap ℝ ℂ)).mp
  change IsCoprime F G
  by_contra hcop
  have hdeg : (EuclideanDomain.gcd F G).degree ≠ 0 := by
    intro h
    exact hcop (EuclideanDomain.gcd_isUnit_iff.mp (isUnit_iff_degree_eq_zero.mpr h))
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (EuclideanDomain.gcd F G) hdeg
  obtain ⟨hyF, hyG⟩ := isRoot_gcd_iff_isRoot_left_right.mp hy
  have hF : (evenAxis b).eval₂ (algebraMap ℝ ℂ) y = 0 := by
    simpa only [IsRoot, F, eval_map] using hyF
  have hG : (oddAxis b).eval₂ (algebraMap ℝ ℂ) y = 0 := by
    simpa only [IsRoot, G, eval_map] using hyG
  have hbzero (z : ℂ) (hz : -(z ^ 2) = y) : Segment.value b z = 0 := by
    rw [value_from_axes, hz, hF, hG, mul_zero, add_zero]
  by_cases h0 : y = 0
  · rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · have h := hbzero 0 (by simp [h0])
      rw [hb, pow_zero, one_mul] at h
      exact Segment.value_ne_zero hd (by simp) h
    · have h := hG
      rw [h0, eval₂_at_zero, coeff_oddAxis, hb, pow_one] at h
      norm_num [coeff_X_mul] at h
      have hd0 : Segment.value d 0 = 0 := by
        rw [Segment.value, eval₂_at_zero, h, map_zero]
      exact Segment.value_ne_zero hd (by simp) hd0
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-y) (n := 2) (by decide)
  have hz' : -(z ^ 2) = y := by rw [hz, neg_neg]
  have hnz : z ≠ 0 := by
    intro hz0
    exact h0 (by simpa [hz0] using hz'.symm)
  have hroot (v : ℂ) (hv : v ≠ 0) (hv' : -(v ^ 2) = y) :
      Segment.value d v = 0 := by
    have h := hbzero v hv'
    rw [hb, value_factor] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hv)
  rcases le_total 0 z.re with h | h
  · exact Segment.value_ne_zero hd h (hroot z hnz hz')
  · exact Segment.value_ne_zero hd (z := -z) (by simpa using h)
      (hroot (-z) (neg_ne_zero.mpr hnz) (by simpa only [neg_sq] using hz'))

end

end SPR.General
