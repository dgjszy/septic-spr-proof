import SPR.General.RadiusBound.PartialFractions

/-!
# Monotonicity of an interlacing quotient between its poles

A monic numerator of one more degree has affine polynomial part with
slope one. On any interval avoiding the poles, negative residues then
force strict increase. This is the comparison used in the contact cells.
-/

namespace SPR.General

open Polynomial
open RadiusBound

noncomputable section

/-- Two points in the same pole gap are strictly ordered by the quotient
of a one-degree-higher monic polynomial with negative residues. -/
theorem eval_ratio_lt_of_negative_residues {ι : Type*} [Fintype ι]
    {e : ι → ℝ} (he : Function.Injective e) {A B : ℝ[X]} (hA : A = nodeProduct e)
    (hB : B.Monic) (hd : B.natDegree = Fintype.card ι + 1)
    (hres : ∀ i, residue A B e i < 0) {x y : ℝ} (hxy : x < y)
    (hgap : ∀ i, 0 < (x - e i) * (y - e i)) :
    B.eval x / A.eval x < B.eval y / A.eval y := by
  classical
  let n := Fintype.card ι
  have hAm : A.Monic := hA ▸ nodeProduct_monic e
  have hAd : A.natDegree = n := hA ▸ nodeProduct_degree e
  have hA' : A = C A.leadingCoeff * nodeProduct e := by
    rw [hAm.leadingCoeff, C_1, one_mul, hA]
  obtain ⟨Q, hQd, hQ⟩ := partialFraction_polynomial hAm.ne_zero he hA' hd.le
  have hcoeff (i : ι) : (C (A.leadingCoeff * residue A B e i) *
      nodeOmit e i).coeff (n + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt
      ((natDegree_C_mul_le ..).trans_lt ((nodeOmit_degree_le e i).trans_lt (Nat.lt_succ_self n)))
  have hq₁ : Q.coeff 1 = 1 := by
    have h := congrArg (fun p : ℝ[X] ↦ p.coeff (n + 1)) hQ
    have hb₁ : B.coeff (n + 1) = 1 := by rw [← hd, coeff_natDegree, hB.leadingCoeff]
    have ha₁ : A.coeff n = 1 := by rw [← hAd, coeff_natDegree, hAm.leadingCoeff]
    change B.coeff (n + 1) =
      (A * Q + ∑ i, C (A.leadingCoeff * residue A B e i) * nodeOmit e i).coeff (n + 1) at h
    rw [hb₁, coeff_add, coeff_mul_add_eq_of_natDegree_le hAd.le hQd, ha₁,
      one_mul, finsetSum_coeff] at h
    simpa only [hcoeff, Finset.sum_const_zero, add_zero] using h.symm
  have hqeval (z : ℝ) : Q.eval z = Q.coeff 0 + z := by
    rw [eval_eq_sum_range' (show Q.natDegree < 2 by omega), Finset.sum_range_succ,
      Finset.sum_range_one, hq₁, pow_zero, mul_one, pow_one, one_mul]
  have hne (i : ι) : x - e i ≠ 0 ∧ y - e i ≠ 0 := by
    constructor <;> intro hi <;> simpa [hi] using hgap i
  have hAx : A.eval x ≠ 0 := by
    rw [hA, eval_nodeProduct]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ (hne i).1)
  have hAy : A.eval y ≠ 0 := by
    rw [hA, eval_nodeProduct]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ (hne i).2)
  have hres_le (i : ι) : residue A B e i / (x - e i) ≤ residue A B e i / (y - e i) := by
    have hdiff : residue A B e i / (y - e i) - residue A B e i / (x - e i) =
        residue A B e i * (x - y) / ((x - e i) * (y - e i)) := by
      field_simp [(hne i).1, (hne i).2]
      ring
    apply sub_nonneg.mp
    rw [hdiff]
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (hres i).le (sub_nonpos.mpr hxy.le))
      (hgap i).le
  rw [partialFraction_eval hA' hQ hAx, partialFraction_eval hA' hQ hAy, hqeval, hqeval]
  exact add_lt_add_of_lt_of_le (by linarith only [hxy]) (Finset.sum_le_sum (fun i _ ↦ hres_le i))

end

end SPR.General
