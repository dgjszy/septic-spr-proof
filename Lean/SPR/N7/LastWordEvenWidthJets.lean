import Mathlib.Analysis.Calculus.Deriv.Polynomial
import SPR.N7.LastWordEvenWidthInterpolation
import SPR.N7.LastWordEvenWidthResidues

/-!
# The true late secant and repeated-point difference of the even width

The same three ordinary width residues determine the exact two
late divided differences. At the repeated point the derivative is
the actual polynomial quotient derivative.
-/

namespace SPR.N7

open Polynomial Filter
open scoped Topology

/-- On the true source interval its residue expression differentiates
at the same point as the ordinary polynomial quotient. -/
theorem lastWordEven_width_residue_slope {s a d f A B F κ : ℝ} {W : ℝ[X]}
    (hsa : s < a) (had : a < d) (hdf : d < f)
    (hR : ∀ t ∈ Set.Ioo a f,
      lastWordEvenRatio W s a f t = κ - B / (t - s) + A / (t - a) + F / (f - t)) :
    lastWordEvenRatioSlope W (lastWordEvenUpperCubic s a f) d =
      B / (d - s) ^ 2 - A / (d - a) ^ 2 + F / (f - d) ^ 2 := by
  let P := lastWordEvenUpperCubic s a f
  let g (t : ℝ) := W.eval t / P.eval t
  let r (t : ℝ) := κ - B / (t - s) + A / (t - a) + F / (f - t)
  have hds := (sub_pos.mpr (hsa.trans had)).ne'
  have hda := (sub_pos.mpr had).ne'
  have hfd := (sub_pos.mpr hdf).ne'
  have hPval (t : ℝ) : P.eval t = (t - s) * (t - a) * (f - t) := by
    simp [P, lastWordEvenUpperCubic]
  have hP : P.eval d ≠ 0 := by
    rw [hPval]
    exact mul_ne_zero (mul_ne_zero hds hda) hfd
  have hg := (W.hasDerivAt d).fun_div (P.hasDerivAt d) hP
  have hB := (hasDerivAt_const d B).fun_div ((hasDerivAt_id d).sub_const s) hds
  have hA := (hasDerivAt_const d A).fun_div ((hasDerivAt_id d).sub_const a) hda
  have hF := (hasDerivAt_const d F).fun_div ((hasDerivAt_id d).const_sub f) hfd
  have hr := (((hasDerivAt_const d κ).sub hB).add hA).add hF
  have hge : g =ᶠ[𝓝 d] r := by
    filter_upwards [Ioo_mem_nhds had hdf] with t ht
    unfold g r
    rw [hPval]
    exact hR t ht
  have hgg : HasDerivAt g (lastWordEvenRatioSlope W P d) d := by
    convert hg using 1
    unfold lastWordEvenRatioSlope
    field_simp [hP]
    <;> ring
  have hrr : HasDerivAt r (B / (d - s) ^ 2 - A / (d - a) ^ 2 + F / (f - d) ^ 2) d := by
    convert hr using 1
    simp only [id_eq, zero_mul, mul_one, mul_neg, sub_neg_eq_add, zero_add, zero_sub,
      neg_div, sub_neg_eq_add]
    ring
  exact hgg.unique (hrr.congr_of_eventuallyEq hge)

/-- Each ordinary width residue enters the late second difference with
its sign. The same expression includes a repeated first late point. -/
noncomputable def lastWordEvenWidthDifference (s a f A B F d e t : ℝ) : ℝ :=
  A / ((t - a) * (d - a) * (e - a)) - B / ((t - s) * (d - s) * (e - s)) +
    F / ((f - t) * (f - d) * (f - e))

/-- The late second differences and the first secant are exact. -/
theorem lastWordEven_width_residue_differences {s a d e f A B F κ : ℝ} {W : ℝ[X]}
    (hsa : s < a) (had : a < d) (hde : d < e) (hef : e < f)
    (hR : ∀ t ∈ Set.Ioo a f,
      lastWordEvenRatio W s a f t = κ - B / (t - s) + A / (t - a) + F / (f - t)) :
    let R := lastWordEvenRatio W s a f
    let G := lastWordEvenWidthDifference s a f A B F d e
    let m := (R e - R d) / (e - d)
    (∀ t ∈ Set.Ioo a d, R t - R e = (e - t) * ((d - t) * G t - m)) ∧
      (e - d) * G d = m - lastWordEvenRatioSlope W (lastWordEvenUpperCubic s a f) d := by
  let R := lastWordEvenRatio W s a f
  let G := lastWordEvenWidthDifference s a f A B F d e
  let m := (R e - R d) / (e - d)
  have hd := hde.trans hef
  have hae := had.trans hde
  have hds := (sub_pos.mpr (hsa.trans had)).ne'
  have hda := (sub_pos.mpr had).ne'
  have hes := (sub_pos.mpr (hsa.trans hae)).ne'
  have hea := (sub_pos.mpr hae).ne'
  have hfd := (sub_pos.mpr hd).ne'
  have hfe := (sub_pos.mpr hef).ne'
  have hed := (sub_pos.mpr hde).ne'
  have hRd := hR d ⟨had, hd⟩
  have hRe := hR e ⟨hae, hef⟩
  have hsec : m = B / ((d - s) * (e - s)) - A / ((d - a) * (e - a)) +
      F / ((f - d) * (f - e)) := by
    change (R e - R d) / (e - d) = _
    unfold R
    rw [hRd, hRe]
    field_simp [hds, hda, hes, hea, hfd, hfe, hed]
    ring
  refine ⟨?_, ?_⟩
  · intro t ht
    have hts := (sub_pos.mpr (hsa.trans ht.1)).ne'
    have hta := (sub_pos.mpr ht.1).ne'
    have hft := (sub_pos.mpr (ht.2.trans hd)).ne'
    have hRt := hR t ⟨ht.1, ht.2.trans hd⟩
    change R t - R e = (e - t) * ((d - t) * G t - m)
    rw [hsec]
    dsimp only [R, G]
    rw [hRt, hRe]
    unfold lastWordEvenWidthDifference
    field_simp [hts, hta, hft, hds, hda, hes, hea, hfd, hfe]
    ring
  · change (e - d) * G d = m - lastWordEvenRatioSlope W (lastWordEvenUpperCubic s a f) d
    rw [hsec, lastWordEven_width_residue_slope hsa had hd hR]
    unfold G lastWordEvenWidthDifference
    field_simp [hds, hda, hes, hea, hfd, hfe]
    ring

end SPR.N7
