import SPR.N7.FirstLoss
import SPR.Common.CompactPerturbation
import SPR.General.RadiusBound.AxisWronskian

/-!
# Seventh-order boxes with a fixed parity axis

The matching parity block gives a nonnegative pairing. At each of its
zeros, the opposite blocks have a common strict sign by the residue
sign of a Hurwitz polynomial. One positive compact perturbation pays
for all such zeros simultaneously, including the physical endpoints.
-/

namespace SPR.N7

open Polynomial Set SPR.General
open SPR.General.RadiusBound

noncomputable section

private theorem evenAxis_assemble' (F J : ℝ[X]) : evenAxis (assemble F J) = F := by
  ext j
  rw [coeff_evenAxis, coeff_assemble_even, ← mul_assoc, ← mul_pow]
  norm_num

private theorem oddAxis_assemble' (F J : ℝ[X]) : oddAxis (assemble F J) = J := by
  ext j
  rw [coeff_oddAxis, coeff_assemble_odd, ← mul_assoc, ← mul_pow]
  norm_num

private theorem degree_assemble_le_seven {F J : ℝ[X]}
    (hF : F.natDegree ≤ 3) (hJ : J.natDegree ≤ 3) : (assemble F J).natDegree ≤ 7 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · rw [show j = 2*(j/2) by omega, coeff_assemble_even,
      coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < j/2), mul_zero]
  · rw [show j = 2*(j/2)+1 by omega, coeff_assemble_odd,
      coeff_eq_zero_of_natDegree_lt (by omega : J.natDegree < j/2), mul_zero]

private theorem positive_product_of_same_nonzero_division {a b c : ℝ}
    (ha : 0 < a/c) (hb : 0 < b/c) : 0 < a*b := by
  have hne : c ≠ 0 := by
    intro h
    simp [h] at ha
  have hp := mul_pos ha hb
  rw [div_mul_div_comm] at hp
  exact (div_pos_iff_of_pos_right (mul_self_pos.mpr hne)).mp hp

private theorem strictRows_add_small {K : Box 7} {b g : RowSpace 7}
    (h₀ : ∀ r ∈ K.compactRows, 0 ≤ rowDot r b)
    (hpos : ∀ r ∈ K.compactRows, rowDot r b = 0 → 0 < rowDot r g) : K.StrictRows := by
  have hc (b : RowSpace 7) : Continuous (fun r : RowSpace 7 ↦ rowDot r b) :=
    (continuous_rowDot 7).comp (continuous_id.prodMk continuous_const)
  obtain ⟨ε,_,hε⟩ := SPR.compact_positive_perturbation K.isCompact_compactRows
    (hc b) (hc g) h₀ hpos
  refine ⟨b+ε • g, fun r hr ↦ ?_⟩
  have h : rowDot r (b+ε • g) = rowDot r b + ε*rowDot r g := by
    simp only [rowDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun j _ ↦ by ring)
  rw [h]
  exact hε r hr

/-- If all members share either parity axis, a stable seventh-order box
has an exact-seventh-degree common strict numerator. -/
theorem hasSPR_of_fixed_axis {K : Box 7} (hs : K.Stable)
    (hfixed : (∀ a, K.Contains a → evenAxis a = evenAxis (monicPoly K.lower)) ∨
      (∀ a, K.Contains a → oddAxis a = oddAxis (monicPoly K.lower))) : K.HasSPR := by
  let c := monicPoly K.lower
  have hc : K.Contains c := K.contains_monicPoly _ (fun j ↦ ⟨le_rfl,K.ordered j⟩)
  have hc₁ : 1 ≤ c.natDegree := by rw [hc.2.1]; decide
  let E := assemble (evenAxis c) 0
  let O := assemble 0 (oddAxis c)
  have hE : E.natDegree ≤ 7 := degree_assemble_le_seven
    (evenAxis_degree_le hc.2.1.le) (by simp)
  have hO : O.natDegree ≤ 7 := degree_assemble_le_seven
    (by simp) (oddAxis_degree_le hc.2.1.le)
  let e : RowSpace 7 := fun j ↦ E.coeff j
  let o : RowSpace 7 := fun j ↦ O.coeff j
  have he : numeratorPoly e = E := numeratorPoly_eq_of_degree hE
  have ho : numeratorPoly o = O := numeratorPoly_eq_of_degree hO
  have hEc : E.coeff 0 = c.coeff 0 := by
    change E.coeff (2*0) = _
    dsimp only [E]
    rw [coeff_assemble_even,coeff_evenAxis]
    norm_num
  have hOc : O.coeff 0 = 0 := by
    change O.coeff (2*0) = 0
    dsimp only [O]
    rw [coeff_assemble_even]
    simp
  have hEn : E.coeff 7 = 0 := by
    change E.coeff (2*3+1) = _
    dsimp only [E]
    rw [coeff_assemble_odd]
    simp
  have hOn : O.coeff 7 = 1 := by
    have hcn : c.coeff 7 = 1 := (congrArg c.coeff hc.2.1.symm).trans hc.1
    change O.coeff (2*3+1) = _
    dsimp only [O]
    rw [coeff_assemble_odd,coeff_oddAxis]
    norm_num [hcn]
  have hc₀ : 0 < c.coeff 0 := Hurwitz.hurwitz_coeff_pos (hs c hc)
    (by rw [hc.1.leadingCoeff]; norm_num) 0 (Nat.zero_le _)
  have hpair {a : ℝ[X]} (ha : K.Contains a) (w : ℝ) :
      let t := w^2
      let u := t/(1+t)
      rowDot (compactRow a u) e =
        (evenAxis c).eval t * (evenAxis a).eval t / (1+t)^7 ∧
      rowDot (compactRow a u) o =
        (t * ((oddAxis c).eval t * (oddAxis a).eval t)) / (1+t)^7 := by
    dsimp only
    constructor
    · rw [rowDot_at_frequency ha.2.1.le, he, pairing_axes]
      simp [E,evenAxis_assemble',oddAxis_assemble']
    · rw [rowDot_at_frequency ha.2.1.le, ho, pairing_axes]
      simp [O,evenAxis_assemble',oddAxis_assemble',mul_assoc]
  have hzero {a : ℝ[X]} (ha : K.Contains a) :
      0 < rowDot (compactRow a 0) e ∧ rowDot (compactRow a 0) o = 0 := by
    have ha₀ : 0 < a.coeff 0 := Hurwitz.hurwitz_coeff_pos (hs a ha)
      (by rw [ha.1.leadingCoeff]; norm_num) 0 (Nat.zero_le _)
    rw [rowDot_compactRow_zero, rowDot_compactRow_zero]
    change 0 < E.coeff 0 * a.coeff 0 ∧ O.coeff 0 * a.coeff 0 = 0
    rw [hEc,hOc,zero_mul]
    exact ⟨mul_pos hc₀ ha₀,rfl⟩
  have hone {a : ℝ[X]} (ha : K.Contains a) :
      rowDot (compactRow a 1) e = 0 ∧ 0 < rowDot (compactRow a 1) o := by
    have hn : a.coeff 7 = 1 := (congrArg a.coeff ha.2.1.symm).trans ha.1
    rw [rowDot_compactRow_one ha.2.1.le, rowDot_compactRow_one ha.2.1.le]
    change E.coeff 7 * a.coeff 7 = 0 ∧ 0 < O.coeff 7 * a.coeff 7
    rw [hEn,hOn,hn,mul_one,mul_one]
    exact ⟨rfl,zero_lt_one⟩
  have hfinite {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
      ∃ w : ℝ, 0 < w^2 ∧ w^2/(1+w^2) = u := by
    obtain ⟨w,hw⟩ := finite_compactification_surj hu.1.le hu.2
    have hw₀ : w ≠ 0 := by
      intro h
      subst w
      simp at hw
      exact hu.1.ne' hw.symm
    exact ⟨w,sq_pos_of_ne_zero hw₀,hw⟩
  have hmem (r : RowSpace 7) (hr : r ∈ K.compactRows) :
      ∃ a : ℝ[X], ∃ u ∈ Icc (0:ℝ) 1, K.Contains a ∧ r = compactRow a u := by
    obtain ⟨⟨a,u⟩,⟨ha,hu⟩,rfl⟩ := hr
    exact ⟨monicPoly a,u,hu,K.contains_monicPoly a (Box.mem_coefficients_iff.mp ha),rfl⟩
  have hstrict : K.StrictRows := by
    rcases hfixed with hF | hJ
    · have hbase (r : RowSpace 7) (hr : r ∈ K.compactRows) :
          0 ≤ rowDot r e ∧ (rowDot r e = 0 → 0 < rowDot r o) := by
        obtain ⟨a,u,hu,ha,rfl⟩ := hmem r hr
        rcases eq_or_lt_of_le hu.1 with h | h
        · rw [← h]
          exact ⟨(hzero ha).1.le, fun he ↦ ((hzero ha).1.ne' he).elim⟩
        rcases lt_or_eq_of_le hu.2 with h' | rfl
        · have ha₁ : 1 ≤ a.natDegree := by rw [ha.2.1]; decide
          obtain ⟨w,hw,rfl⟩ := hfinite ⟨h,h'⟩
          obtain ⟨p,q⟩ := hpair ha w
          have hfa : evenAxis a = evenAxis c := hF a ha
          rw [hfa] at p
          refine ⟨?_, fun hz ↦ ?_⟩
          · rw [p]
            exact div_nonneg (mul_self_nonneg _) (by positivity)
          rw [p] at hz
          have hroot : (evenAxis c).eval (w^2) = 0 := by
            have hne : (1+w^2:ℝ)^7 ≠ 0 := by positivity
            exact mul_self_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hne)
          have hJc := residue_odd_even_neg (hs c hc) hc₁ hw hroot
          have hJa := residue_odd_even_neg (hs a ha) ha₁ hw (by rw [hfa]; exact hroot)
          rw [hfa] at hJa
          have hprod := positive_product_of_same_nonzero_division
            (show 0 < -(oddAxis c).eval (w^2)/(evenAxis c).derivative.eval (w^2) by
              rw [neg_div]; exact neg_pos.mpr hJc)
            (show 0 < -(oddAxis a).eval (w^2)/(evenAxis c).derivative.eval (w^2) by
              rw [neg_div]; exact neg_pos.mpr hJa)
          rw [neg_mul_neg] at hprod
          rw [q]
          exact div_pos (mul_pos hw hprod) (by positivity)
        · exact ⟨(hone ha).1.ge,fun _ ↦ (hone ha).2⟩
      exact strictRows_add_small (fun r hr ↦ (hbase r hr).1) (fun r hr ↦ (hbase r hr).2)
    · have hbase (r : RowSpace 7) (hr : r ∈ K.compactRows) :
          0 ≤ rowDot r o ∧ (rowDot r o = 0 → 0 < rowDot r e) := by
        obtain ⟨a,u,hu,ha,rfl⟩ := hmem r hr
        rcases eq_or_lt_of_le hu.1 with h | h
        · rw [← h]
          exact ⟨(hzero ha).2.ge, fun _ ↦ (hzero ha).1⟩
        rcases lt_or_eq_of_le hu.2 with h' | rfl
        · have ha₁ : 1 ≤ a.natDegree := by rw [ha.2.1]; decide
          obtain ⟨w,hw,rfl⟩ := hfinite ⟨h,h'⟩
          obtain ⟨p,q⟩ := hpair ha w
          have hja : oddAxis a = oddAxis c := hJ a ha
          rw [hja] at q
          refine ⟨?_, fun hz ↦ ?_⟩
          · rw [q]
            exact div_nonneg (mul_nonneg hw.le (mul_self_nonneg _)) (by positivity)
          rw [q] at hz
          have hroot : (oddAxis c).eval (w^2) = 0 := by
            have hne : (1+w^2:ℝ)^7 ≠ 0 := by positivity
            exact mul_self_eq_zero.mp
              ((mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right hne)).resolve_left hw.ne')
          have hFc := residue_even_odd_pos (hs c hc) hc₁ hw hroot
          have hFa := residue_even_odd_pos (hs a ha) ha₁ hw (by rw [hja]; exact hroot)
          rw [hja] at hFa
          rw [p]
          exact div_pos (positive_product_of_same_nonzero_division hFc hFa) (by positivity)
        · exact ⟨(hone ha).2.le,fun he ↦ ((hone ha).2.ne' he).elim⟩
      exact strictRows_add_small (fun r hr ↦ (hbase r hr).1) (fun r hr ↦ (hbase r hr).2)
  obtain ⟨b,hb,_,_,hpos⟩ := K.exists_numerator_of_strictRows hs hstrict
  exact ⟨b,hb,hpos⟩

end

end SPR.N7
