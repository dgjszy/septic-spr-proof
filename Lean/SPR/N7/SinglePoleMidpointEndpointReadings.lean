import SPR.N7.SinglePoleMidpointNormalizedWidth
import SPR.N7.SinglePoleMidpointSpectrum
import SPR.N7.SinglePolePriceTransport
import SPR.N7.SinglePoleMidpointMassReadout

/-!
# Transporting the exact midpoint price and top width

The two early readings do not increase, the late reading
stays the same before normalization, and the top width does
not decrease. The negative price retains exactly its original
test point and the same relative bound.
-/

namespace SPR.N7

open Polynomial Finset

/-- The two-monomial midpoint width preserves the relative
price and cubic-width margins at fixed geometry. -/
theorem MidpointMotionContext.endpoint_readings (P : MidpointMotionContext)
    {z l m : ℝ} {w : Fin 4 → ℝ}
    (hl : 1 / 2 < l) (hlm : l < m) (hmv : m < P.v) (hv : P.v < 1)
    (hx : 0 < P.x) (hxu : P.x < 1 / 2)
    (hg : ∀ t, singlePoleContactFamily P.τ P.v z t = (t - l) * (t - m))
    (hw : w ∈ stdSimplex ℝ (Fin 4)) (hc : P.compatibility z w = 0) (h₃ : 0 < w 3) :
    ∃ W ∈ stdSimplex ℝ (Fin 4), W 1 = 0 ∧ W 2 = 0 ∧ P.compatibility z W = 0 ∧
      ∃ s : ℝ, 0 < s ∧ w 3 ≤ s * W 3 ∧
        s * P.lateRead z W P.v = P.lateRead z w P.v ∧
        s * P.testRead z W ≤ P.testRead z w := by
  let L := 1 - l
  let M := 1 - m
  let a := (L * M) ^ 2
  let d := midpointWidthLateNum L M
  let e (p : ℝ) := midpointWidthEarlyNum L M (1 - p)
  have hM : m < 1 := hmv.trans hv
  have ha : 0 < a := sq_pos_of_pos (mul_pos (sub_pos.mpr (hlm.trans hM)) (sub_pos.mpr hM))
  have hx₁ : P.x < 1 := hxu.trans (hl.trans (hlm.trans hM))
  obtain ⟨W, s, hs, hW, hW₁, hW₂, hW₃, hCW, _, hmom, hchord⟩ :=
    P.transport_width hl hlm hM hg hw hc h₃
  let Uw := midpointWidthPolynomial w
  let UW := midpointWidthPolynomial W
  obtain ⟨H, I, N, hh, hi, hn, hS, hp, _, hH, hN, _⟩ :=
    P.read_spectrum hl.le hlm hmv hv hx₁ hg hw hc
  obtain ⟨H', I', N', hh', hi', hn', hS', hp', _, hH', hN', _⟩ :=
    P.read_spectrum hl.le hlm hmv hv hx₁ hg hW hCW
  have hI (p : ℝ) :
      a * I.eval p = (1 - p) * (∑ j, w j * d j) - (P.v - p) * (∑ j, w j * e p j) :=
    midpoint_early_mass_spectrum w hlm hM hw.2 hh hi (midpointWidthPolynomial_degree w)
      (fun j ↦ (midpointWidthPolynomial_coeff w j).symm) (midpointWidthPolynomial_at_one w hw) hS
  have hI' (p : ℝ) :
      a * I'.eval p = (1 - p) * (∑ j, W j * d j) - (P.v - p) * (∑ j, W j * e p j) :=
    midpoint_early_mass_spectrum W hlm hM hW.2 hh' hi' (midpointWidthPolynomial_degree W)
      (fun j ↦ (midpointWidthPolynomial_coeff W j).symm) (midpointWidthPolynomial_at_one W hW) hS'
  have hsI (p : ℝ) :
      a * (s * I'.eval p) =
        (1 - p) * (∑ j, w j * d j) - (P.v - p) * (s * ∑ j, W j * e p j) := by
    change s * (∑ j, W j * d j) = ∑ j, w j * d j at hmom
    calc
      _ = s * (a * I'.eval p) := by ring
      _ = s * ((1 - p) * (∑ j, W j * d j) - (P.v - p) * (∑ j, W j * e p j)) := by rw [hI']
      _ = (1 - p) * (s * ∑ j, W j * d j) - (P.v - p) * (s * ∑ j, W j * e p j) := by ring
      _ = _ := by rw [hmom]
  have hIle {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hpv : p ≤ P.v) :
      s * I'.eval p ≤ I.eval p := by
    have hE : (∑ j, w j * e p j) ≤ s * (∑ j, W j * e p j) :=
      hchord (1 - p) (sub_nonneg.mpr hp₁) (sub_le_self 1 hp₀)
    apply (mul_le_mul_iff_of_pos_left ha).mp
    rw [hsI, hI]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hE (sub_nonneg.mpr hpv)) _
  have hIeq : s * I'.eval P.v = I.eval P.v := by
    apply mul_left_cancel₀ ha.ne'
    rw [hsI, hI, sub_self, zero_mul, zero_mul]
  have huv := hl.trans (hlm.trans hmv)
  have hv₀ : 0 < P.v := hx.trans (hxu.trans huv)
  have hH₀ := (singlePole_eval_residual_transport (Or.inl rfl) (by norm_num : (0 : ℝ) < 1)
    hS hS').1 (hIle le_rfl (by norm_num) hv₀.le)
  have hH₁ := (singlePole_eval_residual_transport (Or.inr (Or.inl rfl)) (by norm_num : (1 / 2 : ℝ) < 1)
    hS hS').1 (hIle (by norm_num) (by norm_num) huv.le)
  have hHe := (singlePole_eval_residual_transport (Or.inr (Or.inr rfl)) hv hS hS').2 hIeq
  have hprice := singlePole_price_le_of_residual_transport hx hxu hl hlm hmv hv hn hn' hS hS'
    hp hp' hH₀ hH₁ hHe
  refine ⟨W, hW, hW₁, hW₂, hCW, s, hs, hW₃, ?_, ?_⟩
  · rw [hH, hH']
    exact hHe
  · rw [hN, hN']
    exact hprice

end SPR.N7
