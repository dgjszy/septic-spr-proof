import SPR.N7.Widths
import SPR.General.WeakAxisRoots
import SPR.General.PairingContacts

/-!
# The actual weak polynomial at seventh-order first loss

The unit weak coefficient vector yields a nonzero real polynomial.
Its degree is six or seven, its leading coefficient is positive,
and its transfer ratio is strictly positive in the open right half-plane.
With both ordinary parity widths active, its only possible boundary
root is a simple root at the origin.
-/

namespace SPR.N7

open Polynomial Set SPR.General

noncomputable section

/-- A first-loss contact certificate determines an actual weak polynomial
of degree six or seven. The weak statement is on the whole original box
and all finite frequencies. The same polynomial has no root in the
open right half-plane. -/
theorem weakReference_properties {K : Box 7} (hs : K.Stable) (D : K.ContactCertificate) :
    let b := numeratorPoly D.weak
    b ≠ 0 ∧ (b.natDegree = 6 ∨ b.natDegree = 7) ∧ 0 < b.leadingCoeff ∧
      (∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w) ∧
      (∀ z : ℂ, 0 < z.re → Segment.value b z ≠ 0) := by
  let b := numeratorPoly D.weak
  have hb : b.natDegree ≤ 7 := natDegree_numeratorPoly_le _
  have hb₀ : b ≠ 0 := by
    intro h
    have hweak : D.weak = 0 := by
      funext j
      have he : b.coeff j = D.weak j := coeff_numeratorPoly _ j
      simpa [h] using he.symm
    have hh := D.weak_norm
    simp [hweak] at hh
  have hweak (a : ℝ[X]) (ha : K.Contains a) (w : ℝ) :
      0 ≤ ratioRe a b w := by
    have hp : 0 < (1+w^2 : ℝ) := by positivity
    have hu : w^2/(1+w^2) ∈ Icc (0:ℝ) 1 :=
      ⟨by positivity,(div_le_one hp).2 (by linarith)⟩
    have hrow := D.weak_nonneg _ (K.compactRow_mem ha hu)
    rw [rowDot_at_frequency ha.2.1.le] at hrow
    have hpair := (le_div_iff₀ (pow_pos hp 7)).mp hrow
    have hpair' : 0 ≤ Segment.pairing a b w := by simpa [b] using hpair
    change 0 ≤ (Segment.value b (axis w) / Segment.value a (axis w)).re
    rw [show (Segment.value b (axis w) / Segment.value a (axis w)).re =
      Segment.pairing a b w / Complex.normSq (Segment.value a (axis w))
      from Segment.real_ratio a b w]
    exact div_nonneg hpair' (Complex.normSq_nonneg _)
  let a := monicPoly K.lower
  have ha : K.Contains a := K.contains_monicPoly _ (fun j ↦ ⟨le_rfl,K.ordered j⟩)
  obtain ⟨hlead,hd⟩ := weak_numerator_degree ha.1 ha.2.1 (hs a ha) hb hb₀ (hweak a ha)
  change b ≠ 0 ∧ (b.natDegree = 6 ∨ b.natDegree = 7) ∧ 0 < b.leadingCoeff ∧
    (∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w) ∧
    (∀ z : ℂ, 0 < z.re → Segment.value b z ≠ 0)
  refine ⟨hb₀,by omega,hlead,hweak,?_⟩
  intro z hz hzero
  have hpos := weak_ratio_interior ha.1 ha.2.1 (hs a ha) hb hb₀ (hweak a ha) hz
  simp [hzero] at hpos

/-- The weak numerator of a failed stable box is a strictly Hurwitz
polynomial times at most one power of the independent variable. The
factorization applies to the same unit witness as the contact rows. -/
theorem weakReference_factor {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) :
    ∃ (e : ℕ) (d : ℝ[X]), e ≤ 1 ∧
      numeratorPoly D.weak = X ^ e * d ∧ IsHurwitz d := by
  obtain ⟨hb, _, _, hw, _⟩ := weakReference_properties hs D
  obtain ⟨he, ho⟩ := active_parity_widths_of_failure hs hf
  have convert_width (parity : ℕ)
      (h : ∃ j : Fin 7, (j : ℕ) % 2 = parity ∧ 0 < width K j) :
      ∃ j : Fin 7, (j : ℕ) % 2 = parity ∧ K.lower j < K.upper j := by
    obtain ⟨j,hj,hw⟩ := h
    exact ⟨j, hj, sub_pos.mp hw⟩
  exact weak_factor_hurwitz hs hb (natDegree_numeratorPoly_le _) hw
    (convert_width 0 he) (convert_width 1 ho)

end

end SPR.N7
