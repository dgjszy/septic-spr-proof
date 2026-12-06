import SPR.N7.DirectFivePositiveShift
import SPR.N7.DirectFiveQuadraticCases

/-!
# The common-zero terminal chart

The degree-six reduced spectra share the ordinary quadratic width
scaled by the exact cubic gain. The same three reference poles and
the original two strict costs are kept for the real-root analysis.
-/

namespace SPR.N7.DirectFiveGeometry

open Polynomial Set

/-- The reduced spectra, poles and strict costs of the zero-shift face. -/
structure ReducedChart (F : DirectFiveGeometry) (w : ℝ) where
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ
  H : ℝ[X]
  first_gap : c₁ ∈ Ioo F.f F.u
  second_gap : c₂ ∈ Ioo F.v F.a
  last_gap : c₃ ∈ Ioo F.b w
  residual_monic : H.Monic
  residual_degree : H.natDegree = 2
  residual_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ H.eval t
  lower_factor : F.zeroShiftLower w = F.jets.doubleContact ^ 2 * H
  gain_pos : 0 < F.jets.gain w 0
  width_degree : F.width.natDegree ≤ 2
  reference_factor :
    F.jets.curve w 0 = C (F.jets.gain w 0) * sourceTriple c₁ c₂ c₃
  chord_cost : 0 < F.chordSlack (F.jets.gain w 0)
  head_cost :
    F.jets.gain w 0 * F.width.eval F.v / F.jets.doubleContact.eval F.v +
      F.jets.doubleContact.eval 0 * H.eval 0 / (sourceTriple c₁ c₂ c₃).eval 0 < F.v

namespace ReducedChart

variable {F : DirectFiveGeometry} {w : ℝ} (E : F.ReducedChart w)

/-- The normalized cubic reference. -/
noncomputable def reference : ℝ[X] := sourceTriple E.c₁ E.c₂ E.c₃

/-- The cubic whose square is the reduced upper spectrum. -/
noncomputable def upper (_ : F.ReducedChart w) : ℝ[X] := sourceTriple F.u F.v w

/-- The ordinary width after multiplication by the exact terminal gain. -/
noncomputable def width (_ : F.ReducedChart w) : ℝ[X] := C (F.jets.gain w 0) * F.width

/-- The scaled ordinary width is strictly positive at every positive
coordinate. -/
theorem width_pos {t : ℝ} (ht : 0 < t) : 0 < E.width.eval t := by
  rw [width, eval_mul, eval_C]
  exact mul_pos E.gain_pos (F.width_pos t ht)

/-- The difference of the two reduced spectra has the exact reference
cubic and the same scaled ordinary width. -/
theorem spectrum_difference :
    E.upper ^ 2 - E.reference * E.width = F.jets.doubleContact ^ 2 * E.H := by
  have hs : E.upper ^ 2 = F.upperSquares w := by
    apply Polynomial.funext
    intro t
    simp only [upper, upperSquares, sourceTriple_eval, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    ring
  rw [hs, ← E.lower_factor, zeroShiftLower, E.reference_factor, width]
  change F.upperSquares w - E.reference * (C (F.jets.gain w 0) * F.width) =
    F.upperSquares w - F.width * (C (F.jets.gain w 0) * E.reference)
  ring

/-- The head inequality in terms of the normalized reference and the
scaled ordinary width. -/
theorem head_cost_normalized :
    E.width.eval F.v / F.jets.doubleContact.eval F.v +
      F.jets.doubleContact.eval 0 * E.H.eval 0 / E.reference.eval 0 < F.v := by
  rw [width, eval_mul, eval_C]
  exact E.head_cost

/-- The chord inequality in terms of the scaled ordinary width. -/
theorem chord_cost_normalized :
    0 < 1 + (E.width.eval F.b / F.earlyProduct F.b -
      E.width.eval F.a / F.earlyProduct F.a) / (F.b - F.a) := by
  simp only [width, eval_mul, eval_C]
  have h := E.chord_cost
  unfold chordSlack at h
  convert h using 1
  ring

end ReducedChart

/-- The zero-shift terminal data give the actual normalized reduced
spectra and both strict comparison costs. -/
theorem Terminal.reduced_chart {F : DirectFiveGeometry} {p w₀ : ℝ} (T : F.Terminal p w₀)
    (hp : 0 < p) (hwidth : F.width.natDegree ≤ 2) (hβ : T.shift = 0)
    (hc : 0 < F.chordSlack (F.jets.gain T.w T.shift)) (hh : 0 < F.headSlack T.w T.shift) :
    Nonempty (F.ReducedChart T.w) := by
  obtain ⟨H, hHm, hHd, hHn, hFactor, c₁, h₁, c₂, h₂, c₃, h₃, hRef, hHead⟩ :=
    T.zero_shift_origin_head F hp hwidth hβ hh
  have hg := T.gain_pos
  rw [hβ] at hg hc
  exact ⟨⟨c₁, c₂, c₃, H, h₁, h₂, h₃, hHm, hHd, hHn, hFactor, hg, hwidth, hRef, hc, hHead⟩⟩

end SPR.N7.DirectFiveGeometry
