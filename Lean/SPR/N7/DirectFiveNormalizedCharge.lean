import SPR.N7.DirectFiveDefiniteBudget
import SPR.N7.DirectFiveAffineNormalization

/-!
# The head budget under affine normalization

The pole derivative and the fixed double-contact factor have the
same affine degree. The remaining factors cancel against the
translated physical frequency so each signed head charge is preserved.
-/

namespace SPR.N7.DirectFiveGeometry.ReducedChart

open Polynomial

/-- The signed head charge in normalized coordinates, with the
physical origin at `o`. -/
noncomputable def normalizedHeadCharge (D A : ℝ[X]) (v o t : ℝ) : ℝ :=
  -(A.eval t / D.derivative.eval t) / (v - t) * (t ^ 2 + 4) / (t - o)

private theorem normalizedCoordinate_sub (z s x y : ℝ) :
    normalizedCoordinate z s x - normalizedCoordinate z s y = (x - y) / s := by
  unfold normalizedCoordinate
  rw [← sub_div]
  congr 1
  ring

/-- The derivative of a signed cubic factored into three real poles. -/
theorem sourceTriple_derivative_eval (x y z t : ℝ) :
    (sourceTriple x y z).derivative.eval t =
      -((x - t) * (y - t) + (x - t) * (z - t) + (y - t) * (z - t)) := by
  simp [sourceTriple, derivative_mul, derivative_sub]
  ring

/-- The signed middle or tail head price is invariant under the
affine normalization of the positive-definite residual. -/
theorem normalizedHeadCharge_eq {F : DirectFiveGeometry} {w : ℝ}
    (E : F.ReducedChart w) {z ε t : ℝ} (hε : 0 < ε)
    (hH : E.H = (X - C z) ^ 2 + C (ε ^ 2))
    (ht : t ≠ 0) (hv : F.v ≠ t) (hD : E.reference.derivative.eval t ≠ 0) :
    let s := ε / 2
    let r := normalizedCoordinate z s
    let D := sourceTriple (r E.c₁) (r E.c₂) (r E.c₃)
    let A := (X - C (r F.a)) * (X - C (r F.b))
    normalizedHeadCharge D A (r F.v) (r 0) (r t) =
      E.headWeight t * E.H.eval t / t := by
  dsimp only
  let s := ε / 2
  let r := normalizedCoordinate z s
  let D := sourceTriple (r E.c₁) (r E.c₂) (r E.c₃)
  let A := (X - C (r F.a)) * (X - C (r F.b))
  have hs : 0 < s := by unfold s; positivity
  change normalizedHeadCharge D A (r F.v) (r 0) (r t) = _
  have ha : A.eval (r t) = F.jets.doubleContact.eval t / s ^ 2 := by
    simp only [A, eval_mul, eval_sub, eval_X, eval_C, DirectFiveJets.doubleContact,
      jets, directFiveBaseJets]
    rw [show r t - r F.a = (t - F.a) / s from normalizedCoordinate_sub _ _ _ _,
      show r t - r F.b = (t - F.b) / s from normalizedCoordinate_sub _ _ _ _]
    field_simp [hs.ne']
  have hd : D.derivative.eval (r t) = E.reference.derivative.eval t / s ^ 2 := by
    unfold D reference
    rw [sourceTriple_derivative_eval, sourceTriple_derivative_eval]
    simp only [r, normalizedCoordinate_sub]
    field_simp [hs.ne']
  have hH' : (r t) ^ 2 + 4 = E.H.eval t / s ^ 2 := by
    rw [hH]
    simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C]
    unfold r normalizedCoordinate
    field_simp [hs.ne']
    have he : ε = 2 * s := by unfold s; ring
    rw [he]
    ring
  unfold normalizedHeadCharge headWeight
  rw [ha, hd, hH', show r F.v - r t = (F.v - t) / s from normalizedCoordinate_sub _ _ _ _,
    show r t - r 0 = t / s by
      rw [show r t - r 0 = (t - 0) / s from normalizedCoordinate_sub _ _ _ _, sub_zero]]
  field_simp [hs.ne', ht, sub_ne_zero.mpr hv, hD]

end SPR.N7.DirectFiveGeometry.ReducedChart
