import SPR.N7.DirectHermite
import SPR.N7.DirectFiveTransportAlgebra

/-!
# Parameter derivatives of the five-contact family

The two lower contacts are fixed. Their prescribed jets are obtained by
multiplying a fixed base by `(w - t)^2 (t + β)`. The two partial
derivatives combine along any differentiable parameter path.
-/

namespace SPR.N7

open Polynomial

/-- Two interpolation nodes and the values and slopes of the fixed base
ratio at those nodes. In the direct chart the base is
`(t-u)^2 (t-v)^2 / (t V₀(t))`. -/
structure DirectFiveJets where
  a : ℝ
  b : ℝ
  ja : ℝ
  jb : ℝ
  da : ℝ
  db : ℝ

namespace DirectFiveJets

variable (J : DirectFiveJets)

/-- The interpolant with the last root at `w` and negative outer root at `-β`. -/
noncomputable def curve (w β : ℝ) : ℝ[X] :=
  directHermite J.a J.b
    ((w - J.a) ^ 2 * ((J.a + β) * J.ja))
    ((w - J.b) ^ 2 * ((J.b + β) * J.jb))
    ((w - J.a) ^ 2 * ((J.a + β) * J.da + J.ja) - 2 * (w - J.a) * ((J.a + β) * J.ja))
    ((w - J.b) ^ 2 * ((J.b + β) * J.db + J.jb) - 2 * (w - J.b) * ((J.b + β) * J.jb))

/-- The polynomial of last-root partial derivatives of the four jets. -/
noncomputable def lastPartial (w β : ℝ) : ℝ[X] :=
  directHermite J.a J.b
    (2 * (w - J.a) * ((J.a + β) * J.ja))
    (2 * (w - J.b) * ((J.b + β) * J.jb))
    (2 * (w - J.a) * ((J.a + β) * J.da + J.ja) - 2 * ((J.a + β) * J.ja))
    (2 * (w - J.b) * ((J.b + β) * J.db + J.jb) - 2 * ((J.b + β) * J.jb))

/-- The polynomial of shift partial derivatives of the four jets. -/
noncomputable def shiftPartial (w : ℝ) : ℝ[X] :=
  directHermite J.a J.b
    ((w - J.a) ^ 2 * J.ja) ((w - J.b) ^ 2 * J.jb)
    ((w - J.a) ^ 2 * J.da - 2 * (w - J.a) * J.ja)
    ((w - J.b) ^ 2 * J.db - 2 * (w - J.b) * J.jb)

/-- The two fixed double-contact factors before squaring. -/
noncomputable def doubleContact : ℝ[X] := (X - C J.a) * (X - C J.b)

/-- The increase in ordinary width is the negative cubic coefficient. -/
noncomputable def gain (w β : ℝ) : ℝ := -(J.curve w β).coeff 3

/-- The exact identity for partial variation of the last root. -/
theorem last_identity (hab : J.a ≠ J.b) (w β : ℝ) :
    (C w - X) * J.lastPartial w β - C 2 * J.curve w β =
      C (-(J.lastPartial w β).coeff 3) * J.doubleContact ^ 2 :=
  directHermite_last_root_identity hab w _ _ _ _

/-- The two orders of multiplying the jets by the real and the negative
root factors yield the same interpolant. -/
theorem curve_eq_shift_jets (w β : ℝ) :
    J.curve w β = directHermite J.a J.b
      ((J.a + β) * ((w - J.a) ^ 2 * J.ja))
      ((J.b + β) * ((w - J.b) ^ 2 * J.jb))
      ((J.a + β) * ((w - J.a) ^ 2 * J.da - 2 * (w - J.a) * J.ja) +
        (w - J.a) ^ 2 * J.ja)
      ((J.b + β) * ((w - J.b) ^ 2 * J.db - 2 * (w - J.b) * J.jb) +
        (w - J.b) ^ 2 * J.jb) := by
  unfold curve
  congr 1 <;> ring

/-- The exact identity for partial variation of the negative outer root. -/
theorem shift_identity (hab : J.a ≠ J.b) (w β : ℝ) :
    (X + C β) * J.shiftPartial w - J.curve w β =
      C ((J.shiftPartial w).coeff 3) * J.doubleContact ^ 2 := by
  rw [J.curve_eq_shift_jets]
  exact directHermite_shift_identity hab β _ _ _ _

/-- A polynomial readout along a differentiable shift path has the two
partial readouts as its velocity, with the second weighted by the shift
velocity. -/
theorem hasDerivAt_curve (L : ℝ[X] →ₗ[ℝ] ℝ) {β : ℝ → ℝ} {w d : ℝ}
    (hβ : HasDerivAt β d w) :
    HasDerivAt (fun s ↦ L (J.curve s (β s)))
      (L (J.lastPartial w (β w)) + d * L (J.shiftPartial w)) w := by
  have hvalue (x j : ℝ) :
      HasDerivAt (fun s : ℝ ↦ (s - x) ^ 2 * ((x + β s) * j))
        (2 * (w - x) * ((x + β w) * j) + d * ((w - x) ^ 2 * j)) w := by
    convert (((hasDerivAt_id w).sub_const x).pow 2).mul ((hβ.const_add x).mul_const j)
      using 1 <;> simp <;> ring
  have hslope (x j dj : ℝ) :
      HasDerivAt
        (fun s : ℝ ↦ (s - x) ^ 2 * ((x + β s) * dj + j) -
          2 * (s - x) * ((x + β s) * j))
        (2 * (w - x) * ((x + β w) * dj + j) - 2 * ((x + β w) * j) +
          d * ((w - x) ^ 2 * dj - 2 * (w - x) * j)) w := by
    have h₀ := (((hasDerivAt_id w).sub_const x).pow 2).mul
      (((hβ.const_add x).mul_const dj).add_const j)
    have h₁ := (((hasDerivAt_id w).sub_const x).const_mul 2).mul
      ((hβ.const_add x).mul_const j)
    convert h₀.sub h₁ using 1 <;> simp <;> ring
  have h := hasDerivAt_directHermite_image L J.a J.b
    (hvalue J.a J.ja) (hvalue J.b J.jb) (hslope J.a J.ja J.da) (hslope J.b J.jb J.db)
  convert h using 1
  rw [directHermite_image_add_smul]
  rfl

end DirectFiveJets

end SPR.N7
