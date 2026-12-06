import SPR.N7.LastWordSevenQuadrature

/-!
# The exact two-atom comparison as the upper-contact chord

The two atom costs come from the same original seven-node quadrature.
Cancelling the common distances makes their Schur inequality the
physical two-point chord and the corresponding combined tangent fee.
-/

namespace SPR.N7

/-- The positive two-root reference factor on the window between its roots. -/
noncomputable def lastWordOddWindow (u v t : ℝ) : ℝ := (t - u) * (v - t)

/-- The common positive factor of the first and last even reference nodes. -/
noncomputable def lastWordOuterWindow (x z t : ℝ) : ℝ := (t - x) * (z - t)

/-- The early physical amplitude expression of the exact two-atom comparison. -/
noncomputable def lastWordEarlyFactor (o x z b y Sb Sy : ℝ) : ℝ :=
  ((b - o) * lastWordOuterWindow x z y * Sy) /
    ((y - o) * lastWordOuterWindow x z b * Sb)

/-- The late physical amplitude expression of the same comparison. -/
noncomputable def lastWordLateFactor (o x z c y Sc Sy : ℝ) : ℝ :=
  ((c - o) * lastWordOuterWindow x z y * Sy) /
    ((y - o) * lastWordOuterWindow x z c * Sc)

/-- The selected exact Schur atoms reduce to an inequality along one real chord. -/
theorem lastWord_schur_chord {o x b y c z u v Sb Sy Sc : ℝ}
    (hox : o < x) (hxb : x < b) (hby : b < y) (hyc : y < c) (hcz : c < z)
    (hub : u < b) (hcv : c < v) (hSb : 0 < Sb) (hSy : 0 < Sy) (hSc : 0 < Sc)
    (hS :
      let q := lastWordOddWindow u v
      let X := lastWordOuterWindow x z
      let A := Sb / ((b - o) * q b * X b * (y - b) * (c - b))
      let B := Sc / ((c - o) * q c * X c * (c - y) * (c - b))
      let η := Sy / ((y - o) * q y * X y * (y - b) * (c - y))
      let α := (X y * (c - y)) / (X b * (c - b))
      let β := (X y * (y - b)) / (X c * (c - b))
      η * (α ^ 2 / A + β ^ 2 / B) < 1) :
    let q := lastWordOddWindow u v
    (c - y) / (c - b) * q b * lastWordEarlyFactor o x z b y Sb Sy +
      (y - b) / (c - b) * q c * lastWordLateFactor o x z c y Sc Sy < q y := by
  let q := lastWordOddWindow u v
  let X := lastWordOuterWindow x z
  let A := Sb / ((b - o) * q b * X b * (y - b) * (c - b))
  let B := Sc / ((c - o) * q c * X c * (c - y) * (c - b))
  let η := Sy / ((y - o) * q y * X y * (y - b) * (c - y))
  let α := (X y * (c - y)) / (X b * (c - b))
  let β := (X y * (y - b)) / (X c * (c - b))
  have hbq : 0 < q b := mul_pos (sub_pos.mpr hub) (sub_pos.mpr (hby.trans (hyc.trans hcv)))
  have hyq : 0 < q y := mul_pos (sub_pos.mpr (hub.trans hby)) (sub_pos.mpr (hyc.trans hcv))
  have hcq : 0 < q c := mul_pos (sub_pos.mpr (hub.trans (hby.trans hyc))) (sub_pos.mpr hcv)
  have hbX : 0 < X b := mul_pos (sub_pos.mpr hxb) (sub_pos.mpr (hby.trans (hyc.trans hcz)))
  have hyX : 0 < X y := mul_pos (sub_pos.mpr (hxb.trans hby)) (sub_pos.mpr (hyc.trans hcz))
  have hcX : 0 < X c := mul_pos (sub_pos.mpr (hxb.trans (hby.trans hyc))) (sub_pos.mpr hcz)
  have hbo := sub_pos.mpr (hox.trans hxb)
  have hyo := sub_pos.mpr (hox.trans (hxb.trans hby))
  have hco := sub_pos.mpr (hox.trans (hxb.trans (hby.trans hyc)))
  have hab := sub_pos.mpr hby
  have hbc := sub_pos.mpr hyc
  have hac := sub_pos.mpr (hby.trans hyc)
  have he₁ : q y * η * (α ^ 2 / A) =
      (c - y) / (c - b) * q b * lastWordEarlyFactor o x z b y Sb Sy := by
    unfold η α A lastWordEarlyFactor
    change q y * (Sy / _) * ((X y * (c - y) / (X b * (c - b))) ^ 2 / (Sb / _)) =
      (c - y) / (c - b) * q b * ((b - o) * X y * Sy / ((y - o) * X b * Sb))
    field_simp [hyo.ne', hyq.ne', hbX.ne', hab.ne', hbc.ne', hac.ne', hyX.ne',
      hbo.ne', hbq.ne', hSb.ne']
    <;> ring
  have he₂ : q y * η * (β ^ 2 / B) =
      (y - b) / (c - b) * q c * lastWordLateFactor o x z c y Sc Sy := by
    unfold η β B lastWordLateFactor
    change q y * (Sy / _) * ((X y * (y - b) / (X c * (c - b))) ^ 2 / (Sc / _)) =
      (y - b) / (c - b) * q c * ((c - o) * X y * Sy / ((y - o) * X c * Sc))
    field_simp [hyo.ne', hyq.ne', hcX.ne', hab.ne', hbc.ne', hac.ne', hyX.ne',
      hco.ne', hcq.ne', hSc.ne']
    <;> ring
  change η * (α ^ 2 / A + β ^ 2 / B) < 1 at hS
  have h := mul_lt_mul_of_pos_left hS hyq
  rw [mul_one, ← mul_assoc, mul_add, he₁, he₂] at h
  exact h

/-- The physical derivative of the two-root quadratic. -/
noncomputable def lastWordOddWindowSlope (u v t : ℝ) : ℝ := u + v - 2 * t

/-- The signed tangent costs at the actual early and late upper nodes. -/
noncomputable def lastWordEarlyCharge (u v b y E : ℝ) : ℝ :=
  (E - 1) / (y - b) - lastWordOddWindowSlope u v b / (2 * lastWordOddWindow u v b)

/-- The late tangent cost has the opposite derivative sign. -/
noncomputable def lastWordLateCharge (u v c y E : ℝ) : ℝ :=
  (E - 1) / (c - y) + lastWordOddWindowSlope u v c / (2 * lastWordOddWindow u v c)

/-- The exact common chord condition implies strict negativity of
the same two tangent costs together. -/
theorem lastWord_chord_charge_neg {u v b y c E F : ℝ}
    (hub : u < b) (hby : b < y) (hyc : y < c) (hcv : c < v)
    (hchord : (c - y) / (c - b) * lastWordOddWindow u v b * E +
      (y - b) / (c - b) * lastWordOddWindow u v c * F < lastWordOddWindow u v y) :
    lastWordOddWindow u v b * lastWordEarlyCharge u v b y E +
      lastWordOddWindow u v c * lastWordLateCharge u v c y F < 0 := by
  let Q := lastWordOddWindow u v
  have hb : 0 < Q b := mul_pos (sub_pos.mpr hub) (sub_pos.mpr (hby.trans (hyc.trans hcv)))
  have hc : 0 < Q c := mul_pos (sub_pos.mpr (hub.trans (hby.trans hyc))) (sub_pos.mpr hcv)
  have h₁ := sub_pos.mpr hby
  have h₂ := sub_pos.mpr hyc
  have h₃ := sub_pos.mpr (hby.trans hyc)
  have he :
      (y - b) * (c - y) *
        (Q b * lastWordEarlyCharge u v b y E + Q c * lastWordLateCharge u v c y F) =
      (c - b) * ((c - y) / (c - b) * Q b * E +
        (y - b) / (c - b) * Q c * F - Q y) := by
    unfold lastWordEarlyCharge lastWordLateCharge lastWordOddWindowSlope
    change _ * (Q b * ((E - 1) / (y - b) - (u + v - 2 * b) / (2 * Q b)) +
      Q c * ((F - 1) / (c - y) + (u + v - 2 * c) / (2 * Q c))) = _
    field_simp [hb.ne', hc.ne', h₁.ne', h₂.ne', h₃.ne']
    unfold Q lastWordOddWindow
    ring
  have hn := mul_neg_of_pos_of_neg h₃ (sub_neg.mpr hchord)
  rw [← he] at hn
  exact neg_of_mul_neg_right hn (mul_nonneg h₁.le h₂.le)

end SPR.N7
