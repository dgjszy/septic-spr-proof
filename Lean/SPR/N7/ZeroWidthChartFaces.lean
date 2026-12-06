import SPR.N7.PositiveCubeCharts
import SPR.N7.EndpointCertificate.BernsteinAffineStrict

/-!
# Which relative leaf faces represent physical open prices

The actual relative face is computed from the endpoints of
the dyadic interval. The seven price charts use products of
two nonnegative coordinates, so boundary membership is exact.
-/

namespace SPR.N7

open Set EndpointCertificate

namespace EndpointCertificate

/-- Test whether a relative coordinate can be strictly positive. -/
def FaceCoordinate.nonzero : FaceCoordinate → Bool
  | .low => false
  | .interior | .high => true

/-- Test whether a relative coordinate is strictly below one. -/
def FaceCoordinate.belowOne : FaceCoordinate → Bool
  | .high => false
  | .interior | .low => true

/-- An exact face description supplies strict coordinate positivity. -/
theorem FaceCoordinate.nonzero_iff {f : FaceCoordinate} {x : ℝ} (h : f.Matches x) :
    f.nonzero = true ↔ 0 < x := by
  cases f <;> simp_all [FaceCoordinate.nonzero, FaceCoordinate.Matches]

/-- An exact face description supplies the strict upper bound. -/
theorem FaceCoordinate.belowOne_iff {f : FaceCoordinate} {x : ℝ} (h : f.Matches x) :
    f.belowOne = true ↔ x < 1 := by
  cases f <;> simp_all [FaceCoordinate.belowOne, FaceCoordinate.Matches]

/-- The coordinate face of the affine image of an exact local face. -/
def AffineInterval.liftFace (D : AffineInterval) : FaceCoordinate → FaceCoordinate
  | .low => if D.left = 0 then .low else .interior
  | .interior => .interior
  | .high => if D.left + D.length = 1 then .high else .interior

/-- The lift uses only actual affine endpoints of a nontrivial
subinterval of the closed unit interval. -/
theorem AffineInterval.liftFace_matches {D : AffineInterval} {f : FaceCoordinate} {t : ℝ}
    (h₀ : 0 ≤ D.left) (h₁ : D.left + D.length ≤ 1) (hl : 0 < D.length) (h : f.Matches t) :
    (D.liftFace f).Matches (D.point t) := by
  have h₀' : 0 ≤ (D.left : ℝ) := by exact_mod_cast h₀
  have hl' : 0 < (D.length : ℝ) := by exact_mod_cast hl
  have h₁' : (D.left : ℝ) + (D.length : ℝ) ≤ 1 := by exact_mod_cast h₁
  cases f
  · change t = 0 at h
    subst t
    by_cases hp : D.left = 0
    · simp [AffineInterval.liftFace, hp, AffineInterval.point, FaceCoordinate.Matches]
    · have hP : 0 < D.left := h₀.lt_of_ne (Ne.symm hp)
      have hP' : 0 < (D.left : ℝ) := by exact_mod_cast hP
      simp only [AffineInterval.liftFace, if_neg hp, AffineInterval.point, mul_zero,
        add_zero, FaceCoordinate.Matches]
      exact ⟨hP', by linarith only [h₁', hl']⟩
  · change 0 < t ∧ t < 1 at h
    simp only [AffineInterval.liftFace, AffineInterval.point, FaceCoordinate.Matches]
    exact ⟨add_pos_of_nonneg_of_pos h₀' (mul_pos hl' h.1),
      (add_lt_add_right (show (D.length : ℝ) * t < D.length by
        simpa only [mul_one] using mul_lt_mul_of_pos_left h.2 hl') (D.left : ℝ)).trans_le h₁'⟩
  · change t = 1 at h
    subst t
    by_cases hp : D.left + D.length = 1
    · simp only [AffineInterval.liftFace, if_pos hp, AffineInterval.point, mul_one,
        FaceCoordinate.Matches]
      exact_mod_cast hp
    · have hP : D.left + D.length < 1 := h₁.lt_of_ne hp
      have hP' : (D.left : ℝ) + (D.length : ℝ) < 1 := by exact_mod_cast hP
      simp only [AffineInterval.liftFace, if_neg hp, AffineInterval.point, mul_one,
        FaceCoordinate.Matches]
      exact ⟨add_pos_of_nonneg_of_pos h₀' hl', hP'⟩

end EndpointCertificate

/-- Physical openness of a point after applying the selected
chart, expressed as a Boolean condition on the three faces. -/
def ZeroPriceChart.openFaces : ZeroPriceChart → CubeFace → Bool
  | .lowerLeftFirst, f | .lowerLeftSecond, f =>
    f.1.nonzero && f.2.1.nonzero && f.2.2.nonzero && f.2.2.belowOne
  | .upperLeft, f =>
    f.1.nonzero && f.2.1.belowOne && f.2.2.nonzero && f.2.2.belowOne
  | .lowerRightFirst, f | .upperRightFirst, f =>
    f.1.nonzero && (f.1.belowOne || f.2.1.belowOne) && f.2.2.nonzero && f.2.2.belowOne
  | .lowerRightSecond, f | .upperRightSecond, f =>
    f.1.nonzero && f.2.1.nonzero && f.1.belowOne && f.2.2.nonzero && f.2.2.belowOne

/-- The two chart coordinates and the third price are physically
open exactly on the relative faces selected by the test. -/
theorem ZeroPriceChart.openFaces_iff (C : ZeroPriceChart) {f : CubeFace} {i j z : ℝ}
    (hi : i ∈ Icc 0 1) (hj : j ∈ Icc 0 1) (hz : z ∈ Icc 0 1)
    (hfi : f.1.Matches i) (hfj : f.2.1.Matches j) (hfz : f.2.2.Matches z) :
    C.openFaces f = true ↔ C.first i j ∈ Ioo 0 1 ∧ C.second i j ∈ Ioo 0 1 ∧ z ∈ Ioo 0 1 := by
  have hprod₀ : 0 ≤ i * j := mul_nonneg hi.1 hj.1
  have hprod₁ : i * j ≤ 1 := mul_le_one₀ hi.2 hj.1 hj.2
  have hprodP : 0 < i * j ↔ 0 < i ∧ 0 < j :=
    ⟨fun h ↦ ⟨pos_of_mul_pos_left h hj.1, pos_of_mul_pos_right h hi.1⟩,
      fun h ↦ mul_pos h.1 h.2⟩
  have hprodL : i * j < 1 ↔ i < 1 ∨ j < 1 := by
    constructor
    · intro h
      by_contra! hn
      rw [hi.2.antisymm hn.1, hj.2.antisymm hn.2, one_mul] at h
      exact (lt_irrefl 1 h)
    · rintro (h | h)
      · exact (mul_le_mul_of_nonneg_left hj.2 hi.1).trans_lt (by simpa using h)
      · exact mul_lt_one_of_nonneg_of_lt_one_right hi.2 hj.1 h
  have half {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
      a / 2 ∈ Ioo (0 : ℝ) 1 ↔ 0 < a := by
    constructor
    · intro h
      linarith only [h.1]
    · intro h
      exact ⟨by linarith only [h], by linarith only [ha₁]⟩
  have outside {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
      (2 - a) / 2 ∈ Ioo (0 : ℝ) 1 ↔ 0 < a := by
    constructor
    · intro h
      linarith only [h.2]
    · intro h
      exact ⟨by linarith only [ha₁], by linarith only [h]⟩
  have upper {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
      (1 + a) / 2 ∈ Ioo (0 : ℝ) 1 ↔ a < 1 := by
    constructor
    · intro h
      linarith only [h.2]
    · intro h
      exact ⟨by linarith only [ha], by linarith only [h]⟩
  have lower {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
      (1 - a) / 2 ∈ Ioo (0 : ℝ) 1 ↔ a < 1 := by
    constructor
    · intro h
      linarith only [h.1]
    · intro h
      exact ⟨by linarith only [h], by linarith only [ha]⟩
  cases C <;> simp only [ZeroPriceChart.openFaces, ZeroPriceChart.first, ZeroPriceChart.second,
    Bool.and_eq_true, Bool.or_eq_true, FaceCoordinate.nonzero_iff hfi,
    FaceCoordinate.nonzero_iff hfj, FaceCoordinate.belowOne_iff hfi,
    FaceCoordinate.belowOne_iff hfj, FaceCoordinate.nonzero_iff hfz, FaceCoordinate.belowOne_iff hfz,
    half hi.1 hi.2, half (mul_nonneg hi.1 hj.1) hprod₁,
    outside hi.1 hi.2, outside hprod₀ hprod₁, upper hj.1 hj.2, upper hi.1 hi.2,
    upper hprod₀ hprod₁, lower hprod₀ hprod₁, lower hi.1 hi.2, hprodP, hprodL, mem_Ioo] <;> tauto

end SPR.N7
