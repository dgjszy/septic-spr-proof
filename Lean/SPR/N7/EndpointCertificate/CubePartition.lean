import SPR.N7.EndpointCertificate.BernsteinCube

/-!
# Subdivision of the closed cube into two exact halves

Each branch represents one closed dyadic bisection.
Every point in the parent cube has a closed-cube preimage
in at least one of its children.
-/

namespace SPR.N7.EndpointCertificate

/-- The point coordinates of the closed cube. -/
abbrev CubePoint := ℝ × ℝ × ℝ

/-- Read a point in the selected subdivision direction. -/
def Axis.coord : Axis → CubePoint → ℝ
  | .first, p => p.1
  | .second, p => p.2.1
  | .third, p => p.2.2

/-- Replace a point in the selected subdivision direction. -/
def Axis.replace : Axis → CubePoint → ℝ → CubePoint
  | .first, p, t => (t, p.2.1, p.2.2)
  | .second, p, t => (p.1, t, p.2.2)
  | .third, p, t => (p.1, p.2.1, t)

/-- A point of the closed cube in the local coordinates. -/
def InCube (p : CubePoint) : Prop := ∀ a : Axis, a.coord p ∈ Set.Icc 0 1

/-- The new local point corresponds to a point of the old half. -/
noncomputable def halfPoint (a : Axis) (upper : Bool) (p : CubePoint) : CubePoint :=
  a.replace p (if upper then (1 + a.coord p) / 2 else a.coord p / 2)

/-- Every point of the parent cube has a point in one exact half. -/
theorem halfPoint_preimage (a : Axis) {p : CubePoint} (hp : InCube p) :
    ∃ upper : Bool, ∃ p' : CubePoint, InCube p' ∧ halfPoint a upper p' = p := by
  by_cases h : a.coord p ≤ 1 / 2
  · let t := 2 * a.coord p
    let p' := a.replace p t
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by unfold t; linarith only [(hp a).1], by unfold t; linarith only [h]⟩
    refine ⟨false, p', ?_, ?_⟩
    · intro b
      cases a <;> cases b
      all_goals first | exact ht | exact hp .first | exact hp .second | exact hp .third
    · have he : t / 2 = a.coord p := by unfold t; ring
      unfold p' halfPoint
      cases a
      all_goals simp only [Axis.coord, Axis.replace, Bool.false_eq_true, if_false] at he ⊢
      all_goals rw [he] <;> cases p <;> rfl
  · let t := 2 * a.coord p - 1
    let p' := a.replace p t
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by unfold t; linarith only [lt_of_not_ge h],
      by unfold t; linarith only [(hp a).2]⟩
    refine ⟨true, p', ?_, ?_⟩
    · intro b
      cases a <;> cases b
      all_goals first | exact ht | exact hp .first | exact hp .second | exact hp .third
    · have he : (1 + t) / 2 = a.coord p := by unfold t; ring
      unfold p' halfPoint
      cases a
      all_goals simp only [Axis.coord, Axis.replace, if_true] at he ⊢
      all_goals rw [he] <;> cases p <;> rfl

/-- A closed binary subdivision, whose leaf supplies the index
of a particular nonpositive comparison polynomial. -/
inductive CubeTree (ι : Type*)
  | leaf (i : ι)
  | branch (a : Axis) (lower upper : CubeTree ι)

end SPR.N7.EndpointCertificate
