import SPR.N7.EndpointCertificate.MidpointSigns

/-!
# The fixed integer power data for the midpoint square

A common factor of two to degree twenty removes every dyadic
denominator. The readable term list is verified by direct evaluation.
-/

namespace SPR.N7.EndpointCertificate

private def midpointIntegerTerm (i j : ℕ) (c : ℤ) : Term :=
  ⟨(i + j, j, 0), (c : ℚ) * 2 ^ (20 - (i + j))⟩

/-- Integer power data for one fixed midpoint comparison. -/
def midpointIntegerH : PowerBasis :=
  ⟨[
    midpointIntegerTerm 6 6 32,
    midpointIntegerTerm 6 5 (-16),
    midpointIntegerTerm 5 6 (-16),
    midpointIntegerTerm 5 5 68,
    midpointIntegerTerm 5 4 (-192),
    midpointIntegerTerm 5 3 80,
    midpointIntegerTerm 5 2 32,
    midpointIntegerTerm 5 1 (-16),
    midpointIntegerTerm 4 5 (-192),
    midpointIntegerTerm 4 4 416,
    midpointIntegerTerm 4 3 (-208),
    midpointIntegerTerm 4 2 8,
    midpointIntegerTerm 4 1 8,
    midpointIntegerTerm 3 5 80,
    midpointIntegerTerm 3 4 (-208),
    midpointIntegerTerm 3 3 290,
    midpointIntegerTerm 3 2 (-196),
    midpointIntegerTerm 3 1 47,
    midpointIntegerTerm 2 5 32,
    midpointIntegerTerm 2 4 8,
    midpointIntegerTerm 2 3 (-196),
    midpointIntegerTerm 2 2 164,
    midpointIntegerTerm 2 1 (-36),
    midpointIntegerTerm 1 5 (-16),
    midpointIntegerTerm 1 4 8,
    midpointIntegerTerm 1 3 47,
    midpointIntegerTerm 1 2 (-36),
    midpointIntegerTerm 1 1 14,
    midpointIntegerTerm 1 0 (-4),
    midpointIntegerTerm 0 1 (-4),
    midpointIntegerTerm 0 0 2
  ]⟩

/-- Integer power data for one fixed midpoint comparison. -/
def midpointIntegerN : PowerBasis :=
  ⟨[
    midpointIntegerTerm 10 10 16,
    midpointIntegerTerm 10 9 (-96),
    midpointIntegerTerm 10 8 80,
    midpointIntegerTerm 9 10 (-96),
    midpointIntegerTerm 9 9 360,
    midpointIntegerTerm 9 8 (-328),
    midpointIntegerTerm 9 7 576,
    midpointIntegerTerm 9 6 (-704),
    midpointIntegerTerm 9 5 192,
    midpointIntegerTerm 8 10 80,
    midpointIntegerTerm 8 9 (-328),
    midpointIntegerTerm 8 8 1345,
    midpointIntegerTerm 8 7 (-3936),
    midpointIntegerTerm 8 6 3760,
    midpointIntegerTerm 8 5 (-1280),
    midpointIntegerTerm 8 4 704,
    midpointIntegerTerm 8 3 (-384),
    midpointIntegerTerm 8 2 64,
    midpointIntegerTerm 7 9 576,
    midpointIntegerTerm 7 8 (-3936),
    midpointIntegerTerm 7 7 8528,
    midpointIntegerTerm 7 6 (-7176),
    midpointIntegerTerm 7 5 4164,
    midpointIntegerTerm 7 4 (-3936),
    midpointIntegerTerm 7 3 1888,
    midpointIntegerTerm 7 2 (-288),
    midpointIntegerTerm 6 9 (-704),
    midpointIntegerTerm 6 8 3760,
    midpointIntegerTerm 6 7 (-7176),
    midpointIntegerTerm 6 6 7660,
    midpointIntegerTerm 6 5 (-7348),
    midpointIntegerTerm 6 4 6704,
    midpointIntegerTerm 6 3 (-2688),
    midpointIntegerTerm 6 2 356,
    midpointIntegerTerm 5 9 192,
    midpointIntegerTerm 5 8 (-1280),
    midpointIntegerTerm 5 7 4164,
    midpointIntegerTerm 5 6 (-7348),
    midpointIntegerTerm 5 5 6088,
    midpointIntegerTerm 5 4 (-4420),
    midpointIntegerTerm 5 3 2184,
    midpointIntegerTerm 5 2 (-680),
    midpointIntegerTerm 5 1 96,
    midpointIntegerTerm 4 8 704,
    midpointIntegerTerm 4 7 (-3936),
    midpointIntegerTerm 4 6 6704,
    midpointIntegerTerm 4 5 (-4420),
    midpointIntegerTerm 4 4 4942,
    midpointIntegerTerm 4 3 (-4416),
    midpointIntegerTerm 4 2 1780,
    midpointIntegerTerm 4 1 (-248),
    midpointIntegerTerm 3 8 (-384),
    midpointIntegerTerm 3 7 1888,
    midpointIntegerTerm 3 6 (-2688),
    midpointIntegerTerm 3 5 2184,
    midpointIntegerTerm 3 4 (-4416),
    midpointIntegerTerm 3 3 3656,
    midpointIntegerTerm 3 2 (-1128),
    midpointIntegerTerm 3 1 108,
    midpointIntegerTerm 2 8 64,
    midpointIntegerTerm 2 7 (-288),
    midpointIntegerTerm 2 6 356,
    midpointIntegerTerm 2 5 (-680),
    midpointIntegerTerm 2 4 1780,
    midpointIntegerTerm 2 3 (-1128),
    midpointIntegerTerm 2 2 316,
    midpointIntegerTerm 2 1 (-100),
    midpointIntegerTerm 2 0 20,
    midpointIntegerTerm 1 5 96,
    midpointIntegerTerm 1 4 (-248),
    midpointIntegerTerm 1 3 108,
    midpointIntegerTerm 1 2 (-100),
    midpointIntegerTerm 1 1 72,
    midpointIntegerTerm 1 0 (-12),
    midpointIntegerTerm 0 2 20,
    midpointIntegerTerm 0 1 (-12),
    midpointIntegerTerm 0 0 1
  ]⟩

/-- Integer power data for one fixed midpoint comparison. -/
def midpointIntegerW : PowerBasis :=
  ⟨[
    midpointIntegerTerm 5 5 (-4),
    midpointIntegerTerm 5 4 8,
    midpointIntegerTerm 4 5 8,
    midpointIntegerTerm 4 4 (-13),
    midpointIntegerTerm 4 3 8,
    midpointIntegerTerm 4 2 (-24),
    midpointIntegerTerm 4 1 8,
    midpointIntegerTerm 3 4 8,
    midpointIntegerTerm 3 3 (-52),
    midpointIntegerTerm 3 2 80,
    midpointIntegerTerm 3 1 (-22),
    midpointIntegerTerm 2 4 (-24),
    midpointIntegerTerm 2 3 80,
    midpointIntegerTerm 2 2 (-74),
    midpointIntegerTerm 2 1 14,
    midpointIntegerTerm 1 4 8,
    midpointIntegerTerm 1 3 (-22),
    midpointIntegerTerm 1 2 14,
    midpointIntegerTerm 1 1 (-4),
    midpointIntegerTerm 1 0 2,
    midpointIntegerTerm 0 1 2,
    midpointIntegerTerm 0 0 (-1)
  ]⟩

set_option maxHeartbeats 1000000 in
-- The fixed comparison polynomials have up to 77 ordinary monomials.
/-- Common positive scaling of all three exact signs in square coordinates. -/
theorem midpointIntegerData_eval (r s z : ℝ) :
    (midpointIntegerH.eval r s z, midpointIntegerN.eval r s z, midpointIntegerW.eval r s z) =
      (1048576 * (midpointCubeExpansion.1.eval r s z),
        1048576 * (midpointCubeExpansion.2.1.eval r s z),
        1048576 * (midpointCubeExpansion.2.2.eval r s z)) := by
  have h := midpointCubeExpansion_eval r s z
  have hs : midpointSigns (fun z : ℤ ↦ (z : ℝ)) (r / 2) (r * s / 2) =
      (midpointH (fun z : ℤ ↦ (z : ℝ)) (r / 2) (r * s / 2),
        midpointN (fun z : ℤ ↦ (z : ℝ)) (r / 2) (r * s / 2),
        midpointW (fun z : ℤ ↦ (z : ℝ)) (r / 2) (r * s / 2)) := rfl
  rw [hs] at h
  have hH := congrArg Prod.fst h
  have hN := congrArg (fun w : ℝ × ℝ × ℝ ↦ w.2.1) h
  have hW := congrArg (fun w : ℝ × ℝ × ℝ ↦ w.2.2) h
  dsimp only at hH hN hW
  rw [hH, hN, hW]
  simp only [midpointIntegerH, midpointIntegerN, midpointIntegerW, PowerBasis.eval,
    midpointIntegerTerm, weighted_cons, weighted_nil, PowerBasis.power, pow_zero, mul_one,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, Rat.cast_ofNat]
  simp only [midpointH, midpointN, midpointW]
  congr 1
  · norm_num <;> ring
  · congr 1 <;> norm_num <;> ring

end SPR.N7.EndpointCertificate
