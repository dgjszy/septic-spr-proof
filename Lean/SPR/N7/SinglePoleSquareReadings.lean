import SPR.N7.SinglePoleSquareGeometry

/-!
# Reconstructing real-square spectra from the same three pole readings

The lower residual is a real square with value one at the last pole.
The early residual interpolates its three exact scaled values. The
ordinary cubic is then reconstructed using the same signed pole terms.
-/

namespace SPR.N7

open Polynomial Finset SPR.General.RadiusBound

/-- Three-value interpolation in the same reference nodes. -/
noncomputable def singlePoleInterpolate (p y : Fin 3 → ℝ) : ℝ[X] :=
  ∑ j, C (y j / (nodeOmit p j).eval (p j)) * nodeOmit p j

/-- The interpolant has degree at most two. -/
theorem singlePoleInterpolate_degree (p y : Fin 3 → ℝ) :
    (singlePoleInterpolate p y).natDegree ≤ 2 := by
  classical
  unfold singlePoleInterpolate
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [nodeOmit, natDegree_prod_of_monic (s := Finset.univ.erase i)
    (f := fun j ↦ X - C (p j)) (fun j _ ↦ monic_X_sub_C (p j)),
    Finset.sum_congr rfl (fun j _ ↦ natDegree_X_sub_C (p j)), Finset.sum_const,
    smul_eq_mul, mul_one, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ]
  decide

/-- At each reference pole the interpolant has the prescribed value. -/
theorem singlePoleInterpolate_eval {p y : Fin 3 → ℝ} (hp : Function.Injective p) (i : Fin 3) :
    (singlePoleInterpolate p y).eval (p i) = y i := by
  classical
  unfold singlePoleInterpolate
  rw [eval_finsetSum, sum_eq_single i]
  · simp only [eval_mul, eval_C]
    exact div_mul_cancel₀ _ (nodeOmit_eval_ne_zero hp i)
  · intro j _ hij
    simp only [eval_mul, eval_C, eval_nodeOmit_other hij, mul_zero]
  · simp

/-- The square is normalized at the same late pole. -/
noncomputable def SinglePoleMotionExit.squareLower (E : SinglePoleMotionExit) (x : ℝ) : ℝ[X] :=
  let r := singlePoleSquareRoot E.u E.v x
  (C ((E.v - r)⁻¹) * (X - C r)) ^ 2

/-- Its exact evaluation reads the square of the normalized amplitude. -/
theorem SinglePoleMotionExit.squareLower_eval (E : SinglePoleMotionExit) (x t : ℝ) :
    (E.squareLower x).eval t =
      ((t - singlePoleSquareRoot E.u E.v x) / (E.v - singlePoleSquareRoot E.u E.v x)) ^ 2 := by
  simp only [SinglePoleMotionExit.squareLower, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  rw [div_eq_mul_inv, mul_comm]

/-- Matching the three pole values constructs the early quadratic. -/
noncomputable def SinglePoleMotionExit.squareEarly (E : SinglePoleMotionExit) (x : ℝ) : ℝ[X] :=
  let G := singlePoleContactPair E.l E.m
  let H := E.squareLower x
  singlePoleInterpolate E.poles (fun j ↦
    (1 - E.poles j) ^ 2 * H.eval (E.poles j) / (G.eval (E.poles j)) ^ 2)

/-- The early and late quadratics have the same exact pole factors. -/
theorem SinglePoleMotionExit.squareEarly_reading (E : SinglePoleMotionExit) (x : ℝ) (i : Fin 3) :
    let G := singlePoleContactPair E.l E.m
    (1 - E.poles i) ^ 2 * (E.squareLower x).eval (E.poles i) =
      (G.eval (E.poles i)) ^ 2 * (E.squareEarly x).eval (E.poles i) := by
  unfold SinglePoleMotionExit.squareEarly
  rw [singlePoleInterpolate_eval E.poles_strictMono.injective]
  have he := pow_ne_zero 2 (E.pole_contact_pos i).ne'
  exact (mul_div_cancel₀ _ he).symm

/-- The ordinary cubic from the same three signed interpolating masses. -/
noncomputable def SinglePoleMotionExit.squareWidth (E : SinglePoleMotionExit) (x : ℝ) : ℝ[X] :=
  let G := singlePoleContactPair E.l E.m
  let I := E.squareEarly x
  ∑ j, C (G.eval (E.poles j) * I.eval (E.poles j) / (nodeOmit E.poles j).eval (E.poles j)) *
    (X - C (singlePoleConjugate E.l E.m (E.poles j))) *
    (C ((G.eval (E.poles j))⁻¹) * G + C ((1 - E.poles j)⁻¹) * (1 - X))

/-- The varying square, early interpolation and ordinary cubic
satisfy the exact spectral polynomial identity at all arguments. -/
theorem SinglePoleMotionExit.square_spectrum (E : SinglePoleMotionExit) (x : ℝ) :
    let H := E.squareLower x
    let I := E.squareEarly x
    let W := E.squareWidth x
    H.natDegree ≤ 2 ∧ I.natDegree ≤ 2 ∧ W.natDegree ≤ 3 ∧
      (1 - X) ^ 2 * H + singlePoleReference E.u E.v * W =
        singlePoleContactPair E.l E.m ^ 2 * I := by
  have hH : (E.squareLower x).natDegree ≤ 2 := by
    unfold SinglePoleMotionExit.squareLower
    rw [natDegree_pow]
    exact Nat.mul_le_mul_left 2 ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_sub_C _))
  have hI : (E.squareEarly x).natDegree ≤ 2 := singlePoleInterpolate_degree _ _
  have hW : (E.squareWidth x).natDegree ≤ 3 := by
    unfold SinglePoleMotionExit.squareWidth
    apply natDegree_sum_le_of_forall_le
    intro j _
    unfold singlePoleContactPair
    compute_degree
  refine ⟨hH, hI, hW, ?_⟩
  rw [← E.poles_product]
  exact singlePole_construct_width E.poles_strictMono.injective E.pole_lt_one
    (fun j ↦ (E.pole_contact_pos j).ne') hH hI (E.squareEarly_reading x)

end SPR.N7
