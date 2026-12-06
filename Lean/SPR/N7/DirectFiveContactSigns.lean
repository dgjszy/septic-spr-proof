import SPR.N7.DirectFiveDefiniteChart
import SPR.N7.DirectFiveReciprocalWidth
import SPR.N7.DirectFiveRealQuadraticBounds

/-!
# Signs and quadratic factors of a definite terminal chart

At each reference pole the positive square-root sheet has a zero.
The product of the two sheets gives the normalized ordinary width
and controls both quadratic cofactors on the whole physical half-axis.
-/

namespace SPR.N7.DirectFiveGeometry.DefiniteChart

open Polynomial Set SPR.General.RadiusBound

variable (E : DefiniteChart)

/-- The three ordered reference coordinates. -/
def pole : Fin 3 → ℝ := ![E.c₁, E.c₂, E.c₃]

/-- The reference poles in the positive hyperbolic parameter. -/
noncomputable def parameter (i : Fin 3) : ℝ := positiveHeadParameter (E.pole i)

/-- The sheet coordinates agree with the physical reference poles. -/
theorem coordinate_parameter (i : Fin 3) : headCoordinate (E.parameter i) = E.pole i :=
  headCoordinate_positiveHeadParameter _

/-- The pole coordinates are strictly ordered. -/
theorem pole_strictMono : StrictMono E.pole := by
  intro i j hij
  have h₁ := E.first_u.trans (E.u_v.trans E.v_second)
  have h₂ := E.second_a.trans (E.a_b.trans E.b_third)
  fin_cases i <;> fin_cases j <;> simp [pole] at hij ⊢
  · exact h₁
  · exact h₁.trans h₂
  · exact h₂

/-- The positive parameters inherit the physical pole order. -/
theorem parameter_strictMono : StrictMono E.parameter :=
  positiveHeadParameter_strictMono.comp E.pole_strictMono

/-- The lower double-contact factor is positive at the three poles. -/
theorem contact_product_pos (i : Fin 3) :
    0 < (E.pole i - E.a) * (E.pole i - E.b) := by
  have h₁ := E.first_u.trans (E.u_v.trans (E.v_second.trans E.second_a))
  fin_cases i
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr h₁) (sub_neg.mpr (h₁.trans E.a_b))
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr E.second_a) (sub_neg.mpr (E.second_a.trans E.a_b))
  · exact mul_pos (sub_pos.mpr (E.a_b.trans E.b_third)) (sub_pos.mpr E.b_third)

/-- The signed upper cubic is positive at all three reference poles. -/
theorem upper_pos_at_pole (i : Fin 3) :
    0 < (sourceTriple E.u E.v E.w).eval (E.pole i) := by
  rw [sourceTriple_eval]
  have h₂w := E.second_a.trans (E.a_b.trans (E.b_third.trans E.third_w))
  have h₃v := E.v_second.trans (E.second_a.trans (E.a_b.trans E.b_third))
  fin_cases i
  · exact mul_pos (mul_pos (sub_pos.mpr E.first_u) (sub_pos.mpr (E.first_u.trans E.u_v)))
      (sub_pos.mpr (E.first_u.trans (E.u_v.trans (E.v_second.trans h₂w))))
  · exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (E.u_v.trans E.v_second))
      (sub_neg.mpr E.v_second)) (sub_pos.mpr h₂w)
  · exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (E.u_v.trans h₃v))
      (sub_neg.mpr h₃v)) (sub_pos.mpr E.third_w)

/-- All three positive parameters are roots of the same cleared sheet,
and the ordinary width is its quadratic reciprocal product. -/
theorem cofactor_exists :
    ∃ s d : ℝ, fiveContactPolynomial E.u E.v E.w E.a E.b =
        C (-2) * nodeProduct E.parameter * (X ^ 2 + C s * X + C d) ∧
      E.W = C (4 * E.parameter 0 * E.parameter 1 * E.parameter 2) * reciprocalWidth s d := by
  have hpar (i : Fin 3) : 0 < E.parameter i := positiveHeadParameter_pos _
  have hroot (i : Fin 3) :
      (sourceTriple E.u E.v E.w).eval (headCoordinate (E.parameter i)) =
        (headCoordinate (E.parameter i) - E.a) * (headCoordinate (E.parameter i) - E.b) *
          (E.parameter i + (E.parameter i)⁻¹) := by
    let q := E.parameter i
    let t := E.pole i
    have hqt : headCoordinate q = t := E.coordinate_parameter i
    have hd : (sourceTriple E.c₁ E.c₂ E.c₃).eval t = 0 := by
      rw [sourceTriple_eval]
      fin_cases i <;> simp [t, pole]
    have hφ : (q + q⁻¹) ^ 2 = t ^ 2 + 4 := by
      rw [show q + q⁻¹ = headMagnitude q by rfl, headMagnitude_eq_sqrt (hpar i), hqt,
        Real.sq_sqrt (by positivity)]
    have he := congrArg (eval t) E.spectrum
    simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, hd, zero_mul, sub_zero] at he
    rw [← hφ, ← mul_pow] at he
    change (sourceTriple E.u E.v E.w).eval (headCoordinate q) =
      (headCoordinate q - E.a) * (headCoordinate q - E.b) * (q + q⁻¹)
    rw [hqt]
    exact (sq_eq_sq₀ (E.upper_pos_at_pole i).le
      (mul_nonneg (E.contact_product_pos i).le (add_nonneg (hpar i).le
        (inv_nonneg.mpr (hpar i).le)))).mp he
  obtain ⟨s, d, hP⟩ := fiveContactPolynomial_factor E.u E.v E.w E.a E.b
    E.parameter_strictMono.injective (fun i ↦ (hpar i).ne') hroot
  refine ⟨s, d, hP, direct_reciprocal_width_factor hpar hP ?_⟩
  dsimp only
  simpa only [E.coordinate_parameter] using E.spectrum

/-- The two scalar cofactors have positive product beyond the origin,
and the ordinary width gives the leading coefficient and derivative gates. -/
theorem cofactor_width_inputs {s d : ℝ}
    (hW : E.W = C (4 * E.parameter 0 * E.parameter 1 * E.parameter 2) * reciprocalWidth s d) :
    0 ≤ d ∧ 0 ≤ 2 * d * E.o + s * (d - 1) ∧
      ∀ q > positiveHeadParameter E.o, 0 < contactCofactor s d q * reciprocalCofactor s d q := by
  let k := 4 * E.parameter 0 * E.parameter 1 * E.parameter 2
  have hk : 0 < k := by
    exact mul_pos (mul_pos (mul_pos (by norm_num) (positiveHeadParameter_pos _))
      (positiveHeadParameter_pos _)) (positiveHeadParameter_pos _)
  have hW' : E.W = C k * reciprocalWidth s d := hW
  have hc : E.W.coeff 2 = k * d := by
    rw [hW', coeff_C_mul]
    simp only [reciprocalWidth, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    norm_num
  have he : E.W.derivative.eval E.o = k * (2 * d * E.o + s * (d - 1)) := by
    rw [hW', derivative_C_mul, eval_mul, eval_C]
    simp only [reciprocalWidth, derivative_add, derivative_mul, derivative_pow, derivative_C,
      derivative_X, zero_mul, zero_add, eval_add, eval_mul, eval_pow, eval_C, eval_X,
      eval_one, eval_zero]
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    ring
  have hd : 0 ≤ k * d := by rw [← hc]; exact E.width_quadratic_nonneg
  have hgate : 0 ≤ k * (2 * d * E.o + s * (d - 1)) := by
    rw [← he]
    exact E.width_origin_derivative
  refine ⟨nonneg_of_mul_nonneg_right hd hk, nonneg_of_mul_nonneg_right hgate hk, ?_⟩
  intro q hq
  let h := positiveHeadParameter E.o
  have hh : 0 < h := positiveHeadParameter_pos _
  have hq₀ := hh.trans hq
  have hoc : E.o < headCoordinate q := by
    have hi := (inv_lt_inv₀ hq₀ hh).mpr hq
    rw [← headCoordinate_positiveHeadParameter E.o]
    unfold headCoordinate
    change h - h⁻¹ < q - q⁻¹
    linarith only [hq, hi]
  have hp := E.width_positive (headCoordinate q) hoc
  rw [hW', eval_mul, eval_C, reciprocalWidth_eval_parameter s d hq₀.ne'] at hp
  exact (div_pos_iff_of_pos_right (pow_pos hq₀ 2)).mp (pos_of_mul_pos_right hp hk.le)

/-- Neither cofactor can vanish on the physical positive parameter
half-line. Monicity fixes the sign of the first factor there. -/
theorem cofactors_positive {h s d : ℝ} (hh : 0 < h) (hd : 0 ≤ d)
    (hn : ∀ q > h, 0 < contactCofactor s d q * reciprocalCofactor s d q) :
    ∀ q > h, 0 < contactCofactor s d q ∧ 0 < reciprocalCofactor s d q := by
  intro q hq
  have hp : 0 < contactCofactor s d q := by
    by_contra! hneg
    let R := max q (-s) + 1
    have hR : q < R := by
      unfold R
      linarith only [le_max_left q (-s)]
    have hRs : -s < R := by
      unfold R
      linarith only [le_max_right q (-s)]
    have hR₀ : 0 < R := (hh.trans hq).trans hR
    have hpos : 0 < contactCofactor s d R := by
      unfold contactCofactor
      have hp := mul_pos hR₀ (show 0 < R + s by linarith only [hRs])
      nlinarith only [hp, hd]
    have hc : Continuous (contactCofactor s d) := by unfold contactCofactor; fun_prop
    obtain ⟨x, hx, hroot⟩ := intermediate_value_Icc hR.le hc.continuousOn
      (show 0 ∈ Icc (contactCofactor s d q) (contactCofactor s d R) from ⟨hneg, hpos.le⟩)
    have hp := hn x (hq.trans_le hx.1)
    rw [hroot, zero_mul] at hp
    exact (lt_irrefl 0) hp
  exact ⟨hp, pos_of_mul_pos_right (hn q hq) hp.le⟩

end SPR.N7.DirectFiveGeometry.DefiniteChart
