import SPR.N7.DirectFiveContactSigns
import SPR.N7.DirectFiveTurnRatios

/-!
# Ordinary width selects the admissible cofactor branch

The late contact rules out a width coefficient greater than one.
The early contact then forces the normalized ordinate of the second
upper zero to be positive.
-/

namespace SPR.N7.DirectFiveGeometry.DefiniteChart

open Polynomial SPR.General.RadiusBound

variable (E : DefiniteChart)

/-- The ordinary width gates and the unit sheet ratios force the
small-cofactor branch and a strictly positive early ordinate. -/
theorem width_gate {s d : ℝ}
    (hP : fiveContactPolynomial E.u E.v E.w E.a E.b =
      C (-2) * nodeProduct E.parameter * (X ^ 2 + C s * X + C d))
    (hW : E.W = C (4 * E.parameter 0 * E.parameter 1 * E.parameter 2) * reciprocalWidth s d) :
    0 ≤ d ∧ d < 1 ∧ s ≤ 0 ∧ 0 ≤ 2 * d * E.o + s * (d - 1) ∧ 0 < E.v := by
  obtain ⟨hd, hgate, hprod⟩ := E.cofactor_width_inputs hW
  let h := positiveHeadParameter E.o
  let qa := positiveHeadParameter E.a
  let qv := positiveHeadParameter E.v
  have hh : 0 < h := positiveHeadParameter_pos _
  have hpa : 0 < qa := positiveHeadParameter_pos _
  have hpv : 0 < qv := positiveHeadParameter_pos _
  have hcoord : headCoordinate h = E.o := headCoordinate_positiveHeadParameter _
  have hpar (i : Fin 3) : 0 < E.parameter i := positiveHeadParameter_pos _
  have ho₁ : h < E.parameter 0 := positiveHeadParameter_strictMono E.origin_first
  have h₁₂ : E.parameter 0 < E.parameter 1 := E.parameter_strictMono (by decide)
  have h₂₃ : E.parameter 1 < E.parameter 2 := E.parameter_strictMono (by decide)
  have h₂a : E.parameter 1 < qa := positiveHeadParameter_strictMono E.second_a
  have ha₃ : qa < E.parameter 2 := positiveHeadParameter_strictMono (E.a_b.trans E.b_third)
  have h₁v : E.parameter 0 < qv := positiveHeadParameter_strictMono (E.first_u.trans E.u_v)
  have hv₂ : qv < E.parameter 1 := positiveHeadParameter_strictMono E.v_second
  have hqa := (ho₁.trans h₁₂).trans h₂a
  have hqv := ho₁.trans h₁v
  have hc := cofactors_positive hh hd hprod
  have hlarge : ¬ 1 < d := by
    intro hlarge
    have hg : 0 ≤ 2 * d * headCoordinate h + s * (d - 1) := by rwa [hcoord]
    have hs := large_reciprocal_cofactor_bound hh hlarge hg
      (fun q hq ↦ (hc q hq).2) hqa
    have hb := contact_ratio_late_lt_one hh ho₁ h₁₂ h₂a ha₃ (hc qa hqa).1 (hc qa hqa).2 hs
    have hr := direct_contact_sheet_ratio hpar hP hpa (hc qa hqa).2
    dsimp only at hr
    rw [show headCoordinate qa = E.a from headCoordinate_positiveHeadParameter _, sub_self,
      zero_mul, zero_mul, sub_zero, add_zero] at hr
    have hU : 0 < (sourceTriple E.u E.v E.w).eval E.a := by
      rw [sourceTriple_eval]
      have hva := E.v_second.trans E.second_a
      exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr (E.u_v.trans hva))
        (sub_neg.mpr hva)) (sub_pos.mpr (E.a_b.trans (E.b_third.trans E.third_w)))
    rw [div_self hU.ne'] at hr
    rw [← hr] at hb
    exact (lt_irrefl 1) hb
  have hdlt : d < 1 := lt_of_le_of_ne (le_of_not_gt hlarge) (by
    intro he
    rw [he] at hgate
    linarith only [hgate, E.origin_neg])
  have ho_v : E.o ≤ headCoordinate qv := by
    rw [show headCoordinate qv = E.v from headCoordinate_positiveHeadParameter _]
    exact (E.origin_first.trans (E.first_u.trans E.u_v)).le
  have hb := small_reciprocal_cofactor_bound E.origin_neg hd hdlt hgate hpv ho_v
  refine ⟨hd, hdlt, hb.1, hgate, ?_⟩
  have hratio := direct_contact_sheet_ratio hpar hP hpv (hc qv hqv).2
  dsimp only at hratio
  rw [show headCoordinate qv = E.v from headCoordinate_positiveHeadParameter _] at hratio
  have hU : (sourceTriple E.u E.v E.w).eval E.v = 0 := by simp [sourceTriple_eval]
  have hA : 0 < (E.v - E.a) * (E.v - E.b) * (qv + qv⁻¹) := by
    have hva := E.v_second.trans E.second_a
    exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hva) (sub_neg.mpr (hva.trans E.a_b)))
      (add_pos hpv (inv_pos.mpr hpv))
  rw [hU, zero_sub, zero_add, neg_div, div_self hA.ne'] at hratio
  have hle := contact_ratio_early_abs_lt_square (hpar 0) h₁v hv₂ h₂₃ (hc qv hqv).1
    (hc qv hqv).2 hb.2
  have hq_sq : 1 < qv ^ 2 := by linarith only [hle, hratio]
  have hq_one : 1 < qv := (sq_lt_sq₀ (by norm_num) hpv.le).mp (by simpa using hq_sq)
  rw [← headCoordinate_positiveHeadParameter E.v]
  change 0 < qv - qv⁻¹
  have hi : qv⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_one
  linarith only [hq_one, hi]

end SPR.N7.DirectFiveGeometry.DefiniteChart
