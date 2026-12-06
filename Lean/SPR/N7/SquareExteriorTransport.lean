import SPR.N7.SquareExteriorLinearMotion
import SPR.N7.SquareExteriorPath
import SPR.N7.SquareExteriorFiniteChart

/-!
# Transport from an ordinary zero quadratic width to the exterior endpoint

The finite chart keeps the three original prices while the
linear budget strictly grows. The continuous constant budget
can cross zero only at a finite zero-constant chart. Excluding
that chart lets the motion reach the newly compactified endpoint.
-/

namespace SPR.N7

open Polynomial Set SPR.General.RadiusBound

namespace SquareExteriorPrices

variable (A : SquareExteriorPrices)

/-- The true constant ordinary coefficient has a continuous
readout along the explicit rational inverse exterior path. -/
theorem constantBudget_continuousOn {x₀ x₁ : ℝ}
    (h₂ : ∀ x ∈ Icc x₀ x₁, 0 < A.i₂ x)
    (hden : ∀ x ∈ Icc x₀ x₁, 0 < A.gap₁ + A.amplitudeSum x * A.gap₂)
    (hr : ∀ x ∈ Icc x₀ x₁, A.exteriorAt x ≤ 1) :
    ContinuousOn (fun x ↦ (A.width (A.exteriorAt x) x).coeff 0) (Icc x₀ x₁) := by
  have hE : ContinuousOn A.exteriorAt (Icc x₀ x₁) := by
    have hsum : ContinuousOn A.amplitudeSum (Icc x₀ x₁) := by
      unfold amplitudeSum
      have hdiv : ContinuousOn (fun x ↦ A.i₁ x / A.i₂ x) (Icc x₀ x₁) := by
        apply ContinuousOn.div
        · unfold i₁ i₂ earlyZero earlyFirst; fun_prop
        · unfold i₂ earlyZero earlyFirst; fun_prop
        · exact fun x hx ↦ (h₂ x hx).ne'
      fun_prop
    unfold exteriorAt
    apply ContinuousOn.div <;> first | fun_prop | exact fun x hx ↦ (hden x hx).ne'
  have hG : ContinuousOn (fun x ↦ A.g₂ (A.exteriorAt x)) (Icc x₀ x₁) := by
    unfold g₂
    fun_prop
  have hC (i : Fin 3) :
      ContinuousOn (fun x ↦ A.conjugate (A.exteriorAt x) i) (Icc x₀ x₁) := by
    unfold conjugate
    apply ContinuousOn.sub _ continuousOn_const
    apply ContinuousOn.div
    · unfold g₁; fun_prop
    · exact hG
    · exact fun x hx ↦ (A.g₂_pos (hr x hx)).ne'
  have he (x : ℝ) : (A.width (A.exteriorAt x) x).coeff 0 =
      ∑ i : Fin 3, (A.lower x).eval (A.nodes i) / (nodeOmit A.nodes i).eval (A.nodes i) *
        (A.g₂ (A.exteriorAt x) / A.ratios i) * (-A.conjugate (A.exteriorAt x) i) *
        (A.P / A.ratios i + 1) := by
    unfold width
    simp only [finsetSum_coeff, mul_coeff_zero, coeff_add, coeff_sub, coeff_C_zero, coeff_one,
      coeff_X_zero, contact, exterior, coeff_X_pow, ite_false, zero_mul,
      mul_zero, zero_add, add_zero, sub_zero]
    apply Finset.sum_congr rfl
    intro i _
    norm_num
    ring <;> simp
  simp_rw [he, A.lower_eval]
  exact continuousOn_finsetSum _ (fun i _ ↦ by fun_prop)

end SquareExteriorPrices

/-- A genuine normalized square on the zero quadratic face moves to the
infinite exterior spectrum if no finite zero-constant chart exists. -/
theorem SquarePriceFaceChart.exterior_limit (F : SquarePriceFaceChart)
    (hU : F.U.coeff 2 = 0) (hstop : ∀ V : SquarePriceFaceChart, V.U.coeff 0 ≠ 0) :
    let A := F.exteriorPrices
    ∃ x ∈ Ioo F.x 1,
      A.quadraticBudget 0 x = 0 ∧ 0 < A.i₂ x ∧
      0 ≤ (A.width 0 x).coeff 0 ∧ 0 < (A.width 0 x).coeff 1 ∧
      (A.width 0 x).coeff 2 = 0 ∧ F.p * x + (1 - x) / F.q < 1 := by
  let A := F.exteriorPrices
  let r₀ := F.e⁻¹
  let x₀ := F.x
  have hx₀ : x₀ ∈ Ioo (0 : ℝ) 1 := ⟨F.x_pos, F.x_lt_one⟩
  obtain ⟨hr₀, _, _, _, _, hW₀⟩ := F.exterior_initial
  have hr₀' : r₀ ∈ Ioc 0 1 := hr₀
  have hr₀₁ : r₀ ≤ 1 := hr₀'.2
  have hr₀p : 0 < r₀ := hr₀'.1
  have hw₀ (j : ℕ) : (A.width r₀ x₀).coeff j = r₀ ^ 2 * F.U.coeff j := by
    rw [show A.width r₀ x₀ = _ from hW₀, coeff_C_mul]
  obtain ⟨h₃, hquad, _⟩ := A.width_high_readings hr₀₁ x₀
  have hi₂ : 0 < A.i₂ x₀ := by
    apply pos_of_mul_pos_right _ (sq_nonneg (A.g₂ r₀))
    rw [← h₃, hw₀]
    exact mul_pos (sq_pos_of_pos hr₀p) F.U_top_pos
  have hzero : A.quadraticBudget r₀ x₀ = 0 := by
    have he := hw₀ 2
    rw [hquad, hU, mul_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (sq_pos_of_pos (A.g₂_pos hr₀₁)).ne'
  obtain ⟨x₁, hx₁, hquad₁⟩ := A.quadraticBudget_at_zero_exists hr₀' hx₀ hi₂ hzero
  let D := Icc x₀ x₁
  have hy₀ : x₀ ∈ D := ⟨le_rfl, hx₁.1.le⟩
  have hy₁ : x₁ ∈ D := ⟨hx₁.1.le, le_rfl⟩
  have hpath (x : ℝ) (hx : x ∈ D) :
      A.exteriorAt x ∈ Icc 0 r₀ ∧ A.quadraticBudget (A.exteriorAt x) x = 0 ∧
        0 < A.i₂ x ∧ 0 < A.gap₁ + A.amplitudeSum x * A.gap₂ :=
    A.exteriorAt_spec hr₀' hx₀.1.le hx₁.2.le hi₂ hzero hquad₁ hx
  have he₀ : A.exteriorAt x₀ = r₀ := by
    unfold SquareExteriorPrices.exteriorAt
    rw [A.amplitudeSum_eq hi₂ hzero]
    exact (A.inverse_exterior_from_sum hr₀₁).2.symm
  have he₁ : A.exteriorAt x₁ = 0 := by
    unfold SquareExteriorPrices.exteriorAt
    rw [A.amplitudeSum_eq (hpath x₁ hy₁).2.2.1 hquad₁]
    exact (A.inverse_exterior_from_sum (by norm_num)).2.symm
  have hlin₁ := A.quadraticBudget_linear_pos (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (hpath x₁ hy₁).2.2.1 hquad₁
  have hmono := A.amplitudeSum_strictAntiOn hx₀.1.le hx₁.2.le hi₂ hlin₁
  have hsum (x : ℝ) (hx : x ∈ D) :
      A.amplitudeSum x = A.rootSum (A.exteriorAt x) :=
    A.amplitudeSum_eq (hpath x hx).2.2.1 (hpath x hx).2.1
  have hlim (x : ℝ) (hx : x ∈ D) : A.exteriorAt x ≤ 1 :=
    (hpath x hx).1.2.trans hr₀₁
  have hpositive (x : ℝ) (hx : x ∈ D) (hx' : x < x₁) : 0 < A.exteriorAt x := by
    rcases eq_or_lt_of_le (hpath x hx).1.1 with hz | h
    · have hsep := hmono hx hy₁ hx'
      rw [hsum x hx, hsum _ hy₁, he₁, ← hz] at hsep
      exact (lt_irrefl _ hsep).elim
    · exact h
  have hstrict₁ (x : ℝ) (hx : x ∈ D) (hx' : x₀ < x) :
      0 < (A.width (A.exteriorAt x) x).coeff 1 := by
    let r := A.exteriorAt x
    have hr₁ : r < r₀ := by
      apply (hpath x hx).1.2.lt_of_ne
      intro h
      have hsep := hmono hy₀ hx hx'
      rw [hsum _ hy₀, he₀, hsum x hx, h] at hsep
      exact lt_irrefl _ hsep
    have h₁ := A.linearBudget_exterior_gain (hpath x hx).1.1 hr₁ hr₀₁ hx₀.1.le hi₂ hzero
    have h₂ := A.linearBudget_amplitude_gain
      ⟨(hpath x hx).1.1, hlim x hx⟩ hx₀.1.le hx' (hx.2.trans hx₁.2.le)
    have hstart : 0 ≤ A.linearBudget r₀ x₀ := by
      unfold SquareExteriorPrices.linearBudget
      rw [hw₀]
      positivity [F.U_nonneg 1]
    have hratio := hstart.trans_lt (h₁.trans h₂)
    unfold SquareExteriorPrices.linearBudget at hratio
    exact ((div_pos_iff.mp hratio).resolve_right
      (fun h ↦ (not_lt_of_ge (sq_nonneg (A.g₂ r))) h.2)).1
  have hcont := A.constantBudget_continuousOn
    (fun x hx ↦ (hpath x hx).2.2.1) (fun x hx ↦ (hpath x hx).2.2.2) hlim
  have hconstant : 0 ≤ (A.width 0 x₁).coeff 0 := by
    by_contra! hn
    have hstart : 0 < (A.width (A.exteriorAt x₀) x₀).coeff 0 := by
      rw [he₀, hw₀]
      exact mul_pos (sq_pos_of_pos hr₀p) ((F.U_nonneg 0).lt_of_ne (Ne.symm (hstop F)))
    have hend : (A.width (A.exteriorAt x₁) x₁).coeff 0 < 0 := he₁.symm ▸ hn
    obtain ⟨y, hy, hym⟩ := intermediate_value_Icc' hx₁.1.le hcont ⟨hend.le, hstart.le⟩
    change (A.width (A.exteriorAt y) y).coeff 0 = 0 at hym
    have hy₀ : x₀ < y := hy.1.lt_of_ne (fun h ↦ hstart.ne' (h ▸ hym))
    have hy₁ : y < x₁ := hy.2.lt_of_ne (fun h ↦ hend.ne (h ▸ hym))
    obtain ⟨h₃, h₂, _⟩ := A.width_high_readings (hlim y hy) y
    have hwidth (j : ℕ) : 0 ≤ (A.width (A.exteriorAt y) y).coeff j := by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ 3 < j by omega) with
        rfl | rfl | rfl | rfl | hj
      · rw [hym]
      · exact (hstrict₁ y hy hy₀).le
      · rw [h₂, (hpath y hy).2.1, mul_zero]
      · rw [h₃]
        positivity [(hpath y hy).2.2.1]
      · rw [coeff_eq_zero_of_natDegree_lt ((A.width_degree _ _).trans_lt hj)]
    obtain ⟨V, hV⟩ := F.exterior_finite_chart (hpositive y hy hy₁) (hpath y hy).1.2
      hy.1 (hy.2.trans_lt hx₁.2) (hpath y hy).2.2.1 (hpath y hy).2.1 hwidth
    exact hstop V ((hV 0).mpr hym)
  have hfinal₁ := hstrict₁ x₁ hy₁ hx₁.1
  rw [he₁] at hfinal₁
  have hfinal₂ := (A.width_high_readings (r := 0) (by norm_num) x₁).2.1
  rw [hquad₁, mul_zero] at hfinal₂
  have hprice : F.p * x₁ + (1 - x₁) / F.q < 1 := by
    have hgain := mul_nonneg (sub_nonneg.mpr hx₁.1.le)
      (sub_nonneg.mpr (mul_le_one₀ F.p_lt_one.le F.q_pos.le F.q_lt_one.le))
    apply lt_of_mul_lt_mul_right _ F.q_pos.le
    rw [add_mul, div_mul_cancel₀ _ F.q_pos.ne']
    have h := mul_lt_mul_of_pos_right F.strict_price F.q_pos
    rw [add_mul, div_mul_cancel₀ _ F.q_pos.ne', one_mul] at h
    rw [one_mul]
    nlinarith only [hgain, h]
  exact ⟨x₁, hx₁, hquad₁, (hpath x₁ hy₁).2.2.1, hconstant, hfinal₁, hfinal₂, hprice⟩

end SPR.N7
