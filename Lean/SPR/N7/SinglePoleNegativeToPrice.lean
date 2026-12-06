import SPR.N7.SinglePoleMotionChart
import SPR.N7.EndFourHeightBenchmark

/-!
# The strict benchmark on the transported boundary

Evaluating the same quadratic price before the first reference
pole gives its exact three-term sum. This also recovers the
strict mixed benchmark when one early amplitude is zero.
-/

namespace SPR.N7

open Polynomial Set SPR.General.RadiusBound

/-- The exact price at a finite early point is its signed sum
with the same three spectral readings. -/
theorem singlePole_early_price_identity {f u l m v : ℝ} {H I U N : ℝ[X]}
    (hf : 0 < f) (hfu : f < u) (hul : u < l) (hlm : l < m) (hmv : m < v) (hv : v < 1)
    (hN : N.natDegree ≤ 2)
    (hS : (1 - X) ^ 2 * H + singlePoleReference u v * U =
      singlePoleContactPair l m ^ 2 * I)
    (hEq : let G := singlePoleContactPair l m
      let a := G.eval 1
      C a * (G * I) - singlePoleReference u v * singlePoleAffine (a * I.coeff 2) = (1 - X) * N) :
    let G := singlePoleContactPair l m
    let T := singlePoleReference u v
    let z (t : ℝ) := singlePoleRatio l m 1 t * H.eval t
    N.eval f / T.eval f = G.eval 1 *
      (z 0 / (u * v * f) + z u / (u * (v - u) * (u - f)) -
        z v / (v * (v - u) * (v - f))) := by
  have hu := hf.trans hfu
  let G := singlePoleContactPair l m
  let T := singlePoleReference u v
  let a := G.eval 1
  let z := fun t : ℝ ↦ singlePoleRatio l m 1 t * H.eval t
  let p : Fin 3 → ℝ := ![0, u, v]
  have huv := hul.trans (hlm.trans hmv)
  have hl := hu.trans hul
  have hm := hl.trans hlm
  have hv₀ := hu.trans huv
  have hG (t : ℝ) : G.eval t = (t - l) * (t - m) := by
    simp only [G, singlePoleContactPair, eval_mul, eval_sub, eval_C, eval_X]
  have hT (t : ℝ) : T.eval t = t * (t - u) * (t - v) := by
    simp only [T, singlePoleReference, eval_mul, eval_sub, eval_C, eval_X]
  have hval {t : ℝ} (ht : t = 0 ∨ t = u ∨ t = v) : N.eval t = a * z t := by
    have htz : T.eval t = 0 := by rcases ht with h | h | h <;> simp [h, hT]
    have ht₁ : t < 1 := by
      rcases ht with rfl | rfl | rfl
      · exact hv₀.trans hv
      · exact huv.trans hv
      · exact hv
    have hG₀ : G.eval t ≠ 0 := by
      rw [hG]
      rcases ht with rfl | rfl | rfl
      · exact mul_ne_zero (sub_ne_zero.mpr hl.ne) (sub_ne_zero.mpr hm.ne)
      · exact mul_ne_zero (sub_ne_zero.mpr hul.ne) (sub_ne_zero.mpr (hul.trans hlm).ne)
      · exact mul_ne_zero (sub_ne_zero.mpr (hlm.trans hmv).ne.symm) (sub_ne_zero.mpr hmv.ne.symm)
    have hh := congrArg (eval t) hS
    have hn := congrArg (eval t) hEq
    change ((1 - X) ^ 2 * H + T * U).eval t = (G ^ 2 * I).eval t at hh
    change (C a * (G * I) - T * singlePoleAffine (a * I.coeff 2)).eval t =
      ((1 - X) * N).eval t at hn
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C,
      htz, zero_mul, add_zero, sub_zero] at hh hn
    let w := 1 - t
    let g := G.eval t
    have hw : 0 < w := sub_pos.mpr ht₁
    change w ^ 2 * H.eval t = g ^ 2 * I.eval t at hh
    change a * (g * I.eval t) = w * N.eval t at hn
    have hz : z t = w / g * H.eval t := by
      unfold z singlePoleRatio w g
      rw [hG]
    have he : w * (g * N.eval t) = w * (a * w * H.eval t) := by
      linear_combination -g * hn - a * hh
    have hh' := mul_left_cancel₀ hw.ne' he
    calc
      N.eval t = (a * w * H.eval t) / g := (eq_div_iff hG₀).mpr (by linear_combination hh')
      _ = _ := by rw [hz]; ring
  have hp : StrictMono p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
    · exact hu
    · exact hv₀
    · exact huv
  have hTm : T.Monic := (monic_X.mul (monic_X_sub_C u)).mul (monic_X_sub_C v)
  have hTform : T = C T.leadingCoeff * nodeProduct p := by
    rw [hTm.leadingCoeff, map_one, one_mul, nodeProduct, Fin.prod_univ_three]
    simp [T, singlePoleReference, p]
  have hTf : 0 < T.eval f := by
    rw [hT, mul_assoc]
    exact mul_pos hf (mul_pos_of_neg_of_neg (sub_neg.mpr hfu) (sub_neg.mpr (hfu.trans huv)))
  have hN' : N.natDegree < Fintype.card (Fin 3) := by simpa using Nat.lt_succ_of_le hN
  have he := eval_div_eq_poleSum hp.injective hTm.ne_zero hTform hN' hTf.ne'
  have hD₀ : T.derivative.eval 0 = u * v := by
    simp [T, singlePoleReference, derivative_mul, derivative_sub]
  have hD₁ : T.derivative.eval u = -(u * (v - u)) := by
    simp [T, singlePoleReference, derivative_mul, derivative_sub]
    ring
  have hD₂ : T.derivative.eval v = v * (v - u) := by
    simp [T, singlePoleReference, derivative_mul, derivative_sub]
  rw [poleSum, Fin.sum_univ_three] at he
  change N.eval f / T.eval f =
    N.eval 0 / T.derivative.eval 0 / (f - 0) + N.eval u / T.derivative.eval u / (f - u) +
      N.eval v / T.derivative.eval v / (f - v) at he
  simp only [sub_zero] at he
  rw [hval (Or.inl rfl), hval (Or.inr (Or.inl rfl)), hval (Or.inr (Or.inr rfl)),
    hD₀, hD₁, hD₂, ← neg_sub u f, ← neg_sub v f] at he
  change N.eval f / T.eval f = a *
    (z 0 / (u * v * f) + z u / (u * (v - u) * (u - f)) -
      z v / (v * (v - u) * (v - f)))
  simpa only [div_div, div_neg, neg_mul, neg_div, neg_neg, mul_sub, mul_add, mul_div_assoc,
    mul_neg, sub_eq_add_neg] using he

/-- The negative sample yields the strict mixed comparison at the
three actual reference nodes, allowing zero early amplitudes. -/
theorem SinglePoleMotionExit.strict_price (E : SinglePoleMotionExit) :
    let Z (t : ℝ) := singlePoleRatio E.l E.m 1 t * E.H.eval t
    (E.v - E.u) * Real.sqrt (Z 0) + E.v * Real.sqrt (Z E.u) <
      E.u * Real.sqrt (Z E.v) := by
  let Z (t : ℝ) := singlePoleRatio E.l E.m 1 t * E.H.eval t
  let G := singlePoleContactPair E.l E.m
  let T := singlePoleReference E.u E.v
  let a := G.eval 1
  have hu := E.x_pos.trans E.x_u
  have hl := hu.trans E.u_l
  have hm := hl.trans E.l_m
  have hu_v := E.u_l.trans (E.l_m.trans E.m_v)
  have ha : 0 < a := by
    simp only [a, G, singlePoleContactPair, eval_mul, eval_sub, eval_X, eval_C]
    exact mul_pos (sub_pos.mpr (E.l_m.trans (E.m_v.trans E.v_one)))
      (sub_pos.mpr (E.m_v.trans E.v_one))
  have hT : 0 < T.eval E.x := by
    unfold T singlePoleReference
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_assoc]
    exact mul_pos E.x_pos (mul_pos_of_neg_of_neg (sub_neg.mpr E.x_u)
      (sub_neg.mpr (E.x_u.trans hu_v)))
  have h := div_neg_of_neg_of_pos E.negative hT
  rw [singlePole_early_price_identity E.x_pos E.x_u E.u_l E.l_m E.m_v E.v_one
    E.N_degree E.spectrum E.price] at h
  have hsum : Z 0 / (E.u * E.v * E.x) + Z E.u / (E.u * (E.v - E.u) * (E.u - E.x)) -
      Z E.v / (E.v * (E.v - E.u) * (E.v - E.x)) < 0 := neg_of_mul_neg_right h ha.le
  have hZ₀ : 0 ≤ Z 0 :=
    mul_nonneg (div_nonneg (by norm_num) (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr hl.le) (sub_nonpos.mpr hm.le))) (E.H_nonneg 0)
  have hZ₁ : 0 ≤ Z E.u :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (hu_v.trans E.v_one).le)
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr E.u_l.le)
        (sub_nonpos.mpr (E.u_l.trans E.l_m).le))) (E.H_nonneg E.u)
  have hZ₂ : 0 ≤ Z E.v :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr E.v_one.le)
      (mul_nonneg (sub_nonneg.mpr (E.l_m.trans E.m_v).le) (sub_nonneg.mpr E.m_v.le)))
      (E.H_nonneg E.v)
  exact fourHeight_price_of_signed_sum E.x_pos E.x_u hu_v hZ₀ hZ₁ hZ₂ hsum

end SPR.N7
