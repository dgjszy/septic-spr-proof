import SPR.N7.SinglePolePureCoefficients
import SPR.N7.SinglePoleMotionChart

/-!
# Strict signs from a normalized pure-cubic midpoint spectrum

The positive common scale multiplies each genuine residual
and price coefficient. The exact late gap then gives the
inputs to the three closed-square sign polynomials.
-/

namespace SPR.N7

open Polynomial SPR.N7.EndpointCertificate

/-- The pure-cubic midpoint makes all three fixed sign polynomials
strictly positive if the lower residual is positive definite and
the same exact price has its early negative test. -/
theorem SinglePoleBaseline.pure_midpoint_signs (E : SinglePoleBaseline)
    {N : ℝ[X]} {x : ℝ} (hu : E.u = 1 / 2) (hU : E.U = X ^ 3)
    (hH : E.H.coeff 1 ^ 2 < 4 * E.H.coeff 2 * E.H.coeff 0)
    (hNd : N.natDegree ≤ 2) (hx : 0 < x) (hxu : x < E.u)
    (hN₀ : 0 < N.eval 0) (hNu : 0 < N.eval E.u) (hn : N.eval x < 0)
    (hN : let G := singlePoleContactPair E.l E.m
      let a := G.eval 1
      C a * (G * E.I) - singlePoleReference E.u E.v * singlePoleAffine (a * E.I.coeff 2) =
        (1 - X) * N) :
    let q := midpointScaledReadings (1 - E.l) (1 - E.m)
    0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2 := by
  let L := 1 - E.l
  let M := 1 - E.m
  let a := L * M
  let S := E.l + E.m
  let p := E.l * E.m
  let b := 2 * (L + M) - 6 * a + 2 * a ^ 3
  let d₀ := 1 - (1 + 4 * S) * a ^ 2
  let d := a * d₀
  let e := 2 * a * b
  let V := 2 * a * (b - d)
  let σ := a * b + V
  let W := a * (b - d)
  let i₁ := 2 * S * e - σ
  let i₀ := d₀ - e - i₁
  let h₂ := i₀ - 3 * S ^ 2 * e + 2 * p * e + 2 * S * σ - W
  let h₁ := 2 * (1 - S) * h₂ - 4 * S ^ 3 * e + 6 * p * S * e +
    (3 * S ^ 2 - 2 * p) * σ - 2 * S * W
  let h₀ := p ^ 2 * i₀
  let n₂ := e * (1 - (1 + S) * a)
  let n₁ := a * ((p - S) * i₀ + p * i₁) - W * (1 - a)
  let n₀ := a * p * i₀
  have ha : 0 < a := mul_pos (sub_pos.mpr (E.l_m.trans (E.m_v.trans E.v_one)))
    (sub_pos.mpr (E.m_v.trans E.v_one))
  obtain ⟨hb, hgap⟩ := E.pure_midpoint_gap hu hU
  change 0 < b at hb
  change b * (1 - E.v) = d at hgap
  have he : 0 < e := mul_pos (mul_pos (by norm_num) ha) hb
  have hV : e * E.v = V := by
    unfold e V
    linear_combination -(2 * a) * hgap
  have hσ : e * (E.u + E.v) = σ := by
    rw [hu]
    unfold σ
    change e * (1 / 2 + E.v) = a * b + V
    unfold e at hV ⊢
    linarith only [hV]
  have hW : e * (E.u * E.v) = W := by
    rw [hu]
    unfold e W
    change 2 * a * b * E.v = 2 * a * (b - d) at hV
    linarith only [hV]
  have hSpectrum : (1 - X) ^ 2 * E.H + singlePoleReference E.u E.v * X ^ 3 =
      singlePoleContactPair E.l E.m ^ 2 * E.I := by
    have h := E.spectrum
    rw [hU] at h
    simpa only [singlePoleReference, singlePoleContactPair, mul_assoc] using h
  obtain ⟨hi₂, hi₁, hh₂, hh₁, hh₀, hn₂, hn₁, hn₀⟩ :=
    singlePole_pure_cubic_coefficients E.H_degree E.I_degree hNd hSpectrum hN
  have hIvalue : E.I.eval 1 = (1 - E.v) / (2 * a ^ 2) := by
    have h := congrArg (eval (1 : ℝ)) E.spectrum
    simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X, eval_C, sub_self,
      zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, one_mul, E.U_at_one, mul_one, hu] at h
    change (1 - 1 / 2) * (1 - E.v) = a ^ 2 * E.I.eval 1 at h
    apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ ha.ne'))).mpr
    linarith only [h]
  have hIscale : e * E.I.eval 1 = d₀ := by
    rw [hIvalue]
    unfold e
    calc
      _ = b * (1 - E.v) / a := by field_simp [ha.ne'] <;> ring
      _ = _ := by rw [hgap, show d = a * d₀ from rfl, mul_div_cancel_left₀ _ ha.ne']
  have hI₁ : e * E.I.coeff 1 = i₁ := by
    change E.I.coeff 1 = 2 * S - (E.u + E.v) at hi₁
    rw [hi₁]
    unfold i₁
    nlinarith only [hσ]
  have hI₀ : e * E.I.coeff 0 = i₀ := by
    rw [motionQuadratic_eval E.I_degree, hi₂] at hIscale
    unfold i₀
    nlinarith only [hI₁, hIscale]
  have hH₂ : e * E.H.coeff 2 = h₂ := by
    change E.H.coeff 2 = E.I.coeff 0 - 3 * S ^ 2 + 2 * p + 2 * S * (E.u + E.v) - E.u * E.v at hh₂
    rw [hh₂]
    unfold h₂
    linear_combination hI₀ + (2 * S) * hσ - hW
  have hH₁ : e * E.H.coeff 1 = h₁ := by
    change E.H.coeff 1 = 2 * (1 - S) * E.H.coeff 2 - 4 * S ^ 3 + 6 * p * S +
      (3 * S ^ 2 - 2 * p) * (E.u + E.v) - 2 * S * (E.u * E.v) at hh₁
    rw [hh₁]
    unfold h₁
    linear_combination (2 * (1 - S)) * hH₂ + (3 * S ^ 2 - 2 * p) * hσ - (2 * S) * hW
  have hH₀ : e * E.H.coeff 0 = h₀ := by
    change E.H.coeff 0 = p ^ 2 * E.I.coeff 0 at hh₀
    rw [hh₀]
    unfold h₀
    linear_combination p ^ 2 * hI₀
  have hn₂' : e * N.coeff 2 = n₂ := by
    change N.coeff 2 = 1 - (1 + S) * a at hn₂
    rw [hn₂]
  have hn₁' : e * N.coeff 1 = n₁ := by
    change N.coeff 1 = a * ((p - S) * E.I.coeff 0 + p * E.I.coeff 1) -
      (E.u * E.v) * (1 - a) at hn₁
    rw [hn₁]
    unfold n₁
    linear_combination (a * (p - S)) * hI₀ + (a * p) * hI₁ - (1 - a) * hW
  have hn₀' : e * N.coeff 0 = n₀ := by
    change N.coeff 0 = a * p * E.I.coeff 0 at hn₀
    rw [hn₀]
    unfold n₀
    linear_combination (a * p) * hI₀
  rw [hu] at hxu hNu
  obtain ⟨hdisc, hslope⟩ := singlePole_midpoint_price_signs hNd hx hxu hN₀ hNu hn
  have hg₀ : 2 - L - M = S := by unfold L M S; ring
  have hg₁ : S - 1 + a = p := by unfold a L M p S; ring
  have hform : midpointScaledReadings L M =
      (4 * h₀ * h₂ - h₁ ^ 2, n₁ ^ 2 - 4 * n₀ * n₂, n₁ + n₂) := by
    dsimp only [midpointScaledReadings]
    rw [hg₀, hg₁]
  rw [hform, ← hH₀, ← hH₁, ← hH₂, ← hn₀', ← hn₁', ← hn₂']
  change 0 < 4 * (e * E.H.coeff 0) * (e * E.H.coeff 2) - (e * E.H.coeff 1) ^ 2 ∧
    0 < (e * N.coeff 1) ^ 2 - 4 * (e * N.coeff 0) * (e * N.coeff 2) ∧
    0 < e * N.coeff 1 + e * N.coeff 2
  refine ⟨?_, ?_, ?_⟩
  · calc
      0 < e ^ 2 * (4 * E.H.coeff 2 * E.H.coeff 0 - E.H.coeff 1 ^ 2) :=
        mul_pos (sq_pos_of_pos he) (sub_pos.mpr hH)
      _ = _ := by ring
  · calc
      0 < e ^ 2 * (N.coeff 1 ^ 2 - 4 * N.coeff 0 * N.coeff 2) :=
        mul_pos (sq_pos_of_pos he) hdisc
      _ = _ := by ring
  · rw [← mul_add]
    exact mul_pos he hslope

end SPR.N7
