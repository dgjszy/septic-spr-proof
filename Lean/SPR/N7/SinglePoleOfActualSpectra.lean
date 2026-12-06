import SPR.N7.SinglePoleHalfDistanceSynthesis
import SPR.N7.SinglePoleTailTransport
import SPR.N7.SinglePoleRetainedTransport

/-!
# One normalized chart for the actual first and tail payments

Both actual payments accompany the same polynomial spectrum and
its ordinary width. The normalized first pole then lies below one
half, and the same strict baseline is available for further motion.
-/

namespace SPR.N7

open Polynomial

private theorem growth_quadratic_eval {H : ℝ[X]} (hH : H.natDegree ≤ 2) (t : ℝ) :
    H.eval t = H.coeff 2 * t ^ 2 + H.coeff 1 * t + H.coeff 0 := by
  rw [eval_eq_sum_range' (show H.natDegree < 3 by omega)]
  simp [Finset.sum_range_succ]
  ring

private theorem growth_residual_values {H I U : ℝ[X]} {u l m v c d : ℝ}
    (hu : 0 < u) (hul : u < l) (hlm : l < m) (hmv : m < v)
    (hS : ((X - C c) * (X - C d)) ^ 2 * H +
        X * ((X - C u) * (X - C v)) * U = ((X - C l) * (X - C m)) ^ 2 * I)
    {t : ℝ} (ht : t ∈ ({0, u, v} : Set ℝ)) :
    I.eval t = fourHeightRatio l m c d t ^ 2 * H.eval t := by
  have hp : t = 0 ∨ t = u ∨ t = v := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ht
  have hz : t * ((t - u) * (t - v)) = 0 := by
    rcases hp with rfl | rfl | rfl <;> simp
  have hl : t ≠ l := by
    rcases hp with rfl | rfl | rfl
    · exact (hu.trans hul).ne
    · exact hul.ne
    · exact (hlm.trans hmv).ne.symm
  have hm : t ≠ m := by
    rcases hp with rfl | rfl | rfl
    · exact (hu.trans (hul.trans hlm)).ne
    · exact (hul.trans hlm).ne
    · exact hmv.ne.symm
  have he := congrArg (eval t) hS
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at he
  rw [hz, zero_mul, add_zero] at he
  unfold fourHeightRatio
  rw [div_pow, div_mul_eq_mul_div]
  apply (eq_div_iff (pow_ne_zero _ (mul_ne_zero (sub_ne_zero.mpr hl) (sub_ne_zero.mpr hm)))).mpr
  linarith only [he]

/-- The actual four-contact spectra, source and tail price give the
common normalized chart strictly below the midpoint. -/
theorem singlePole_half_distance_of_spectra {B F Q H I U : ℝ[X]}
    {f u l j m v c s d r α : ℝ}
    (hf : 0 < f) (hu : 0 < u) (hul : u < l) (hlj : l < j) (hjm : j < m)
    (hmv : m < v) (hvc : v < c) (hcs : c < s) (hsd : s < d) (hdr : d < r)
    (hα : 0 < α) (hB : B.natDegree ≤ 3)
    (hBu : B.eval u < 0) (hBl : 0 < B.eval l) (hBd : 0 < B.eval d)
    (hF : F = C α * sourceTriple f j s) (hQu : 0 < Q.eval u)
    (hQ : Q = ((X - C c) * (X - C d)) ^ 2 * H)
    (hQeval : ∀ t ∈ ({0, u, v} : Set ℝ), Q.eval t = B.eval t * F.eval t)
    (hH : H.natDegree ≤ 2) (hI : I.natDegree ≤ 2) (hU : U.natDegree ≤ 3)
    (hHn : ∀ t ≥ 0, 0 ≤ H.eval t) (hIn : ∀ t ≥ 0, 0 ≤ I.eval t)
    (hH₀ : 0 < H.eval 0) (hUn : ∀ i, 0 ≤ U.coeff i)
    (hUc : 0 < U.eval c) (hUd : 0 < U.eval d)
    (hS : ((X - C c) * (X - C d)) ^ 2 * H +
        X * ((X - C u) * (X - C v)) * U = ((X - C l) * (X - C m)) ^ 2 * I)
    (hTail : -F.eval r / r ^ 3 < -F.eval u / u ^ 3) :
    ∃ E : SinglePoleBaseline, E.u < 1 / 2 := by
  let φ := growthToProjective d
  let a (t : ℝ) := 1 - t / d
  let b := φ c
  let U' := C (a u * a v) * growthProjectiveWidth d U
  let k := (U'.eval b)⁻¹
  have hlm := hlj.trans hjm
  have huj := hul.trans hlj
  have huv := hul.trans (hlm.trans hmv)
  have hms := hmv.trans (hvc.trans hcs)
  have hc := (hu.trans huv).trans hvc
  have hcd := hcs.trans hsd
  have hd := hc.trans hcd
  have hvd := hvc.trans hcd
  have hud := huv.trans hvd
  have hb : 0 < b := div_pos (mul_pos hd hc) (sub_pos.mpr hcd)
  have ha {t : ℝ} (ht : t < d) : 0 < a t :=
    sub_pos.mpr ((div_lt_one hd).mpr ht)
  have hJ : 0 < growthProjectiveScale d b := by
    rw [show growthProjectiveScale d b = d / (d - c) from (growthProjective_inverse hd hcd).1]
    exact div_pos hd (sub_pos.mpr hcd)
  have hU' : 0 < U'.eval b := by
    change 0 < (C (a u * a v) * growthProjectiveWidth d U).eval b
    rw [eval_mul, eval_C, growthProjectiveWidth_eval hU hJ.ne',
      (growthProjective_inverse hd hcd).2]
    exact mul_pos (mul_pos (ha hud) (ha hvd)) (mul_pos (pow_pos hJ _) hUc)
  have hk : 0 < k := inv_pos.mpr hU'
  have hp := fourHeight_price_of_spectra hu hul hlj hjm hmv hvc hcs hsd hf hα
    hB hBu hBl hBd hF hQu hQ hQeval hHn
  have hShape := fourHeight_residual_shape hu hul hlm hmv hvc hcd
    (fun t ht ↦ growth_quadratic_eval hH t ▸ hHn t ht)
    (fun t ht ↦ growth_quadratic_eval hI t ▸ hIn t ht)
    (fun t ht ↦ by
      rw [← growth_quadratic_eval hH, ← growth_quadratic_eval hI]
      exact growth_residual_values hu hul hlm hmv hS ht)
    (by simpa only [growth_quadratic_eval hH] using hp)
  have hHn' (t : ℝ) : 0 ≤ H.eval t := (growth_quadratic_eval hH t).symm ▸ hShape.2.2.1 t
  have hH₁ : 0 < H.eval u := by
    rw [hQ, eval_mul, eval_pow] at hQu
    exact pos_of_mul_pos_right hQu (sq_nonneg _)
  obtain ⟨hr₀, hr₁, _⟩ := fourHeight_ratio_at_poles hu hul hlm hmv hvc hcd
  obtain ⟨E, E_u, E_l, E_m, E_v, E_H, _, _⟩ :=
    singlePoleBaseline_of_growth hu hul hlm hmv hvc hcd hH hI hU hShape.1.le hHn' hIn
      hUn hUc hUd hS (mul_pos (zero_lt_one.trans hr₀) hH₀)
      (mul_pos ((zero_lt_one.trans hr₀).trans hr₁) hH₁) hp
  obtain ⟨hfu, hRetained⟩ := growth_retained_price hu hul hlj hjm hmv hvc hcs hsd hf hα
    hB hBu hBl hBd hF hQu hQ hQeval hHn
  have hf' : 0 < φ f / b :=
    div_pos (div_pos (mul_pos hd hf) (sub_pos.mpr (hfu.trans hud))) hb
  have hmono := growthToProjective_strictMonoOn hd
  have hfu' : φ f / b < E.u := by
    rw [E_u]
    exact div_lt_div_of_pos_right (hmono (hfu.trans hud) hud hfu) hb
  have hs' : 1 < φ s / b := (one_lt_div₀ hb).mpr (hmono hcd hsd hcs)
  have htail' : -(sourceTriple f j s).eval r / r ^ 3 <
      -(sourceTriple f j s).eval u / u ^ 3 := by
    simp only [hF, eval_mul, eval_C] at hTail
    have he (t : ℝ) : -(α * (sourceTriple f j s).eval t) / t ^ 3 =
        α * (-(sourceTriple f j s).eval t / t ^ 3) := by
      simp only [div_eq_mul_inv]
      ring
    simp only [he] at hTail
    exact lt_of_mul_lt_mul_left hTail hα.le
  have hTailProduct := growth_tail_projective_product hf hfu huj hjm hms hsd hdr htail'
  have hTailNormal : 1 <
      (1 - (φ f / b) / E.u) * (E.m / E.u - 1) * ((φ s / b) / E.u - 1) := by
    rw [E_u, E_m]
    change 1 < (1 - (φ f / b) / (φ u / b)) * ((φ m / b) / (φ u / b) - 1) *
      ((φ s / b) / (φ u / b) - 1)
    rw [div_div_div_cancel_right₀ hb.ne', div_div_div_cancel_right₀ hb.ne',
      div_div_div_cancel_right₀ hb.ne']
    exact hTailProduct
  have hNormal :=
    growth_normalized_retained_price hk hf hfu hul hlm hmv hvc hcs hsd rfl hH hRetained
  refine ⟨E, E.half_distance hf' hfu' hs' hTailNormal ?_⟩
  simpa only [E_u, E_l, E_m, E_v, E_H] using hNormal

end SPR.N7
