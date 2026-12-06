import SPR.N7.EightTailResidualRoots
import SPR.N7.TwoExchangeSpectra

/-!
# The cubic residual of the balanced four-contact layout

If the residual has a conjugate-pair center at or after the first
contact, its squared modulus makes the early Hermite price strictly
larger. The two-exchange price forces the opposite inequality. The
remaining factorization gives positive and strictly increasing residual
values after the first contact.
-/

namespace SPR.N7

open Polynomial

noncomputable section

/-- The logarithmic derivative of a positive scaled squared modulus. -/
theorem quadratic_tail_derivative {a w d m : ℝ} (hp : 0 < (w - a) ^ 2 + d ^ 2) :
    HasDerivAt (fun t ↦ m * ((w - t) ^ 2 + d ^ 2))
      ((m * ((w - a) ^ 2 + d ^ 2)) * (-2 * ((w - a) / ((w - a) ^ 2 + d ^ 2)))) a := by
  have h := ((((hasDerivAt_id a).const_sub w).pow 2).add_const (d ^ 2)).const_mul m
  convert h using 1
  dsimp
  field_simp [hp.ne']

/-- The squared tangent gives a lower bound on the ratio of the same
scaled quadratic tail at two points. -/
theorem quadratic_tail_ratio {a b w d m : ℝ} (hm : 0 < m)
    (hp : 0 < (w - a) ^ 2 + d ^ 2) :
    (1 - (b - a) * ((w - a) / ((w - a) ^ 2 + d ^ 2))) ^ 2 ≤
      (m * ((w - b) ^ 2 + d ^ 2)) / (m * ((w - a) ^ 2 + d ^ 2)) := by
  rw [mul_div_mul_left _ _ hm.ne']
  have he : ((w - b) ^ 2 + d ^ 2) / ((w - a) ^ 2 + d ^ 2) -
      (1 - (b - a) * ((w - a) / ((w - a) ^ 2 + d ^ 2))) ^ 2 =
      ((b - a) * d / ((w - a) ^ 2 + d ^ 2)) ^ 2 := by
    generalize hX : (w - a) ^ 2 + d ^ 2 = X at hp ⊢
    field_simp [hp.ne']
    subst X
    ring
  exact sub_nonneg.mp (he ▸ sq_nonneg _)

private theorem mul_strictMonoOn_of_pos {f g : ℝ → ℝ} {a : ℝ}
    (hf : StrictMonoOn f (Set.Ici a)) (hg : StrictMonoOn g (Set.Ici a))
    (hfp : ∀ t ∈ Set.Ici a, 0 < f t) (hgp : ∀ t ∈ Set.Ici a, 0 < g t) :
    StrictMonoOn (fun t ↦ f t * g t) (Set.Ici a) := by
  intro x hx y hy hxy
  exact (mul_lt_mul_of_pos_right (hf hx hy hxy) (hgp _ hx)).trans_le
    (mul_le_mul_of_nonneg_left (hg hx hy hxy).le (hfp _ hy).le)

/-- In the balanced four-contact layout, the early price imposed by the
two-exchange bound makes the cubic residual strictly increasing from `a`. -/
theorem balanced_residual_strictMonoOn {V L Q H : ℝ[X]} {a b c₁ c₂ c₃ u v m : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c₁) (hcu : c₁ < u) (huv : u < v)
    (hvc : v < c₂) (hcC : c₂ < c₃) (hm : 0 < m)
    (hHmonic : H.Monic) (hHdeg : H.natDegree = 3) (hH₀ : 0 < H.eval 0)
    (hHn : ∀ t, 0 ≤ t → 0 ≤ H.eval t) (hHa : 0 < H.eval a)
    (hQ : ∀ t, Q.eval t = m * ((t - u) ^ 2 * (t - v) ^ 2 * H.eval t))
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t + (referenceQuartic c₁ c₂ c₃).eval t * V.eval t)
    (hnL : ∀ t, 0 ≤ t → 0 ≤ L.eval t) (hLa : L.eval a = 0) (hLb : L.eval b = 0)
    (hVd : 0 ≤ V.derivative.eval a)
    (hprice : (V.eval b - V.eval a - (b - a) * V.derivative.eval a) / (b - a) ^ 2 <
      V.eval b / ((u - b) * (v - b))) : StrictMonoOn (fun t ↦ H.eval t) (Set.Ici a) := by
  obtain ⟨r, hr, hfactor | hfactor⟩ := eightTail_residual_root_alternatives hHmonic hHdeg hH₀ hHn
  · obtain ⟨ζ, hζ⟩ := hfactor
    let w := ζ.re
    let d := ζ.im
    have hH (t : ℝ) : H.eval t = (t - r) * ((w - t) ^ 2 + d ^ 2) := by
      rw [hζ, Complex.sq_norm, Complex.normSq_apply]
      simp only [w, d, Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
      ring
    have hp : 0 < (w - a) ^ 2 + d ^ 2 := by
      rw [hH] at hHa
      exact pos_of_mul_pos_right hHa (sub_nonneg.mpr (hr.trans ha).le)
    have hw : w < a := by
      by_contra! haw
      let tail (t : ℝ) := m * ((w - t) ^ 2 + d ^ 2)
      let β := -r
      let R := factoredEarlyContactRatio tail c₁ c₂ c₃ u v β
      have hR : R = fun t ↦ Q.eval t / (referenceQuartic c₁ c₂ c₃).eval t := by
        funext t
        rw [hQ, hH, referenceQuartic_eval]
        dsimp only [R, factoredEarlyContactRatio, β, tail]
        ring
      obtain ⟨hRa, hRb, hRd⟩ := width_contact_data_from_spectra ha hab hbc
        (hcu.trans (huv.trans hvc)) hcC hR hdiff hnL hLa hLb
      have opp := width_hermite_gt_factored_early_price (tail := tail)
        (j := (w - a) / ((w - a) ^ 2 + d ^ 2)) ha hab hbc hcu huv hvc hcC (neg_pos.mpr hr)
        (mul_pos hm hp) (div_nonneg (sub_nonneg.mpr haw) hp.le)
        (quadratic_tail_derivative hp) (quadratic_tail_ratio hm hp) hRa hRb hRd hVd
      exact hprice.not_gt opp
    have hinc : StrictMonoOn (fun t ↦ (w - t) ^ 2 + d ^ 2) (Set.Ici a) := by
      intro x hx y hy hxy
      have hbase : 0 ≤ x - w := sub_nonneg.mpr (hw.trans_le hx).le
      have hsq := pow_lt_pow_left₀ (sub_lt_sub_right hxy w) hbase (by decide : 2 ≠ 0)
      simpa only [← neg_sub x w, ← neg_sub y w, neg_sq] using (add_lt_add_left hsq (d ^ 2))
    have hp' (t : ℝ) (ht : t ∈ Set.Ici a) : 0 < (w - t) ^ 2 + d ^ 2 := by
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_neg.mpr (hw.trans_le ht)).ne) (sq_nonneg _)
    have hlin : StrictMonoOn (fun t ↦ t - r) (Set.Ici a) :=
      fun _ _ _ _ h ↦ sub_lt_sub_right h r
    have inc := mul_strictMonoOn_of_pos hlin hinc
      (fun t ht ↦ sub_pos.mpr ((hr.trans ha).trans_le ht)) hp'
    simpa only [hH] using inc
  · obtain ⟨s, t, hst, ht, hH⟩ := hfactor
    have hlin (r : ℝ) : StrictMonoOn (fun t ↦ t - r) (Set.Ici a) :=
      fun _ _ _ _ h ↦ sub_lt_sub_right h r
    have hpos : ∀ r, r < 0 → ∀ x ∈ Set.Ici a, 0 < x - r :=
      fun _ hr _ hx ↦ sub_pos.mpr ((hr.trans ha).trans_le hx)
    have hin := mul_strictMonoOn_of_pos (hlin r) (hlin s) (hpos r hr) (hpos s (hst.trans ht))
    have hin' := mul_strictMonoOn_of_pos hin (hlin t)
      (fun x hx ↦ mul_pos (hpos r hr x hx) (hpos s (hst.trans ht) x hx)) (hpos t ht)
    simpa only [hH] using hin'

/-- For the same two original corner spectra in the balanced layout,
factoring out the two upper double contacts leaves a monic cubic that
strictly increases on the interval starting at the first lower contact. -/
theorem balanced_residual_of_corner_spectra {V L Q : ℝ[X]}
    {r₁ r₂ r₃ c₁ c₂ c₃ a b u v f₁ f₂ z k : ℝ}
    (hr₁ : 0 < r₁) (hra : r₁ < a) (haf₁ : a < f₁) (hf₁b : f₁ < b) (hbc : b < c₁)
    (hcu : c₁ < u) (huf₂ : u < f₂) (hf₂v : f₂ < v) (hvr₂ : v < r₂) (hrc₂ : r₂ < c₂)
    (hcz : c₂ < z) (hzC : z < c₃) (hcr₃ : c₂ < r₃) (hrc₃ : r₃ < c₃)
    (hk : 0 < k) (hQlead : 0 < Q.leadingCoeff) (hQdeg : Q.natDegree = 7) (hQ₀ : 0 < Q.eval 0)
    (hQu : Q.eval u = 0) (hQv : Q.eval v = 0) (hLa : L.eval a = 0) (hLb : L.eval b = 0)
    (hnQ : ∀ t, 0 ≤ t → 0 ≤ Q.eval t) (hnL : ∀ t, 0 ≤ t → 0 ≤ L.eval t)
    (hdiff : ∀ t, 0 ≤ t → Q.eval t = L.eval t + (referenceQuartic c₁ c₂ c₃).eval t * V.eval t)
    (hVdeg : V.natDegree ≤ 3) (hV : ∀ i, 0 ≤ V.coeff i) (hVa : 0 < V.eval a)
    (hBQ : ∀ i : Fin 4, let p := (![0, c₁, c₂, c₃] : Fin 4 → ℝ) i
      Q.eval p = (C k * sourceTriple r₁ r₂ r₃).eval p * (sourceTriple f₁ f₂ z).eval p) :
    ∃ H : ℝ[X], H.Monic ∧ H.natDegree = 3 ∧
      (∀ t, Q.eval t = Q.leadingCoeff * ((t - u) ^ 2 * (t - v) ^ 2 * H.eval t)) ∧
      StrictMonoOn (fun t ↦ H.eval t) (Set.Ici a) := by
  let A := referenceQuartic c₁ c₂ c₃
  have ha := hr₁.trans hra
  have hab := haf₁.trans hf₁b
  have hb := ha.trans hab
  have hbu := hbc.trans hcu
  have huv := huf₂.trans hf₂v
  have hu := hb.trans hbu
  have hv := hu.trans huv
  have hvc := hvr₂.trans hrc₂
  have hvz := hvc.trans hcz
  have hz := hv.trans hvz
  have hAz : 0 < A.eval z := by
    rw [referenceQuartic_eval]
    exact mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hz (by linarith))
      (by linarith)) (by linarith)
  have hAa : 0 < A.eval a := by
    rw [referenceQuartic_eval]
    exact mul_pos (mul_pos (mul_pos ha (by linarith)) (by linarith)) (by linarith)
  have hQa : 0 < Q.eval a := by
    rw [hdiff a ha.le, hLa, zero_add]
    exact mul_pos hAa hVa
  have hQb : Q.eval b = A.eval b * V.eval b := by rw [hdiff b hb.le, hLb, zero_add]
  have hex := twoExchange_price_of_unnormalized_corner_roots hr₁ hra haf₁ hf₁b hbc hcu huf₂ hf₂v
    hvr₂ hrc₂ hcz hzC hcr₃ hrc₃ hk hQlead hQdeg hQu hQv hQb hBQ
  have hwide : V.eval z ≤ Q.eval z / A.eval z := by
    rw [le_div_iff₀ hAz, hdiff z hz.le]
    linarith only [hnL z hz.le]
  have hzdiv := div_le_div_of_nonneg_right hwide
    (mul_nonneg (sub_nonneg.mpr (huv.trans hvz).le) (sub_nonneg.mpr hvz.le))
  have hHprice := cubicWidth_hermite_le_late_price hVdeg hV ha.le hab hbu (hbu.trans huv)
    (huv.trans hvz) hvz
  have hprice : (V.eval b - V.eval a - (b - a) * V.derivative.eval a) / (b - a) ^ 2 <
      V.eval b / ((u - b) * (v - b)) := by
    linarith only [hex, hzdiv, hHprice, mul_pos hQlead (sub_pos.mpr (hbu.trans (huv.trans hvz)))]
  let P := C Q.leadingCoeff⁻¹ * Q
  have he (t : ℝ) : P.eval t = Q.leadingCoeff⁻¹ * Q.eval t := by simp [P]
  have hPm : P.Monic := by
    change (C Q.leadingCoeff⁻¹ * Q).leadingCoeff = 1
    rw [leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hQlead.ne']
  have hPd : P.natDegree = 7 := (natDegree_C_mul (inv_ne_zero hQlead.ne')).trans hQdeg
  have hP₀ : 0 < P.eval 0 := by rw [he]; exact mul_pos (inv_pos.mpr hQlead) hQ₀
  have hnP (t : ℝ) (ht : 0 ≤ t) : 0 ≤ P.eval t := by rw [he]; exact mul_nonneg (inv_nonneg.mpr hQlead.le) (hnQ t ht)
  obtain ⟨H, hHm, hHd, hH₀, hHn, hPf⟩ := eightTail_two_contact_residual hPm hPd hP₀ hnP hu huv
    (by rw [he, hQu, mul_zero]) (by rw [he, hQv, mul_zero])
  have hQf (t : ℝ) : Q.eval t = Q.leadingCoeff * ((t - u) ^ 2 * (t - v) ^ 2 * H.eval t) := by
    have he' := congrArg (eval t) hPf
    simp only [he, eval_mul, eval_pow, eval_sub, eval_C, eval_X, mul_pow] at he'
    rw [← he', ← mul_assoc, mul_inv_cancel₀ hQlead.ne', one_mul]
  have hHa : 0 < H.eval a := by
    rw [hQf a, ← mul_assoc] at hQa
    exact pos_of_mul_pos_right hQa (mul_nonneg hQlead.le (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  exact ⟨H, hHm, hHd, hQf, balanced_residual_strictMonoOn ha hab hbc hcu huv hvc (hcz.trans hzC)
    hQlead hHm hHd hH₀ hHn hHa hQf hdiff hnL hLa hLb (cubicWidth_derivative_nonneg hVdeg hV ha.le) hprice⟩

end

end SPR.N7
