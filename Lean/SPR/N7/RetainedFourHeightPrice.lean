import SPR.N7.EndFourHeightFromSpectra

/-!
# The four-height price with the original exterior roots

The middle source root can move to the later early contact in the
signed secant price. The actual first and last roots are retained
so that this price and the tail budget refer to the same roots.
-/

namespace SPR.N7

open Polynomial

/-- The price of the late residual at a reference pole with the last
source root retained in the denominator. -/
noncomputable def retainedGrowthPrice (l m c d s : ℝ) (H : ℝ[X]) (t : ℝ) : ℝ :=
  ((t - c) ^ 2 * (d - t) * H.eval t) / ((t - l) * (t - m) * (s - t))

/-- With fixed first and last source roots, the strict signed secant
price survives replacing the middle source root by the later
early contact. The late residual remains unchanged. -/
theorem growth_retained_price {B F Q H : ℝ[X]} {u l j m v c s d f α : ℝ}
    (hu : 0 < u) (hul : u < l) (hlj : l < j) (hjm : j < m) (hmv : m < v)
    (hvc : v < c) (hcs : c < s) (hsd : s < d) (hf : 0 < f) (hα : 0 < α)
    (hB : B.natDegree ≤ 3) (hBu : B.eval u < 0) (hBl : 0 < B.eval l) (hBd : 0 < B.eval d)
    (hF : F = C α * sourceTriple f j s) (hQu : 0 < Q.eval u)
    (hQ : Q = ((X - C c) * (X - C d)) ^ 2 * H)
    (hQeval : ∀ t ∈ ({0, u, v} : Set ℝ), Q.eval t = B.eval t * F.eval t)
    (hH : ∀ t ≥ 0, 0 ≤ H.eval t) :
    let Z := retainedGrowthPrice l m c d s H
    f < u ∧ Z 0 / (u * v * f) + Z u / (u * (v - u) * (u - f)) -
      Z v / (v * (v - u) * (v - f)) < 0 := by
  let Z := retainedGrowthPrice l m c d s H
  let D (t : ℝ) := (m - t) / (j - t)
  have hlm := hlj.trans hjm
  have hlv := hlm.trans hmv
  have huv := hul.trans hlv
  have hv := hu.trans huv
  have hvs := hvc.trans hcs
  have hvd := hvs.trans hsd
  have huj := hul.trans hlj
  have hjv := hjm.trans hmv
  have hl := hu.trans hul
  have hm := hl.trans hlm
  have hj := hl.trans hlj
  have hs := hv.trans hvs
  have hd := hv.trans hvd
  have hFu : F.eval u < 0 := by
    have h := hQu
    rw [hQeval u (by simp)] at h
    by_contra! hn
    exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg hBu.le hn)
  have hfu : f < u := by
    by_contra! hfu
    rw [hF, eval_mul, eval_C, sourceTriple_eval] at hFu
    exact hFu.not_ge (mul_nonneg hα.le
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hfu) (sub_nonneg.mpr huj.le))
        (sub_nonneg.mpr (huv.trans hvs).le)))
  have hnonneg {t : ℝ} (ht : 0 ≤ t) (htl : t < l) : 0 ≤ Z t :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (htl.trans (hlv.trans hvd)).le)) (hH t ht))
      (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr htl.le)
        (sub_nonpos.mpr (htl.trans hlm).le)) (sub_nonneg.mpr (htl.trans (hlv.trans hvs)).le))
  have hp₀ : 0 ≤ Z 0 / (u * v * f) :=
    div_nonneg (hnonneg le_rfl hl) (mul_nonneg (mul_nonneg hu.le hv.le) hf.le)
  have hp₁ : 0 ≤ Z u / (u * (v - u) * (u - f)) :=
    div_nonneg (hnonneg hu.le hul)
      (mul_nonneg (mul_nonneg hu.le (sub_nonneg.mpr huv.le)) (sub_nonneg.mpr hfu.le))
  have hterm {t q : ℝ} (ht : t ∈ ({0, u, v} : Set ℝ)) (hq : q ≠ 0)
      (hf' : f - t ≠ 0) (hl' : l - t ≠ 0) (hm' : m - t ≠ 0)
      (hj' : j - t ≠ 0) (hd' : d - t ≠ 0) (hs' : s - t ≠ 0) :
      α * B.eval t / (q * (l - t) * (d - t)) = D t * (Z t / (q * (f - t))) := by
    have he := hQeval t ht
    rw [hQ, hF, eval_mul, eval_pow, eval_mul, eval_sub, eval_sub, eval_X, eval_C,
      eval_C, eval_mul, eval_C, sourceTriple_eval] at he
    unfold D Z retainedGrowthPrice
    have hl'' : t - l ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hl').symm
    have hm'' : t - m ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hm').symm
    field_simp [hq, hf', hl', hm', hj', hd', hs', hl'', hm'']
    linear_combination - (m - t) * (l - t) * he
  have hq₀ := (mul_pos hu hv).ne'
  have hq₁ := (mul_pos hu (sub_pos.mpr huv)).ne'
  have hq₂ := (mul_pos hv (sub_pos.mpr huv)).ne'
  have h₀ := hterm (t := 0) (by simp) hq₀ (by simpa using hf.ne')
    (by simpa using hl.ne') (by simpa using hm.ne') (by simpa using hj.ne')
    (by simpa using hd.ne') (by simpa using hs.ne')
  simp only [sub_zero] at h₀
  have h₁ := hterm (t := u) (by simp) hq₁ (sub_ne_zero.mpr hfu.ne)
    (sub_ne_zero.mpr hul.ne.symm) (sub_ne_zero.mpr (hul.trans hlm).ne.symm)
    (sub_ne_zero.mpr huj.ne.symm) (sub_ne_zero.mpr (huv.trans hvd).ne.symm)
    (sub_ne_zero.mpr (huv.trans hvs).ne.symm)
  have h₂ := hterm (t := v) (by simp) hq₂ (sub_ne_zero.mpr (hfu.trans huv).ne)
    (sub_ne_zero.mpr hlv.ne) (sub_ne_zero.mpr hmv.ne) (sub_ne_zero.mpr hjv.ne)
    (sub_ne_zero.mpr hvd.ne.symm) (sub_ne_zero.mpr hvs.ne.symm)
  rw [← neg_sub u f, mul_neg, div_neg, mul_neg] at h₁
  rw [← neg_sub v f, mul_neg, div_neg, mul_neg] at h₂
  have hsec := fourHeight_secant_pole_sum hB hu hul hlv hvd hBl hBd
  have hsum := mul_neg_of_pos_of_neg hα hsec
  rw [mul_add, mul_sub, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, h₀, h₁, h₂] at hsum
  have hDv : 0 < D v := div_pos_of_neg_of_neg (sub_neg.mpr hmv) (sub_neg.mpr hjv)
  have hDv₁ : D v < 1 := by
    apply (div_lt_iff_of_neg (sub_neg.mpr hjv)).mpr
    linarith only [hjm]
  have hD₀ : 1 < D 0 := by
    apply (lt_div_iff₀ (sub_pos.mpr hj)).mpr
    linarith only [hjm]
  have hDu : 1 < D u := by
    apply (lt_div_iff₀ (sub_pos.mpr huj)).mpr
    linarith only [hjm]
  exact ⟨hfu, undiscount_three_term_price hp₀ hp₁ hDv (hDv₁.trans hD₀).le
    (hDv₁.trans hDu).le (by linarith only [hsum])⟩

end SPR.N7
