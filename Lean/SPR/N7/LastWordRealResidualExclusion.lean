import SPR.N7.LastWordSquarePositiveFactor
import SPR.N7.LastWordSquareUnitFactor
import SPR.N7.LastWordDividedDifference

/-!
# A real residual root cannot survive either ordinary width face

The two divided differences come from the same five true
lower-odd rows. The real residual root is forced between
the last two poles. The two real cubic factors then contradict
the physical zero constant or zero quadratic coefficient.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

/-- The normalized real-square spectrum with all five actual
contact locations and its two exact lower-source prices. -/
theorem lastWord_real_residual_excluded {p q w a b c d e r k : ℝ} {W : ℝ[X]}
    (hp : 0 < p) (hpa : p < a) (hab : a < b) (hbq : b < q) (hqc : q < c)
    (hcd : c < d) (hdw : d < w) (hwe : w < e)
    (hr : 0 < r) (hrp : r ≠ p) (hrq : r ≠ q) (hrw : r ≠ w)
    (hk : 1 ≤ k) (hW : ∀ t > 0, 0 < W.eval t) (hWn : ∀ i, 0 ≤ W.coeff i)
    (hzero : W.coeff 0 = 0 ∨ W.coeff 2 = 0)
    (hS : ((X - C a) * (X - C b) * (X - C e)) ^ 2 -
      (C k * ((X - C c) * (X - C d) * (X - C r))) ^ 2 =
        sourceTriple p q w * W)
    (hfirst : 0 < lastWordDD p q w (fun t ↦ (t - a) * |t - r| / t))
    (hsecond : 0 < lastWordDD p q w (fun t ↦ (e - t) * |t - r| / t)) : False := by
  let P : ℝ[X] := (X - C a) * (X - C b) * (X - C e)
  let R : ℝ[X] := (X - C c) * (X - C d) * (X - C r)
  let B := sourceTriple p q w
  have hPk : P.Monic := ((monic_X_sub_C a).mul (monic_X_sub_C b)).mul (monic_X_sub_C e)
  have hRk : R.Monic := ((monic_X_sub_C c).mul (monic_X_sub_C d)).mul (monic_X_sub_C r)
  have hPd : P.natDegree = 3 := by
    unfold P
    rw [((monic_X_sub_C a).mul (monic_X_sub_C b)).natDegree_mul (monic_X_sub_C e),
      (monic_X_sub_C a).natDegree_mul (monic_X_sub_C b)]
    simp
  have hRd : R.natDegree = 3 := by
    unfold R
    rw [((monic_X_sub_C c).mul (monic_X_sub_C d)).natDegree_mul (monic_X_sub_C r),
      (monic_X_sub_C c).natDegree_mul (monic_X_sub_C d)]
    simp
  have hB : B = -((X - C p) * (X - C q) * (X - C w)) := by
    unfold B sourceTriple
    ring
  have hspec (t : ℝ) :
      P.eval t ^ 2 - (k * R.eval t) ^ 2 = (p - t) * (q - t) * (w - t) * W.eval t := by
    have h := congrArg (eval t) hS
    simpa only [P, R, eval_mul, eval_C, eval_pow, eval_sub, eval_X, sourceTriple_eval] using h
  have hRr : R.eval r = 0 := by simp [R]
  have hrr := hspec r
  rw [hRr, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at hrr
  have hpq := hpa.trans (hab.trans hbq)
  have hqw := hqc.trans (hcd.trans hdw)
  have hloc := lastWord_realRoot_interval hpq hqw (hW r hr) hrp hrq hrw hrr
  rcases hloc with hbefore | ⟨hl, hu⟩
  · exact (lastWordDD_early_root hr hbefore hpq hqw hwe).not_gt hsecond
  have hfee := lastWordDD_late_root hp hpq hl hu hfirst
  have hk₀ := zero_lt_one.trans_le hk
  have hPa : P.eval a = 0 := by simp [P]
  have hPneg (t : ℝ) (htu : t < a ∨ b < t ∧ t < e) : P.eval t < 0 := by
    simp only [P, eval_mul, eval_sub, eval_C, eval_X]
    rcases htu with h | ⟨hb, he⟩
    · exact mul_neg_of_pos_of_neg
        (mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (h.trans hab)))
        (sub_neg.mpr (h.trans (hab.trans (hbq.trans (hqw.trans hwe)))))
    · exact mul_neg_of_pos_of_neg
        (mul_pos (sub_pos.mpr (hab.trans hb)) (sub_pos.mpr hb)) (sub_neg.mpr he)
  have hPp := hPneg p (Or.inl hpa)
  have hPq := hPneg q (Or.inr ⟨hbq, hqw.trans hwe⟩)
  have hPw := hPneg w (Or.inr ⟨hbq.trans hqw, hwe⟩)
  have hP₀ := hPneg 0 (Or.inl (hp.trans hpa))
  have hRneg (t : ℝ) (ht : t ≤ q) : R.eval t < 0 := by
    simp only [R, eval_mul, eval_sub, eval_C, eval_X]
    exact mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (sub_neg.mpr (ht.trans_lt hqc))
        (sub_neg.mpr (ht.trans_lt (hqc.trans hcd)))) (sub_neg.mpr (ht.trans_lt hl))
  have hRp := hRneg p hpq.le
  have hRq := hRneg q le_rfl
  have hR₀ := hRneg 0 (hp.trans hpq).le
  have hRw : 0 < R.eval w := by
    simp only [R, eval_mul, eval_sub, eval_C, eval_X]
    exact mul_pos (mul_pos (sub_pos.mpr (hcd.trans hdw)) (sub_pos.mpr hdw)) (sub_pos.mpr hu)
  have hsign (t : ℝ) (hz : (p - t) * (q - t) * (w - t) = 0) :
      P.eval t ^ 2 = (k * R.eval t) ^ 2 := by
    have hh := hspec t
    rwa [hz, zero_mul, sub_eq_zero] at hh
  have hread {t : ℝ} (hs : P.eval t ^ 2 = (k * R.eval t) ^ 2)
      (hp : P.eval t < 0) (hr : R.eval t < 0) : P.eval t = k * R.eval t := by
    have he := (sq_eq_sq₀ (neg_nonneg.mpr hp.le)
      (neg_nonneg.mpr (mul_neg_of_pos_of_neg hk₀ hr).le)).mp (by simpa only [neg_sq] using hs)
    linarith only [he]
  have hreadp := hread (hsign p (by simp)) hPp hRp
  have hreadq := hread (hsign q (by simp)) hPq hRq
  have hreadw : P.eval w = -(k * R.eval w) := by
    have he := (sq_eq_sq₀ (neg_nonneg.mpr hPw.le) (mul_nonneg hk₀.le hRw.le)).mp
      (by simpa only [neg_sq] using hsign w (by simp))
    linarith only [he]
  change P ^ 2 - (C k * R) ^ 2 = B * W at hS
  rcases eq_or_lt_of_le hk with he | hgt
  · rw [← he, map_one, one_mul] at hS
    rw [← he, one_mul] at hreadp hreadq hreadw
    exact lastWord_square_unit_width_impossible hp hpq hqw hPk hRk hPd hRd hreadp hreadq
      hreadw hPw.ne hP₀ hR₀ hB hS hW hzero
  · exact lastWord_square_positive_width_impossible hp hpa (hab.trans hbq) hl hu hgt
      hPk hRk hPd hRd hreadp hreadq hreadw hPa hRr hP₀ hR₀ hB hS hW hWn hzero hfee

end SPR.N7
