import SPR.N7.LastWordEvenMovingGate
import SPR.N7.LastWordEvenCornerSigns

/-!
# The actual even corners give the late moving-point inequality

The true lower quadratic and upper cubic share their point values
at the three poles of the reference axis. Keeping their original
scales yields the contact inequality for the same box and rows.
-/

namespace SPR.N7

open Polynomial

/-- Polynomial evaluation on the nonnegative axis is monotone
when every ordinary coefficient is nonnegative. -/
theorem lastWord_width_eval_mono {W : ℝ[X]} (hW : ∀ i, 0 ≤ W.coeff i)
    {s a : ℝ} (hs : 0 ≤ s) (hsa : s ≤ a) : W.eval s ≤ W.eval a := by
  simp only [eval_eq_sum_range]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hsa _) (hW i)

/-- A positive upper factor over the two lower factors selects the
positive square-root reading at that same reference pole. -/
theorem lastWordEven_pole_distance {P D B W G : ℝ[X]} {γ ρ t : ℝ}
    (hγ : 0 < γ) (hPt : 0 < P.eval t) (hDt : 0 < D.eval t) (hBt : B.eval t = 0)
    (hSpec : C γ * P ^ 2 - D ^ 2 * G = C ρ * B * W) :
    P.eval t = D.eval t * √(G.eval t / γ) := by
  have h := congrArg (eval t) hSpec
  simp only [eval_sub, eval_mul, eval_pow, eval_C, hBt, mul_zero, zero_mul] at h
  have hsq : (P.eval t / D.eval t) ^ 2 = G.eval t / γ := by
    field_simp [hDt.ne', hγ.ne']
    linear_combination h
  have hs := Real.sqrt_sq (div_nonneg hPt.le hDt.le)
  rw [hsq] at hs
  rw [hs]
  field_simp [hDt.ne']

/-- The scalar gate is exactly the interpolation cost divided by the
positive affine distance. The denominator uses the same reference poles. -/
theorem lastWordEven_threshold_gate {x y z t d L j : ℝ}
    (hxd : x < d) (hyd : y < d) (htd : t < d) (hdz : d < z)
    (hL : 0 < L) (ht : (d - y) * (j * (d - x) * (z - d) / L) ≤ d - t) :
    j ≤ (d - t) * ((z - d) / (z - t) *
      ((L + j * (d - x) * (d - y)) / ((d - x) * (d - y) * (z - d)))) := by
  have hdx := sub_pos.mpr hxd
  have hdy := sub_pos.mpr hyd
  have hzd := sub_pos.mpr hdz
  have hzt := sub_pos.mpr (htd.trans hdz)
  rw [← mul_div_assoc] at ht
  have h := (div_le_iff₀ hL).mp ht
  have he : (d - t) * ((z - d) / (z - t) *
      ((L + j * (d - x) * (d - y)) / ((d - x) * (d - y) * (z - d)))) =
      ((d - t) * (L + j * (d - x) * (d - y))) / ((z - t) * ((d - x) * (d - y))) := by
    field_simp [hdx.ne', hdy.ne', hzd.ne', hzt.ne'] <;> ring
  rw [he]
  apply (le_div_iff₀ (mul_pos hzt (mul_pos hdx hdy))).mpr
  linear_combination h

/-- In the true even spectrum the interpolation cost puts the lower
corner's middle even root, and hence the upper contact, past the trial. -/
theorem lastWordEven_actual_moving_gate {v : Fin 7 → ℝ} {W G : ℝ[X]}
    {x y z γ ρ : ℝ} (A : LastWordEvenCornerSigns W v)
    (hv : StrictMono v) (hv₀ : 0 < v 0)
    (hx : x < v 0) (hay : v 1 < y) (hyd : y < v 4)
    (hez : v 5 < z) (hzf : z < v 6)
    (hγ : 0 < γ) (hρ : 0 < ρ)
    (hWd : W.natDegree ≤ 3) (hWc : ∀ i, 0 ≤ W.coeff i)
    (hW : ∀ t > 0, 0 < W.eval t)
    (hSpec :
      let P := lastWordEvenUpperCubic (v 0) (v 1) (v 6)
      let D := (X - C (v 4)) * (X - C (v 5))
      C γ * P ^ 2 - D ^ 2 * G = C ρ * sourceTriple x y z * W) :
    let S (t : ℝ) := √(G.eval t / γ)
    let d := v 4
    let L := S x + ((S y - S x) / (y - x)) * (d - x)
    let j := ((S z - S y) / (z - y) - (S y - S x) / (y - x)) / (z - x)
    0 < L → ∀ t ∈ Set.Ioo y d,
      (d - y) * (j * (d - x) * (z - d) / L) ≤ d - t → t < v 3 := by
  let s := v 0
  let a := v 1
  let d := v 4
  let e := v 5
  let f := v 6
  let P := lastWordEvenUpperCubic s a f
  let D : ℝ[X] := (X - C d) * (X - C e)
  let B := sourceTriple x y z
  let S (t : ℝ) := √(G.eval t / γ)
  let L := S x + ((S y - S x) / (y - x)) * (d - x)
  let j := ((S z - S y) / (z - y) - (S y - S x) / (y - x)) / (z - x)
  let J := lastWordEvenDistanceQuadratic x y z (S x) (S y) (S z)
  have hsa : s < a := hv (by decide)
  have hde : d < e := hv (by decide)
  have hef : e < f := hv (by decide)
  have hxy := (hx.trans hsa).trans hay
  have hyz := (hyd.trans hde).trans hez
  have hdz := hde.trans hez
  have hPeval (t : ℝ) : P.eval t = (t - s) * (t - a) * (f - t) := by
    simp [P, lastWordEvenUpperCubic]
  have hDeval (t : ℝ) : D.eval t = (t - d) * (t - e) := by simp [D]
  have hEval {t : ℝ} (hPt : 0 < (t - s) * (t - a) * (f - t))
      (hDt : 0 < (t - d) * (t - e)) (hBt : B.eval t = 0) :
      (t - s) * (t - a) * (f - t) = (t - d) * (t - e) * S t := by
    rw [← hPeval, ← hDeval]
    exact lastWordEven_pole_distance hγ (by rwa [hPeval]) (by rwa [hDeval]) hBt hSpec
  have hPx : (x - s) * (x - a) * (f - x) = (x - d) * (x - e) * S x := by
    have hxa := hx.trans hsa
    have hxd := hxa.trans (hay.trans hyd)
    exact hEval (mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hx) (sub_neg.mpr hxa))
      (sub_pos.mpr (hxd.trans (hde.trans hef))))
      (mul_pos_of_neg_of_neg (sub_neg.mpr hxd) (sub_neg.mpr (hxd.trans hde)))
      (by simp [B, sourceTriple_eval])
  have hPy : (y - s) * (y - a) * (f - y) = (y - d) * (y - e) * S y :=
    hEval (mul_pos (mul_pos (sub_pos.mpr (hsa.trans hay)) (sub_pos.mpr hay))
      (sub_pos.mpr (hyz.trans hzf)))
      (mul_pos_of_neg_of_neg (sub_neg.mpr hyd) (sub_neg.mpr (hyd.trans hde)))
      (by simp [B, sourceTriple_eval])
  have hPz : (z - s) * (z - a) * (f - z) = (z - d) * (z - e) * S z :=
    hEval (mul_pos (mul_pos (sub_pos.mpr (hsa.trans (hay.trans hyz)))
      (sub_pos.mpr (hay.trans hyz))) (sub_pos.mpr hzf))
      (mul_pos (sub_pos.mpr hdz) (sub_pos.mpr hez)) (by simp [B, sourceTriple_eval])
  obtain ⟨Q, hQ, hQ₁, hShape⟩ := lastWordEven_distance_decomposition hxy hyz hPx hPy hPz
  have hWt := lastWordEven_width_residual_identity (ρ := ρ) hρ.ne' hShape hSpec
  have hPne {t : ℝ} (hat : a < t) (htf : t < f) : P.eval t ≠ 0 := by
    rw [hPeval]
    exact (mul_pos (mul_pos (sub_pos.mpr (hsa.trans hat)) (sub_pos.mpr hat)) (sub_pos.mpr htf)).ne'
  have hBval (t : ℝ) : B.eval t = (t - x) * (t - y) * (z - t) := by
    simp only [B, sourceTriple_eval]
    ring
  have hBne {t : ℝ} (hyt : y < t) (htz : t < z) : B.eval t ≠ 0 := by
    rw [hBval]
    exact (mul_pos (mul_pos (sub_pos.mpr (hxy.trans hyt)) (sub_pos.mpr hyt)) (sub_pos.mpr htz)).ne'
  obtain ⟨_, _, hSec, hSlope⟩ := lastWordEven_width_late_values hQ
    (hPne (hay.trans hyd) (hde.trans hef)) (hPne (hay.trans (hyd.trans hde)) hef)
    (hBne hyd hdz) (hBne (hyd.trans hde) hez) hWt
  have hQ₁' : Q.coeff 1 = j := hQ₁
  have hJeval : J.eval d = L + j * (d - x) * (d - y) := by
    simp [J, L, j, lastWordEvenDistanceQuadratic, lastWordEvenDistanceLinear, mul_assoc]
  have hR (t : ℝ) : W.eval t / P.eval t = lastWordEvenRatio W s a f t := by
    rw [hPeval, lastWordEvenRatio]
  rw [hR e, hR d, hQ₁'] at hSec
  rw [hQ₁', hJeval, hBval d] at hSlope
  have hSlope' : lastWordEvenRatioSlope W P d = γ / ρ * j + (d - e) *
      (γ / ρ * ((L + j * (d - x) * (d - y)) / ((d - x) * (d - y) * (z - d)))) := by
    rw [hSlope]
    ring
  change 0 < L → ∀ t ∈ Set.Ioo y d, (d - y) * (j * (d - x) * (z - d) / L) ≤ d - t → t < v 3
  intro hL t ht hGate
  have hmv := lastWordEven_width_moving_compare hsa (hay.trans ht.1) ht.2 hde hdz hzf hef
    (div_pos hγ hρ) hWd (hW s hv₀) (lastWord_width_eval_mono hWc hv₀.le hsa.le)
    (hW f (hv₀.trans (hsa.trans (hay.trans (hyz.trans hzf))))) hSec hSlope'
    (lastWordEven_threshold_gate (hxy.trans hyd) hyd ht.2 hdz hL hGate)
  exact lastWordEven_middle_after_trial hsa (hay.trans ht.1) ht.2 hde hef
    A.upper_degree A.width_readout A.early_pos A.next_neg.le
    (fun hc ↦ (A.middle_pos t ⟨hc, ht.2.le⟩).le) A.lower_late_neg A.final_pos hmv

end SPR.N7
