import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A chart based at two reference roots

The chart sends the first reference root to zero and the second to
infinity. Its difference formula applies also to a nonreal root of
a residual factor. The real formulas locate the reflected test point.
-/

namespace SPR.N7

/-- Projective coordinate with zero `u` and pole `v`. -/
def rootChart {F : Type*} [Field F] (u v x : F) : F := (x - u) / (x - v)

/-- Subtracting one from the chart coordinate isolates the common pole. -/
theorem rootChart_sub_one {F : Type*} [Field F] {u v x : F} (hx : x ≠ v) :
    rootChart u v x - 1 = (v - u) / (x - v) := by
  unfold rootChart
  field_simp [sub_ne_zero.mpr hx] <;> ring

/-- Each linear factor divided by its value at the pole becomes the
corresponding chart factor divided by the chart coordinate minus one. -/
theorem rootChart_linear_factor {F : Type*} [Field F] {u v x y : F}
    (huv : u ≠ v) (hx : x ≠ v) (hy : y ≠ v) :
    (rootChart u v x - rootChart u v y) / (rootChart u v x - 1) = (x - y) / (v - y) := by
  rw [rootChart_sub_one hx]
  unfold rootChart
  field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hy, sub_ne_zero.mpr hy.symm,
    sub_ne_zero.mpr huv.symm] <;> ring

private theorem rootChart_ofReal (u v x : ℝ) :
    (↑(rootChart u v x) : ℂ) = rootChart (u : ℂ) (v : ℂ) (x : ℂ) := by
  simp only [rootChart, Complex.ofReal_div, Complex.ofReal_sub]

/-- The squared modulus of a complex residual factor transforms by the
same squared denominator as a real quadratic factor. -/
theorem rootChart_norm_linear_factor {u v x : ℝ} {y : ℂ}
    (huv : u ≠ v) (hx : x ≠ v) (hy : y ≠ (v : ℂ)) :
    (‖(x : ℂ) - y‖ / ‖(v : ℂ) - y‖) ^ 2 =
      ‖(↑(rootChart u v x) : ℂ) - rootChart (u : ℂ) (v : ℂ) y‖ ^ 2 /
        (rootChart u v x - 1) ^ 2 := by
  have huv' : (u : ℂ) ≠ (v : ℂ) := Complex.ofReal_injective.ne huv
  have hx' : (x : ℂ) ≠ (v : ℂ) := Complex.ofReal_injective.ne hx
  have e := congrArg (fun a : ℂ ↦ ‖a‖) (rootChart_linear_factor huv' hx' hy)
  simp only [Complex.norm_div, ← rootChart_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at e
  rw [← e, div_pow, sq_abs]

/-- Above the pole the coordinates lie above one and strictly decrease. -/
theorem rootChart_tail {u v τ z : ℝ} (huv : u < v) (hvτ : v < τ) (hτz : τ < z) :
    1 < rootChart u v z ∧ rootChart u v z < rootChart u v τ := by
  have hz : 0 < z - v := sub_pos.mpr (hvτ.trans hτz)
  have hτ : 0 < τ - v := sub_pos.mpr hvτ
  have hnum : 0 < v - u := sub_pos.mpr huv
  have hz' := rootChart_sub_one (u := u) (hvτ.trans hτz).ne'
  have hτ' := rootChart_sub_one (u := u) hvτ.ne'
  have hδ := div_pos hnum hz
  have hcmp : (v - u) / (z - v) < (v - u) / (τ - v) :=
    div_lt_div_of_pos_left hnum hτ (sub_lt_sub_right hτz v)
  constructor <;> linarith

/-- Below the pole, ordering the points reverses their chart coordinates. -/
theorem rootChart_lt_below {u v x y : ℝ} (huv : u < v) (hxy : x < y) (hyv : y < v) :
    rootChart u v y < rootChart u v x := by
  have hxv := hxy.trans hyv
  have hx := rootChart_sub_one (u := u) hxv.ne
  have hy := rootChart_sub_one (u := u) hyv.ne
  have hcmp : (v - u) / (y - v) < (v - u) / (x - v) := by
    have hd := div_lt_div_of_pos_left (sub_pos.mpr huv) (sub_pos.mpr hyv) (by linarith : v - y < v - x)
    rw [← neg_sub v y, ← neg_sub v x]
    simp only [div_neg]
    exact neg_lt_neg hd
  linarith only [hx, hy, hcmp]

/-- Before the first reference zero the chart coordinate lies between
zero and one. -/
theorem rootChart_before_zero {u v x : ℝ} (hxu : x < u) (huv : u < v) :
    0 < rootChart u v x ∧ rootChart u v x < 1 := by
  have hxv := hxu.trans huv
  refine ⟨div_pos_of_neg_of_neg (sub_neg.mpr hxu) (sub_neg.mpr hxv), ?_⟩
  have e := rootChart_sub_one (u := u) hxv.ne
  have h := div_neg_of_pos_of_neg (sub_pos.mpr huv) (sub_neg.mpr hxv)
  linarith only [e, h]

/-- Between the two reference zeros the chart coordinate is negative. -/
theorem rootChart_between {u v x : ℝ} (hux : u < x) (hxv : x < v) :
    rootChart u v x < 0 :=
  div_neg_of_pos_of_neg (sub_pos.mpr hux) (sub_neg.mpr hxv)

/-- At the chart zero, the ratio of a linear factor to its value at the
pole is the chart coordinate of its root. -/
theorem rootChart_at_zero_factor {F : Type*} [Field F] {u v y : F}
    (huv : u ≠ v) (hy : y ≠ v) : (u - y) / (v - y) = rootChart u v y := by
  have e := rootChart_linear_factor (x := u) huv huv hy
  have hu : rootChart u v u = 0 := by simp [rootChart]
  simpa only [hu, zero_sub, div_neg, div_one, neg_neg] using e.symm

/-- At the zero of the chart a conjugate-pair factor contributes the
squared modulus of the root's chart coordinate. -/
theorem rootChart_norm_at_zero_factor {u v : ℝ} {y : ℂ}
    (huv : u ≠ v) (hy : y ≠ (v : ℂ)) :
    (‖(u : ℂ) - y‖ / ‖(v : ℂ) - y‖) ^ 2 = ‖rootChart (u : ℂ) (v : ℂ) y‖ ^ 2 := by
  have hu : rootChart u v u = 0 := by simp [rootChart]
  have h := rootChart_norm_linear_factor huv huv hy
  norm_num [hu, norm_neg] at h
  exact h

/-- The negative chart coordinate `-X` with `X` above the coordinate
modulus at `p` has a preimage strictly between `p` and the pole. -/
theorem rootChart_early {u p v X : ℝ} (hup : u < p) (hpv : p < v)
    (hX : -rootChart u v p < X) :
    ∃ d : ℝ, p < d ∧ d < v ∧ rootChart u v d = -X := by
  have hP : -rootChart u v p = (p - u) / (v - p) := by
    rw [rootChart, ← neg_div, ← div_neg_eq_neg_div', neg_sub]
  have hden : 0 < v - p := sub_pos.mpr hpv
  have hX' : (p - u) / (v - p) < X := hP ▸ hX
  have hx : 0 < X := lt_trans (div_pos (sub_pos.mpr hup) hden) hX'
  let d := (u + X * v) / (1 + X)
  have hden' : 0 < 1 + X := by linarith
  have hd₁ : p < d := by
    apply (lt_div_iff₀ hden').mpr
    have h := (div_lt_iff₀ hden).mp hX'
    linarith only [h]
  have hd₂ : d < v := by
    apply (div_lt_iff₀ hden').mpr
    linarith only [hup, hpv]
  refine ⟨d, hd₁, hd₂, ?_⟩
  have hdm : d - v ≠ 0 := (sub_neg.mpr hd₂).ne
  unfold rootChart
  apply (div_eq_iff hdm).mpr
  unfold d
  field_simp [hden'.ne'] <;> ring

end SPR.N7
