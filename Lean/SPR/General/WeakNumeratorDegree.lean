import SPR.General.WeakRatio
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Degree of a nonzero weak positive-real numerator

An equal-degree quotient has its leading-coefficient limit on each
nonzero ray. In the open right half-plane a negative leading numerator
coefficient is ruled out by the positive ray. A degree deficit of at
least two is ruled out by a ray whose inverse deficit power has
strictly negative real part.
-/

namespace SPR.General

open Polynomial Complex Filter Bornology Set
open scoped Topology

noncomputable section

private theorem scaled_ratio_tendsto_ray {n : ℕ} {a b : ℝ[X]} (ha : a.Monic)
    (hd : a.natDegree = n) (hb : b.natDegree ≤ n) {z : ℂ} (hz : z ≠ 0) :
    let d := n-b.natDegree
    Tendsto (fun r : ℝ ↦ (r : ℂ)^d * (Segment.value b ((r : ℂ)*z) /
      Segment.value a ((r : ℂ)*z))) atTop (𝓝 ((b.leadingCoeff : ℂ)/z^d)) := by
  let d := n-b.natDegree
  let p := X^d*b
  have hdn : d+b.natDegree = n := Nat.sub_add_cancel hb
  have hp : p.natDegree ≤ n :=
    natDegree_mul_le.trans (by simp [hdn])
  have hc : p.coeff n = b.leadingCoeff := by
    dsimp only [p]
    rw [← hdn, Nat.add_comm d b.natDegree, coeff_X_pow_mul, coeff_natDegree]
  have hr : Tendsto (fun r : ℝ ↦ (r : ℂ)*z) atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact tendsto_abs_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr hz)
  have h := ((ratio_tendsto_cobounded ha hd hp).comp hr).div_const (z^d)
  rw [hc] at h
  refine h.congr' (Filter.Eventually.of_forall fun r ↦ ?_)
  simp only [Function.comp_apply, p, Segment.value, eval₂_mul, eval₂_pow, eval₂_X, mul_pow]
  field_simp [pow_ne_zero d hz]
  dsimp only [d]
  ring

private theorem weak_scaled_limit_re_nonneg {n : ℕ} {a b : ℝ[X]} (ha : a.Monic)
    (hd : a.natDegree = n) (hs : IsHurwitz a) (hb : b.natDegree ≤ n) (hb₀ : b ≠ 0)
    (hw : ∀ w : ℝ, 0 ≤ ratioRe a b w) {z : ℂ} (hz : 0 < z.re) :
    0 ≤ ((b.leadingCoeff : ℂ)/z^(n-b.natDegree)).re := by
  have hzne : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hlim := continuous_re.continuousAt.tendsto.comp (scaled_ratio_tendsto_ray ha hd hb hzne)
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hre : 0 < ((r : ℂ)*z).re := by
    rw [Complex.re_ofReal_mul]
    exact mul_pos hr hz
  have hpos := weak_ratio_interior ha hd hs hb hb₀ hw hre
  change 0 ≤ ((r : ℂ)^(n-b.natDegree) *
    (Segment.value b ((r : ℂ)*z)/Segment.value a ((r : ℂ)*z))).re
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  exact mul_nonneg (pow_nonneg hr.le _) hpos.le

/-- A first-quadrant ray whose next power is negative real. -/
theorem exists_right_ray_pow_neg_one {d : ℕ} (hd₂ : 2 ≤ d) :
    ∃ z : ℂ, 0 < z.re ∧ 0 < z.im ∧ z^(d+1) = -1 := by
  let θ : ℝ := Real.pi/(d+1)
  let z := Complex.exp ((θ : ℂ)*I)
  have hdd : (2 : ℝ) < (d : ℝ)+1 := by exact_mod_cast (show 2 < d+1 by omega)
  have hdpos : (0 : ℝ) < (d : ℝ)+1 := by positivity
  have hθ₀ : 0 < θ := div_pos Real.pi_pos hdpos
  have hθ₁ : θ < Real.pi/2 := div_lt_div_of_pos_left Real.pi_pos (by norm_num) hdd
  have hz : 0 < z.re := by
    dsimp [z]
    rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos,hθ₀],hθ₁⟩
  have hzi : 0 < z.im := by
    dsimp [z]
    rw [Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith only [hθ₁, Real.pi_pos])
  have hpow : z^(d+1) = -1 := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    have harg : ((d+1 : ℕ) : ℂ)*((θ : ℂ)*I) = (Real.pi : ℂ)*I := by
      have ht : ((d+1 : ℕ) : ℝ)*θ = Real.pi := by
        push_cast
        exact mul_div_cancel₀ _ hdpos.ne'
      push_cast at ht ⊢
      rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_mul, ht]
    rw [harg,Complex.exp_pi_mul_I]
  exact ⟨z,hz,hzi,hpow⟩

/-- Weak positive-real numerators have positive leading coefficient and can
fall short of the denominator order by at most one. -/
theorem weak_numerator_degree {n : ℕ} {a b : ℝ[X]} (ha : a.Monic)
    (hd : a.natDegree = n) (hs : IsHurwitz a) (hb : b.natDegree ≤ n)
    (hb₀ : b ≠ 0) (hw : ∀ w : ℝ, 0 ≤ ratioRe a b w) :
    0 < b.leadingCoeff ∧ n ≤ b.natDegree + 1 := by
  have hn := weak_scaled_limit_re_nonneg ha hd hs hb hb₀ hw
    (z := 1) (by simp : 0 < (1 : ℂ).re)
  have hs' : 0 < b.leadingCoeff :=
    (by simpa using hn : 0 ≤ b.leadingCoeff).lt_of_ne
      (leadingCoeff_ne_zero.mpr hb₀).symm
  refine ⟨hs', ?_⟩
  by_contra! h
  let d := n-b.natDegree
  have hd₂ : 2 ≤ d := by dsimp [d]; omega
  obtain ⟨z,hz,_,hpow⟩ := exists_right_ray_pow_neg_one hd₂
  have hnz := weak_scaled_limit_re_nonneg ha hd hs hb hb₀ hw hz
  change 0 ≤ ((b.leadingCoeff : ℂ)/z^d).re at hnz
  have hzn : z ≠ 0 := fun h ↦ by simp [h] at hz
  have he : (b.leadingCoeff : ℂ)/z^d = -(b.leadingCoeff : ℂ)*z := by
    apply (div_eq_iff (pow_ne_zero _ hzn)).2
    rw [mul_assoc, mul_comm z (z^d), ← pow_succ, hpow, mul_neg_one, neg_neg]
  rw [he, ← Complex.ofReal_neg, Complex.re_ofReal_mul] at hnz
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hs') hz).not_ge hnz

end

end SPR.General
