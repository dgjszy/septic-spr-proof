import SPR.N7.EndProjectiveNormalizedPrice

/-!
# The normalized single-pole baseline of the four-contact source

A common transform moves the terminal contact to infinity.
The surviving contact is one, the actual width has value one
there, and the same strict baseline and residual signs survive.
-/

namespace SPR.N7

open Polynomial Set

/-- The normalized data needed by the quadratic-price argument
on the single-pole chart. -/
structure SinglePoleBaseline where
  u : ℝ
  l : ℝ
  m : ℝ
  v : ℝ
  u_pos : 0 < u
  u_l : u < l
  l_m : l < m
  m_v : m < v
  v_one : v < 1
  H : ℝ[X]
  I : ℝ[X]
  U : ℝ[X]
  H_degree : H.natDegree ≤ 2
  I_degree : I.natDegree ≤ 2
  U_degree : U.natDegree ≤ 3
  H_nonneg : ∀ t, 0 ≤ H.eval t
  I_nonneg : ∀ t ≥ 0, 0 ≤ I.eval t
  U_coeff_nonneg : ∀ i : ℕ, 0 ≤ U.coeff i
  U_top_pos : 0 < U.coeff 3
  U_at_one : U.eval 1 = 1
  spectrum :
    (1 - X) ^ 2 * H + X * ((X - C u) * (X - C v)) * U =
      ((X - C l) * (X - C m)) ^ 2 * I
  price_zero_pos : 0 < singlePoleRatio l m 1 0 * H.eval 0
  price_first_pos : 0 < singlePoleRatio l m 1 u * H.eval u
  strict_price :
    (v - u) * Real.sqrt (singlePoleRatio l m 1 0 * H.eval 0) +
      v * Real.sqrt (singlePoleRatio l m 1 u * H.eval u) <
        u * Real.sqrt (singlePoleRatio l m 1 v * H.eval v)

private theorem growthProjectiveQuadratic_degree_le (d : ℝ) (P : ℝ[X]) :
    (growthProjectiveQuadratic d P).natDegree ≤ 2 := by
  unfold growthProjectiveQuadratic growthScalePoly
  compute_degree

private theorem growthProjectiveWidth_degree_le (d : ℝ) (P : ℝ[X]) :
    (growthProjectiveWidth d P).natDegree ≤ 3 := by
  unfold growthProjectiveWidth growthScalePoly
  compute_degree

/-- The original growth spectra, ordinary width and strict first price
supply a normalized baseline on the same transformed chart. -/
theorem singlePoleBaseline_of_growth {u l m v c d : ℝ} {H I U : ℝ[X]}
    (hu : 0 < u) (hul : u < l) (hlm : l < m) (hmv : m < v) (hvc : v < c) (hc : c < d)
    (hH : H.natDegree ≤ 2) (hI : I.natDegree ≤ 2) (hU : U.natDegree ≤ 3)
    (hH₂ : 0 ≤ H.coeff 2) (hHn : ∀ t, 0 ≤ H.eval t) (hIn : ∀ t ≥ 0, 0 ≤ I.eval t)
    (hUn : ∀ i, 0 ≤ U.coeff i) (hUc : 0 < U.eval c) (hUd : 0 < U.eval d)
    (hS : ((X - C c) * (X - C d)) ^ 2 * H +
        X * ((X - C u) * (X - C v)) * U = ((X - C l) * (X - C m)) ^ 2 * I)
    (hz₀ : 0 < fourHeightRatio l m c d 0 * H.eval 0)
    (hz₁ : 0 < fourHeightRatio l m c d u * H.eval u)
    (hprice : let z (t : ℝ) := fourHeightRatio l m c d t * H.eval t
      (v - u) * Real.sqrt (z 0) + v * Real.sqrt (z u) < u * Real.sqrt (z v)) :
    let φ := growthToProjective d
    let b := φ c
    let a (t : ℝ) := 1 - t / d
    let H' := C (d ^ 2 * a c ^ 2) * growthProjectiveQuadratic d H
    let I' := C ((a l * a m) ^ 2) * growthProjectiveQuadratic d I
    let U' := C (a u * a v) * growthProjectiveWidth d U
    let k := (U'.eval b)⁻¹
    ∃ E : SinglePoleBaseline,
      E.u = φ u / b ∧ E.l = φ l / b ∧ E.m = φ m / b ∧ E.v = φ v / b ∧
      E.H = growthRescale b (k / b) H' ∧ E.I = growthRescale b (k * b) I' ∧
      E.U = growthRescale b k U' := by
  let φ := growthToProjective d
  let b := φ c
  let a (t : ℝ) := 1 - t / d
  let H' := C (d ^ 2 * a c ^ 2) * growthProjectiveQuadratic d H
  let I' := C ((a l * a m) ^ 2) * growthProjectiveQuadratic d I
  let U' := C (a u * a v) * growthProjectiveWidth d U
  let k := (U'.eval b)⁻¹
  let H'' := growthRescale b (k / b) H'
  let I'' := growthRescale b (k * b) I'
  let U'' := growthRescale b k U'
  have hl := hu.trans hul
  have hm := hl.trans hlm
  have hv := hm.trans hmv
  have hc₀ := hv.trans hvc
  have hd := hc₀.trans hc
  have hvd := hvc.trans hc
  have hmd := hmv.trans hvd
  have hld := hlm.trans hmd
  have hud := hul.trans hld
  have hb : 0 < b := div_pos (mul_pos hd hc₀) (sub_pos.mpr hc)
  have ha {t : ℝ} (ht : t < d) : 0 < a t := sub_pos.mpr ((div_lt_one hd).mpr ht)
  obtain ⟨hJ, hfrom⟩ := growthProjective_inverse hd hc
  have hJpos : 0 < growthProjectiveScale d b := by
    rw [show growthProjectiveScale d b = _ from hJ]
    exact div_pos hd (sub_pos.mpr hc)
  have hU' : 0 < U'.eval b := by
    change 0 < (C (a u * a v) * growthProjectiveWidth d U).eval b
    rw [eval_mul, eval_C, growthProjectiveWidth_eval hU hJpos.ne',
      show growthFromProjective d b = c from hfrom]
    exact mul_pos (mul_pos (ha hud) (ha hvd)) (mul_pos (pow_pos hJpos _) hUc)
  have hk : 0 < k := inv_pos.mpr hU'
  have hUtop : 0 < U'.coeff 3 := by
    change 0 < (C (a u * a v) * growthProjectiveWidth d U).coeff 3
    rw [coeff_C_mul, growthProjectiveWidth_coeff_three hU hd]
    exact mul_pos (mul_pos (ha hud) (ha hvd)) (div_pos hUd (pow_pos hd _))
  have hH'd : H'.natDegree ≤ 2 :=
    (natDegree_C_mul_le _ _).trans (growthProjectiveQuadratic_degree_le d H)
  have hI'd : I'.natDegree ≤ 2 :=
    (natDegree_C_mul_le _ _).trans (growthProjectiveQuadratic_degree_le d I)
  have hU'd : U'.natDegree ≤ 3 :=
    (natDegree_C_mul_le _ _).trans (growthProjectiveWidth_degree_le d U)
  have hS' := growthProjective_spectrum_identity hd hud hvd hld hmd hc hH hI hU hS
  have hS'' := growth_singlePole_normalized_identity hb hU' hS'
  obtain ⟨hz₀', hz₁', hp⟩ :=
    growthNormalized_strict_price hu hul hlm hmv hvc hc hk hH hz₀ hz₁ hprice
  have hmono := growthToProjective_strictMonoOn hd
  have hu' : 0 < φ u := div_pos (mul_pos hd hu) (sub_pos.mpr hud)
  refine ⟨⟨φ u / b, φ l / b, φ m / b, φ v / b, div_pos hu' hb,
    div_lt_div_of_pos_right (hmono hud hld hul) hb,
    div_lt_div_of_pos_right (hmono hld hmd hlm) hb,
    div_lt_div_of_pos_right (hmono hmd hvd hmv) hb,
    (div_lt_one hb).mpr (hmono hvd hc hvc), H'', I'', U'',
    (growthRescale_degree_le b (k / b) H').trans hH'd,
    (growthRescale_degree_le b (k * b) I').trans hI'd,
    (growthRescale_degree_le b k U').trans hU'd,
    ?_, ?_, ?_, ?_, hS''.1, hS''.2, hz₀', hz₁', hp⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro t
    change 0 ≤ (growthRescale b (k / b) H').eval t
    rw [growthRescale_eval, show H' = C (d ^ 2 * a c ^ 2) * growthProjectiveQuadratic d H from rfl,
      eval_mul, eval_C]
    exact mul_nonneg (div_nonneg hk.le hb.le) (mul_nonneg
      (mul_nonneg (sq_nonneg d) (sq_nonneg (a c)))
      (growthProjectiveQuadratic_nonneg hH hH₂ hHn d _))
  · intro t ht
    have hpos : 0 ≤ b * t := mul_nonneg hb.le ht
    obtain ⟨hJt, hfromt, _⟩ := growthFromProjective_domain hd hpos
    change 0 ≤ (growthRescale b (k * b) I').eval t
    rw [growthRescale_eval, show I' = C ((a l * a m) ^ 2) * growthProjectiveQuadratic d I from rfl,
      eval_mul, eval_C, growthProjectiveQuadratic_eval hI hJt.ne']
    exact mul_nonneg (mul_nonneg hk.le hb.le) (mul_nonneg (sq_nonneg _)
      (mul_nonneg (sq_nonneg _) (hIn _ hfromt)))
  · intro i
    change 0 ≤ (growthRescale b k U').coeff i
    rw [growthRescale_coeff, show U' = C (a u * a v) * growthProjectiveWidth d U from rfl,
      coeff_C_mul]
    exact mul_nonneg hk.le (mul_nonneg (pow_nonneg hb.le _) (mul_nonneg
      (mul_nonneg (ha hud).le (ha hvd).le) (growthProjectiveWidth_coeff_nonneg hd hUn i)))
  · change 0 < (growthRescale b k U').coeff 3
    rw [growthRescale_coeff]
    exact mul_pos hk (mul_pos (pow_pos hb 3) hUtop)

end SPR.N7
