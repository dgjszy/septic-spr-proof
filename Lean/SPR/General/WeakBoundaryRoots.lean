import SPR.General.WeakNumeratorDegree

/-!
# Simplicity of boundary zeros of a positive-real ratio

At a boundary point with regular denominator, factor the exact
numerator multiplicity. Approach the boundary on the real ray and
two conjugate rays into the right half-plane. A multiplicity of at
least two then forces the residual factor to vanish at the boundary.
-/

namespace SPR.General

open Polynomial Complex Set Filter
open scoped Topology

noncomputable section

private theorem boundary_factor_ray_nonneg {P Q R : ℂ[X]} {s : ℂ} {m : ℕ}
    (hs : s.re = 0) (hQ : Q.eval s ≠ 0) (hf : P = (X - C s) ^ m * R)
    (hp : ∀ z : ℂ, 0 < z.re → 0 < (P.eval z/Q.eval z).re)
    {v : ℂ} (hv : 0 < v.re) :
    0 ≤ (v^m * (R.eval s/Q.eval s)).re := by
  let z (t : ℝ) : ℂ := s+(t : ℂ)*v
  have hz : Continuous z := by unfold z; fun_prop
  have hzero : z 0 = s := by simp [z]
  have hG : ContinuousAt (fun t ↦ (v^m*(R.eval (z t)/Q.eval (z t))).re) 0 := by
    have hden : Q.eval (z 0) ≠ 0 := by simpa only [hzero] using hQ
    have h := (R.continuous.comp hz).continuousAt.div
      (Q.continuous.comp hz).continuousAt hden
    exact continuous_re.continuousAt.comp (continuousAt_const.mul h)
  have hlim :
      Tendsto (fun t ↦ (v^m*(R.eval (z t)/Q.eval (z t))).re)
        (𝓝[>] (0:ℝ)) (𝓝 ((v^m*(R.eval s/Q.eval s)).re)) := by
    have hlim := (hG.continuousWithinAt (s := Ioi (0 : ℝ))).tendsto
    simpa only [hzero] using hlim
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hright : 0 < (z t).re := by
    change 0 < (s + (t : ℂ) * v).re
    rw [Complex.add_re,hs,zero_add,Complex.re_ofReal_mul]
    exact mul_pos ht' hv
  have h := hp (z t) hright
  have he : P.eval (z t)/Q.eval (z t) =
      (t : ℂ)^m * (v^m*(R.eval (z t)/Q.eval (z t))) := by
    rw [hf,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
    have hzt : z t-s=(t : ℂ)*v := by unfold z; ring
    rw [hzt,mul_pow]
    ring
  rw [he, ← Complex.ofReal_pow,Complex.re_ofReal_mul] at h
  exact (pos_of_mul_pos_right h (pow_nonneg ht'.le _)).le

/-- A polynomial quotient with strictly positive real part in the open
right half-plane and regular denominator has no multiple boundary zero. -/
theorem rootMultiplicity_le_one_of_positive_ratio {P Q : ℂ[X]} {s : ℂ}
    (hP : P ≠ 0) (hs : s.re = 0) (hQ : Q.eval s ≠ 0)
    (hp : ∀ z : ℂ, 0 < z.re → 0 < (P.eval z/Q.eval z).re) :
    P.rootMultiplicity s ≤ 1 := by
  by_contra! hn
  let m := P.rootMultiplicity s
  have hm : 2 ≤ m := hn
  obtain ⟨R,hf,hR⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP s
  let A := R.eval s/Q.eval s
  have hA : A ≠ 0 := div_ne_zero (fun he ↦ hR (dvd_iff_isRoot.mpr he)) hQ
  have hpos (v : ℂ) (hv : 0 < v.re) : 0 ≤ (v^m*A).re :=
    boundary_factor_ray_nonneg hs hQ hf hp hv
  have h0 : 0 ≤ A.re := by simpa using hpos 1 (by simp)
  obtain ⟨v,hv,hvi,hpow⟩ := exists_right_ray_pow_neg_one hm
  have hvne : v ≠ 0 := by intro he; simp [he] at hv
  have hc : 0 < (star v).re := by simpa using hv
  have hcne : star v ≠ 0 := by intro he; simp [he] at hc
  have hcv : (star v)^(m+1) = -1 := by
    simpa only [star_pow,star_neg,star_one] using congrArg star hpow
  have hidentity {w : ℂ} (hw : w ≠ 0) (hpow : w^(m+1) = -1) :
      w^m*A = -(A/w) := by
    rw [← neg_div]
    apply (eq_div_iff hw).mpr
    rw [mul_right_comm, ← pow_succ, hpow,neg_one_mul]
  have h₁ := hpos v hv
  have h₂ := hpos (star v) hc
  rw [hidentity hvne hpow, Complex.neg_re, Complex.div_re] at h₁
  rw [hidentity hcne hcv, Complex.neg_re, Complex.div_re] at h₂
  change 0 ≤ -(A.re * ((starRingEnd ℂ) v).re / normSq ((starRingEnd ℂ) v) +
    A.im * ((starRingEnd ℂ) v).im / normSq ((starRingEnd ℂ) v)) at h₂
  rw [Complex.conj_re, Complex.conj_im] at h₂
  rw [← add_div] at h₁ h₂
  have hd₁ := ((div_nonpos_iff.mp (neg_nonneg.mp h₁)).resolve_left
    (fun h ↦ (normSq_pos.mpr hvne).not_ge h.2)).1
  have hd₂ := ((div_nonpos_iff.mp (neg_nonneg.mp h₂)).resolve_left
    (fun h ↦ (normSq_pos.mpr hcne).not_ge h.2)).1
  have hre : A.re = 0 := (nonpos_of_mul_nonpos_left (by linarith) hv).antisymm h0
  have him : A.im = 0 := by
    rw [hre,zero_mul,zero_add] at hd₁ hd₂
    have h₁' := nonpos_of_mul_nonpos_left hd₁ hvi
    have h₂' := nonneg_of_mul_nonneg_left (show 0 ≤ A.im*v.im by linarith only [hd₂]) hvi
    exact h₁'.antisymm h₂'
  apply hA
  exact Complex.ext (by simpa using hre) (by simpa using him)

end

end SPR.General
