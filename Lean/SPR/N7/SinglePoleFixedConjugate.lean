import SPR.N7.SinglePoleExitClassification

/-!
# The closed contact interval at fixed conjugate and reference poles

Decreasing the last contact ratio moves the two early contact
roots apart. The quadratic is negative at the original interior
point throughout the motion, so the root windows and continuity
follow from one sign comparison on each side.
-/

namespace SPR.N7

/-- The scalar quadratic of the continuously moving contact pair. -/
noncomputable def singlePoleContactFamily (τ v q t : ℝ) : ℝ :=
  (t - v) * (t - τ) + (1 - t) * q

/-- The two roots of the contact pair in increasing order. -/
noncomputable def singlePoleContactFamilyRoots (τ v q : ℝ) : ℝ × ℝ :=
  let s := v + τ + q
  let p := v * τ + q
  let d := Real.sqrt (s ^ 2 - 4 * p)
  ((s - d) / 2, (s + d) / 2)

/-- On the entire closed interval of the contact motion, the first
root is between the early pole and the fixed interior point and
the second root lies strictly before the last reference pole. -/
theorem singlePoleContactFamily_roots {u τ v t q b : ℝ}
    (huτ : τ < u) (hut : u < t) (htv : t < v) (hv : v < 1)
    (hqb : (v - u) * (u - τ) / (1 - u) ≤ q) (hqs : q ≤ b)
    (hn₀ : singlePoleContactFamily τ v b t < 0) :
    let roots := singlePoleContactFamilyRoots τ v q
    u ≤ roots.1 ∧ roots.1 < t ∧ t < roots.2 ∧ roots.2 < v ∧
      (∀ x, singlePoleContactFamily τ v q x = (x - roots.1) * (x - roots.2)) := by
  let s := v + τ + q
  let p := v * τ + q
  let D := s ^ 2 - 4 * p
  let d := Real.sqrt D
  let l := (s - d) / 2
  let m := (s + d) / 2
  let G := singlePoleContactFamily τ v q
  have hu₁ := hut.trans (htv.trans hv)
  have hq : 0 < q := (div_pos (mul_pos (sub_pos.mpr (hut.trans htv)) (sub_pos.mpr huτ))
    (sub_pos.mpr hu₁)).trans_le hqb
  have ht : G t < 0 := by
    unfold G singlePoleContactFamily at *
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hqs
      (sub_nonneg.mpr (htv.trans hv).le)) _).trans_lt hn₀
  have hgu : 0 ≤ G u := by
    have hh := (div_le_iff₀ (sub_pos.mpr hu₁)).mp hqb
    unfold G singlePoleContactFamily
    nlinarith only [hh]
  have hgv : 0 < G v := by unfold G singlePoleContactFamily; simp [mul_pos (sub_pos.mpr hv) hq]
  have hn (x : ℝ) : G x = x ^ 2 - s * x + p := by
    unfold G singlePoleContactFamily s p
    ring
  have hD : 0 < D := by
    unfold D
    nlinarith only [hn t, ht, sq_nonneg (2 * t - s)]
  have hdSq : d ^ 2 = D := Real.sq_sqrt hD.le
  have hd : 0 < d := Real.sqrt_pos.mpr hD
  have hlm : l < m := by unfold l m; linarith only [hd]
  have hform (x : ℝ) : G x = (x - l) * (x - m) := by
    rw [hn]
    unfold l m
    linear_combination (1 / 4 : ℝ) * hdSq
  rw [hform] at ht hgu hgv
  have hlt : l < t := by
    by_contra! h
    exact ht.not_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (h.trans hlm.le)))
  have htm : t < m := by
    by_contra! h
    exact ht.not_ge (mul_nonneg (sub_nonneg.mpr (hlm.le.trans h)) (sub_nonneg.mpr h))
  have hul : u ≤ l := by
    by_contra! h
    exact hgu.not_gt (mul_neg_of_pos_of_neg (sub_pos.mpr h) (sub_neg.mpr (hut.trans htm)))
  have hmv : m < v := by
    by_contra! h
    exact hgv.not_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hlt.trans htv).le)
      (sub_nonpos.mpr h))
  exact ⟨hul, hlt, htm, hmv, hform⟩

/-- The bounded contact geometry starts at its original roots. -/
theorem singlePoleContactFamily_original {τ v q l m : ℝ}
    (hlm : l < m)
    (h : ∀ t, singlePoleContactFamily τ v q t = (t - l) * (t - m)) :
    singlePoleContactFamilyRoots τ v q = (l, m) := by
  let s := v + τ + q
  let p := v * τ + q
  have h₀ := h 0
  have h₁ := h 1
  unfold singlePoleContactFamily at h₀ h₁
  have hp : p = l * m := by unfold p; linarith only [h₀]
  have hs : s = l + m := by unfold s p at *; nlinarith only [h₀, h₁]
  have hD : s ^ 2 - 4 * p = (m - l) ^ 2 := by
    rw [hs, hp]
    ring
  unfold singlePoleContactFamilyRoots
  change ((s - Real.sqrt (s ^ 2 - 4 * p)) / 2, (s + Real.sqrt (s ^ 2 - 4 * p)) / 2) = _
  rw [hD, Real.sqrt_sq (sub_nonneg.mpr hlm.le), hs]
  congr 1 <;> ring

end SPR.N7
