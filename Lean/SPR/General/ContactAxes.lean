import SPR.General.WeakAxisRoots
import SPR.General.RadiusBound.AxisWronskian

/-!
# Parity coordinates at an active ordinary-box contact

A weak numerator factored as a Hurwitz polynomial times at most one power
of the variable has simple positive squared-frequency zeros on each axis.
A vanishing coordinate at a contact would persist under variation of
that denominator coordinate, so subtracting the two derivative conditions
would make that numerator coordinate have a multiple zero.
-/

namespace SPR.General

open Polynomial Complex Set RadiusBound
open scoped Topology

noncomputable section

/-- Multiplication by the original variable moves the odd axis to the even axis. -/
theorem evenAxis_X_mul (d : ℝ[X]) :
    evenAxis (X * d) = -X * oddAxis d := by
  ext k
  rw [coeff_evenAxis, neg_mul, coeff_neg]
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      coeff_X_mul, coeff_oddAxis, pow_succ]
    ring

/-- Multiplication by the original variable moves the even axis to the odd axis. -/
theorem oddAxis_X_mul (d : ℝ[X]) :
    oddAxis (X * d) = evenAxis d := by
  ext k
  rw [coeff_oddAxis, coeff_evenAxis, coeff_X_mul]

private theorem simple_axis_zeros_of_hurwitz {b d : ℝ[X]} {e : ℕ} (he : e ≤ 1)
    (hb : b = X ^ e * d) (hd : IsHurwitz d) (hdeg : 1 ≤ d.natDegree) {x : ℝ}
    (hx : 0 < x) :
    ((evenAxis b).eval x = 0 → (evenAxis b).derivative.eval x ≠ 0) ∧
    ((oddAxis b).eval x = 0 → (oddAxis b).derivative.eval x ≠ 0) := by
  have heven (h : (evenAxis d).eval x = 0) : (evenAxis d).derivative.eval x ≠ 0 := by
    intro hh
    simpa [hh] using residue_odd_even_neg hd hdeg hx h
  have hodd (h : (oddAxis d).eval x = 0) : (oddAxis d).derivative.eval x ≠ 0 := by
    intro hh
    simpa [hh] using residue_even_odd_pos hd hdeg hx h
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · simpa [hb] using And.intro heven hodd
  · rw [hb, pow_one, evenAxis_X_mul, oddAxis_X_mul]
    refine ⟨?_, heven⟩
    intro hr
    have hzero : (oddAxis d).eval x = 0 := by
      simp only [eval_mul, eval_neg, eval_X] at hr
      exact (mul_eq_zero.mp hr).resolve_left (neg_ne_zero.mpr hx.ne')
    simp only [derivative_mul, derivative_neg, derivative_X, eval_add, eval_mul, eval_neg,
      eval_one, eval_X, hzero, mul_zero, zero_add]
    exact mul_ne_zero (neg_ne_zero.mpr hx.ne') (hodd hzero)

private def replace {n : ℕ} (a : ℝ[X]) (j : Fin n) (u : ℝ) : ℝ[X] :=
  monicPoly (Function.update (fun k : Fin n ↦ a.coeff k) j u)

private theorem replace_mem {n : ℕ} {K : Box n} {a : ℝ[X]} (ha : K.Contains a)
    (j : Fin n) {u : ℝ} (hu : K.lower j ≤ u ∧ u ≤ K.upper j) :
    K.Contains (replace a j u) := by
  classical
  apply K.contains_monicPoly
  intro k
  by_cases hk : k = j
  · subst k
    simpa using hu
  · simpa [Function.update_of_ne hk] using ha.2.2 k

private theorem replace_value_sub {n : ℕ} (a : ℝ[X]) (j : Fin n) (u v : ℝ) (z : ℂ) :
    Segment.value (replace a j u) z - Segment.value (replace a j v) z =
      ((u - v : ℝ) : ℂ) * z ^ (j : ℕ) := by
  classical
  simp only [replace, value_monicPoly, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · simp [ofReal_sub, sub_mul]
  · intro k _ hk
    simp [Function.update_of_ne hk]
  · simp

/-- A weak frequency ratio with a strictly Hurwitz denominator has nonnegative pairing. -/
theorem pairing_nonneg {a b : ℝ[X]} (ha : IsHurwitz a)
    (hw : ∀ w : ℝ, 0 ≤ ratioRe a b w) (w : ℝ) : 0 ≤ Segment.pairing a b w := by
  have h := hw w
  change 0 ≤ (Segment.value b (axis w) / Segment.value a (axis w)).re at h
  have hnorm := normSq_pos.mpr (Segment.value_ne_zero ha (z := axis w) (by simp [axis]))
  rw [axis, Segment.real_ratio] at h
  simpa using (le_div_iff₀ hnorm).mp h

private theorem pairing_sub_re {a₀ a₁ b : ℝ[X]} {w : ℝ} {r : ℝ}
    (h : Segment.value a₁ (axis w) - Segment.value a₀ (axis w) = (r : ℂ)) :
    Segment.pairing a₁ b w - Segment.pairing a₀ b w =
      (Segment.value b (axis w)).re * r := by
  change (Segment.value b (axis w) * star (Segment.value a₁ (axis w))).re -
    (Segment.value b (axis w) * star (Segment.value a₀ (axis w))).re = _
  rw [← sub_re, ← mul_sub, ← star_sub, h]
  have hstar : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  rw [hstar]
  simp only [Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]

private theorem pairing_sub_im {a₀ a₁ b : ℝ[X]} {w : ℝ} {r : ℝ}
    (h : Segment.value a₁ (axis w) - Segment.value a₀ (axis w) = I * (r : ℂ)) :
    Segment.pairing a₁ b w - Segment.pairing a₀ b w =
      (Segment.value b (axis w)).im * r := by
  change (Segment.value b (axis w) * star (Segment.value a₁ (axis w))).re -
    (Segment.value b (axis w) * star (Segment.value a₀ (axis w))).re = _
  rw [← sub_re, ← mul_sub, ← star_sub, h]
  have hstar : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  have hstarI : star I = -I := Complex.conj_I
  rw [star_mul, hstar, hstarI]
  simp only [Complex.mul_re, Complex.mul_im, ofReal_re, ofReal_im, I_re, I_im,
    Complex.neg_re, mul_zero, mul_neg, mul_one, add_zero, zero_sub, neg_neg, sub_zero]

private theorem hasDerivAt_of_pairing_contact {a b : ℝ[X]} {w : ℝ}
    (ha : IsHurwitz a) (hw : ∀ w : ℝ, 0 ≤ ratioRe a b w) (hc : Segment.pairing a b w = 0) :
    HasDerivAt (Segment.pairing a b) 0 w := by
  have hmin : IsLocalMin (Segment.pairing a b) w := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ (by simp)
    intro t _
    change Segment.pairing a b w ≤ Segment.pairing a b t
    rw [hc]
    exact pairing_nonneg ha hw t
  rw [← hmin.deriv_eq_zero]
  apply DifferentiableAt.hasDerivAt
  unfold Segment.pairing Segment.value
  simp only [eval₂_eq_eval_map]
  have h := ((eval_axis_hasDerivAt (b.map (algebraMap ℝ ℂ)) w).mul
    (eval_axis_hasDerivAt (a.map (algebraMap ℝ ℂ)) w).star).differentiableAt
  exact reCLM.differentiableAt.comp w h

private theorem derivative_zero_of_contact_change {a₀ a₁ b : ℝ[X]} {w : ℝ}
    (ha₀ : IsHurwitz a₀) (ha₁ : IsHurwitz a₁)
    (hw₀ : ∀ w : ℝ, 0 ≤ ratioRe a₀ b w) (hw₁ : ∀ w : ℝ, 0 ≤ ratioRe a₁ b w)
    (hc₀ : Segment.pairing a₀ b w = 0) {f r : ℝ → ℝ} (hf : f w = 0) (hr : r w ≠ 0)
    (hm : ∀ t : ℝ, Segment.pairing a₁ b t - Segment.pairing a₀ b t = f t * r t)
    {f' r' : ℝ} (hfD : HasDerivAt f f' w) (hrD : HasDerivAt r r' w) :
    f' = 0 := by
  have hc₁ : Segment.pairing a₁ b w = 0 := by simpa [hc₀, hf] using hm w
  have hd := (hasDerivAt_of_pairing_contact ha₁ hw₁ hc₁).sub
    (hasDerivAt_of_pairing_contact ha₀ hw₀ hc₀)
  have hfun : Segment.pairing a₁ b - Segment.pairing a₀ b = fun t ↦ f t * r t :=
    funext hm
  rw [hfun, sub_self] at hd
  have h := (hfD.mul hrD).unique hd
  rw [hf, zero_mul, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_right hr

private theorem replace_pairing_sub_even {n : ℕ} {j : Fin n} (hj : (j : ℕ) % 2 = 0)
    (a b : ℝ[X]) (u v t : ℝ) :
    Segment.pairing (replace a j u) b t - Segment.pairing (replace a j v) b t =
      (evenAxis b).eval (t ^ 2) * ((u - v) * (-(t ^ 2)) ^ ((j : ℕ) / 2)) := by
  have h := replace_value_sub a j u v (axis t)
  rw [axis_pow_even hj, ← ofReal_mul] at h
  simpa only [axis, value_evenAxis] using pairing_sub_re (b := b) h

private theorem replace_pairing_sub_odd {n : ℕ} {j : Fin n} (hj : (j : ℕ) % 2 = 1)
    (a b : ℝ[X]) (u v t : ℝ) :
    Segment.pairing (replace a j u) b t - Segment.pairing (replace a j v) b t =
      (oddAxis b).eval (t ^ 2) * ((u - v) * (-(t ^ 2)) ^ ((j : ℕ) / 2) * t ^ 2) := by
  have h := replace_value_sub a j u v (axis t)
  rw [axis_pow_odd hj, mul_left_comm, ← ofReal_mul] at h
  rw [pairing_sub_im (b := b) h]
  rw [axis, value_oddAxis]
  ring

private theorem replace_actual {n : ℕ} {K : Box n} {a : ℝ[X]} (ha : K.Contains a)
    (j : Fin n) : replace a j (a.coeff j) = a := by
  unfold replace
  rw [Function.update_eq_self]
  exact (eq_monicPoly_of_monic ha.1 ha.2.1).symm

private theorem axis_derivative_zero_of_contact {n : ℕ} {K : Box n} (hs : K.Stable)
    {a b p : ℝ[X]} (ha : K.Contains a)
    (hw : ∀ a', K.Contains a' → ∀ t : ℝ, 0 ≤ ratioRe a' b t)
    {w : ℝ} (hw₀ : w ≠ 0) (hc : Segment.pairing a b w = 0)
    (hp : p.eval (w ^ 2) = 0) (j : Fin n) (hj : K.lower j < K.upper j)
    {r : ℝ → ℝ} (hr : ∀ u v, DifferentiableAt ℝ (fun t ↦ (u - v) * r t) w)
    (hr₀ : r w ≠ 0)
    (hE : ∀ u v t : ℝ,
      Segment.pairing (replace a j u) b t - Segment.pairing (replace a j v) b t =
        p.eval (t ^ 2) * ((u - v) * r t)) :
    p.derivative.eval (w ^ 2) = 0 := by
  let a₀ := replace a j (K.lower j)
  let a₁ := replace a j (K.upper j)
  have ha₀ := replace_mem ha j ⟨le_rfl, (K.ordered j)⟩
  have ha₁ := replace_mem ha j ⟨K.ordered j, le_rfl⟩
  have h₀ : Segment.pairing a₀ b w = 0 := by
    simpa only [a₀, replace_actual ha j, hc, sub_zero, hp, zero_mul] using
      hE (K.lower j) (a.coeff j) w
  have hd := (p.hasDerivAt (w ^ 2)).comp w ((hasDerivAt_id w).pow 2)
  have hR := (hr (K.upper j) (K.lower j)).hasDerivAt
  have hR₀ : (K.upper j - K.lower j) * r w ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hj.ne') hr₀
  have he := derivative_zero_of_contact_change (hs a₀ ha₀) (hs a₁ ha₁)
    (hw a₀ ha₀) (hw a₁ ha₁) h₀ hp hR₀ (hE _ _) hd hR
  apply (mul_eq_zero.mp he).resolve_right
  simpa using hw₀

/-- At every positive-frequency contact of an actual denominator with a
common weak numerator, both numerator axes are nonzero. The actual
coefficient intervals may individually degenerate. -/
theorem weak_contact_axis_values_ne_zero {n : ℕ} {K : Box n} (hs : K.Stable)
    {a b : ℝ[X]} (ha : K.Contains a) (hb : b ≠ 0)
    (hdeg : 2 ≤ b.natDegree) (hdb : b.natDegree ≤ n)
    (hw : ∀ a', K.Contains a' → ∀ t : ℝ, 0 ≤ ratioRe a' b t)
    (he : ∃ j : Fin n, (j : ℕ) % 2 = 0 ∧ K.lower j < K.upper j)
    (ho : ∃ j : Fin n, (j : ℕ) % 2 = 1 ∧ K.lower j < K.upper j)
    {w : ℝ} (hw₀ : w ≠ 0) (hc : Segment.pairing a b w = 0) :
    (evenAxis b).eval (w ^ 2) ≠ 0 ∧ (oddAxis b).eval (w ^ 2) ≠ 0 := by
  obtain ⟨e, d, he₁, hbd, hd⟩ := weak_factor_hurwitz hs hb hdb hw he ho
  have hd₀ : d ≠ 0 := by intro h; simp [hbd, h] at hb
  have hddeg : 1 ≤ d.natDegree := by
    rw [hbd, natDegree_mul (pow_ne_zero _ X_ne_zero) hd₀, natDegree_X_pow] at hdeg
    omega
  have hsimple := simple_axis_zeros_of_hurwitz he₁ hbd hd hddeg (sq_pos_of_ne_zero hw₀)
  obtain ⟨i, hi, hiw⟩ := he
  obtain ⟨j, hj, hjw⟩ := ho
  constructor
  · intro hE
    apply hsimple.1 hE
    let r (t : ℝ) := (-(t ^ 2)) ^ ((i : ℕ) / 2)
    apply axis_derivative_zero_of_contact hs ha hw hw₀ hc hE i hiw (r := r)
    · intro u v
      unfold r
      fun_prop
    · exact pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ hw₀))
    · exact replace_pairing_sub_even hi a b
  · intro hO
    apply hsimple.2 hO
    let r (t : ℝ) := (-(t ^ 2)) ^ ((j : ℕ) / 2) * t ^ 2
    apply axis_derivative_zero_of_contact hs ha hw hw₀ hc hO j hjw (r := r)
    · intro u v
      unfold r
      fun_prop
    · exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ hw₀))) (pow_ne_zero _ hw₀)
    · intro u v t
      simpa only [r, mul_assoc] using replace_pairing_sub_odd hj a b u v t

/-- At any positive-frequency root of either reference parity axis, the
cleared pairing is strict against every actual box member. -/
theorem weak_pairing_pos_at_axis_root {n : ℕ} {K : Box n} (hs : K.Stable)
    {a b : ℝ[X]} (ha : K.Contains a) (hb : b ≠ 0)
    (hdeg : 2 ≤ b.natDegree) (hdb : b.natDegree ≤ n)
    (hw : ∀ a', K.Contains a' → ∀ t : ℝ, 0 ≤ ratioRe a' b t)
    (he : ∃ j : Fin n, (j : ℕ) % 2 = 0 ∧ K.lower j < K.upper j)
    (ho : ∃ j : Fin n, (j : ℕ) % 2 = 1 ∧ K.lower j < K.upper j)
    {w : ℝ} (hw₀ : w ≠ 0)
    (hroot : (evenAxis b).eval (w ^ 2) = 0 ∨ (oddAxis b).eval (w ^ 2) = 0) :
    0 < Segment.pairing a b w := by
  refine lt_of_le_of_ne (pairing_nonneg (hs a ha) (hw a ha) w) ?_
  intro hz
  obtain ⟨h₀, h₁⟩ := weak_contact_axis_values_ne_zero hs ha hb hdeg hdb hw he ho hw₀ hz.symm
  exact hroot.elim h₀ h₁

/-- Linear pairing coefficient of a single ordinary denominator coefficient
at a fixed real frequency, after choosing its parity. -/
def contactSlope (b : ℝ[X]) (w : ℝ) (j : ℕ) : ℝ :=
  (-(w ^ 2)) ^ (j / 2) *
    if j % 2 = 0 then (evenAxis b).eval (w ^ 2) else w ^ 2 * (oddAxis b).eval (w ^ 2)

/-- The ordinary vertex minimizing the pairing for the given numerator and frequency. -/
def contactVertex {n : ℕ} (K : Box n) (b : ℝ[X]) (w : ℝ) : ℝ[X] :=
  monicPoly fun j : Fin n ↦ if 0 < contactSlope b w j then K.lower j else K.upper j

private theorem pairing_replace_eq {n : ℕ} {K : Box n} {a b : ℝ[X]}
    (ha : K.Contains a) (w : ℝ) (j : Fin n) (u : ℝ) :
    Segment.pairing (replace a j u) b w - Segment.pairing a b w =
      contactSlope b w j * (u - a.coeff j) := by
  calc
    _ = Segment.pairing (replace a j u) b w -
        Segment.pairing (replace a j (a.coeff j)) b w := by rw [replace_actual ha j]
    _ = _ := ?_
  by_cases hj : (j : ℕ) % 2 = 0
  · rw [replace_pairing_sub_even hj, contactSlope, if_pos hj]
    ring
  · rw [replace_pairing_sub_odd (show (j : ℕ) % 2 = 1 by omega), contactSlope, if_neg hj]
    ring

/-- With both numerator axes nonzero, every actual contact denominator is
the minimizing ordinary vertex, including when some intervals are singletons. -/
theorem eq_contactVertex_of_active_axes {n : ℕ} {K : Box n} (hs : K.Stable)
    {a b : ℝ[X]} (ha : K.Contains a)
    (hw : ∀ a', K.Contains a' → ∀ t : ℝ, 0 ≤ ratioRe a' b t)
    {w : ℝ} (hw₀ : w ≠ 0) (hc : Segment.pairing a b w = 0)
    (he : (evenAxis b).eval (w ^ 2) ≠ 0) (ho : (oddAxis b).eval (w ^ 2) ≠ 0) :
    a = contactVertex K b w := by
  have hcoeff (j : Fin n) (u : ℝ) (hu : K.lower j ≤ u ∧ u ≤ K.upper j) :
      0 ≤ contactSlope b w j * (u - a.coeff j) := by
    have hmem := replace_mem ha j hu
    have hp := pairing_nonneg (hs _ hmem) (hw _ hmem) w
    rw [← pairing_replace_eq ha w j u, hc, sub_zero]
    exact hp
  have hslope (j : Fin n) : contactSlope b w j ≠ 0 := by
    unfold contactSlope
    apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ hw₀)))
    split
    · exact he
    · exact mul_ne_zero (pow_ne_zero _ hw₀) ho
  unfold contactVertex
  conv_lhs => rw [eq_monicPoly_of_monic ha.1 ha.2.1]
  congr 1
  funext j
  split
  · rename_i h
    have hp := hcoeff j (K.lower j) ⟨le_rfl, K.ordered j⟩
    exact (sub_nonneg.mp (nonneg_of_mul_nonneg_right hp h)).antisymm (ha.2.2 j).1
  · rename_i h
    have hn : contactSlope b w j < 0 := lt_of_le_of_ne (le_of_not_gt h) (hslope j)
    have hp := hcoeff j (K.upper j) ⟨K.ordered j, le_rfl⟩
    by_contra hn'
    exact (mul_neg_of_neg_of_pos hn (sub_pos.mpr
      (lt_of_le_of_ne (ha.2.2 j).2 hn'))).not_ge hp

/-- A positive-frequency contact has a unique nonzero real height. Both
denominator axes are recovered from that one height and the same numerator. -/
theorem existsUnique_contact_height {a b : ℝ[X]} (ha : IsHurwitz a)
    {w : ℝ} (hc : Segment.pairing a b w = 0) (he : (evenAxis b).eval (w ^ 2) ≠ 0) :
    ∃! l : ℝ, l ≠ 0 ∧
      (evenAxis a).eval (w ^ 2) = -(w ^ 2) * (oddAxis b).eval (w ^ 2) * l ∧
      (oddAxis a).eval (w ^ 2) = (evenAxis b).eval (w ^ 2) * l := by
  let x := w ^ 2
  let l := (oddAxis a).eval x / (evenAxis b).eval x
  have hl : (oddAxis a).eval x = (evenAxis b).eval x * l := by
    dsimp only [l]
    rw [mul_comm, div_mul_cancel₀ _ he]
  have hl' : (evenAxis a).eval x = -x * (oddAxis b).eval x * l := by
    rw [pairing_axes] at hc
    change (evenAxis b).eval x * (evenAxis a).eval x +
      x * (oddAxis b).eval x * (oddAxis a).eval x = 0 at hc
    rw [hl] at hc
    apply mul_left_cancel₀ he
    linear_combination hc
  have hne : l ≠ 0 := by
    intro h
    have hz := Segment.value_ne_zero ha (z := axis w) (by simp [axis])
    apply hz
    apply Complex.ext
    · rw [axis, value_evenAxis, ← show x = w ^ 2 from rfl, hl', h, mul_zero, zero_re]
    · rw [axis, value_oddAxis, ← show x = w ^ 2 from rfl, hl, h, mul_zero, mul_zero, zero_im]
  refine ⟨l, ⟨hne, hl', hl⟩, ?_⟩
  rintro m ⟨_, _, hm⟩
  exact mul_left_cancel₀ he (hm.symm.trans hl)

/-- Every test numerator pairs with a contact denominator by the same
signed height and one evaluation of the parity determinant. -/
theorem pairing_of_contact_height {a b f : ℝ[X]} {w l : ℝ}
    (he : (evenAxis a).eval (w ^ 2) = -(w ^ 2) * (oddAxis b).eval (w ^ 2) * l)
    (ho : (oddAxis a).eval (w ^ 2) = (evenAxis b).eval (w ^ 2) * l) :
    Segment.pairing a f w = w ^ 2 * l *
      (evenAxis b * oddAxis f - oddAxis b * evenAxis f).eval (w ^ 2) := by
  rw [pairing_axes, he, ho, eval_sub, eval_mul, eval_mul]
  ring

end

end SPR.General
