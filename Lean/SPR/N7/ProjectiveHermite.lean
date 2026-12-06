import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Two-node Hermite differences in the projective coordinate

The repeated nodes are `u, u, v` and `u, u, v, v`. Removing one
positive increasing quotient preserves a negative second difference
and makes the third difference strictly positive. The base quadratic
ratio has an explicit third difference with the opposite sign.
-/

namespace SPR.N7

open Filter
open scoped Topology

noncomputable section

/-- The second Hermite divided difference at `u, u, v`. -/
def leftHermite (f : ℝ → ℝ) (u v : ℝ) : ℝ :=
  ((f v - f u) / (v - u) - deriv f u) / (v - u)

/-- The third Hermite divided difference at `u, u, v, v`. -/
def cubicHermite (f : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (deriv f u + deriv f v - 2 * (f v - f u) / (v - u)) / (v - u)^2

private theorem hasDerivAt_shift (h t : ℝ) : HasDerivAt (fun x : ℝ ↦ x + h) 1 t :=
  (hasDerivAt_id t).add_const h

private theorem deriv_shift_mul {f : ℝ → ℝ} {h t : ℝ} (hf : DifferentiableAt ℝ f t) :
    deriv (fun x ↦ (x + h) * f x) t = (t + h) * deriv f t + f t := by
  have hd := ((hasDerivAt_shift h t).mul hf.hasDerivAt).deriv
  simpa only [one_mul, add_comm] using hd

/-- Multiplication by a linear factor retains the lower Hermite difference in each formula. -/
theorem shifted_product_hermite {f : ℝ → ℝ} {u v h : ℝ} (huv : u < v)
    (hu : DifferentiableAt ℝ f u) (hv : DifferentiableAt ℝ f v) :
    leftHermite (fun t ↦ (t + h) * f t) u v = (v + h) * leftHermite f u v + deriv f u ∧
      cubicHermite (fun t ↦ (t + h) * f t) u v =
        (v + h) * cubicHermite f u v + leftHermite f u v := by
  have hgap := (sub_pos.mpr huv).ne'
  constructor
  · unfold leftHermite
    rw [deriv_shift_mul hu]
    field_simp [hgap]
    ring
  · unfold cubicHermite leftHermite
    rw [deriv_shift_mul hu, deriv_shift_mul hv]
    field_simp [hgap]
    ring

private theorem shifted_sum_hermite {f g : ℝ → ℝ} {u v c : ℝ}
    (hfu : DifferentiableAt ℝ f u) (hfv : DifferentiableAt ℝ f v)
    (hgu : DifferentiableAt ℝ g u) (hgv : DifferentiableAt ℝ g v) :
    leftHermite (fun t ↦ f t + c * g t) u v = leftHermite f u v + c * leftHermite g u v ∧
      cubicHermite (fun t ↦ f t + c * g t) u v = cubicHermite f u v + c * cubicHermite g u v := by
  have hd {t : ℝ} (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
      deriv (fun t ↦ f t + c * g t) t = deriv f t + c * deriv g t :=
    (HasDerivAt.add hf.hasDerivAt (hg.hasDerivAt.const_mul c)).deriv
  constructor
  · unfold leftHermite
    rw [hd hfu hgu]
    ring
  · unfold cubicHermite
    rw [hd hfu hgu, hd hfv hgv]
    ring

/-- The two sign conclusions for `g` hold after removing an increasing
factor, represented by adding a positive multiple of `g(t)/(t+h)`.
The elasticity at the first point makes the quotient's derivative positive. -/
theorem remove_increasing_factor {g : ℝ → ℝ} {u v h k : ℝ}
    (hu : 0 < u) (huv : u < v) (hh : 0 < h) (hhk : h < k)
    (hgu : DifferentiableAt ℝ g u) (hgv : DifferentiableAt ℝ g v)
    (hpos : 0 < g u) (hel : g u < u * deriv g u)
    (hsecond : leftHermite g u v < 0) (hthird : 0 ≤ cubicHermite g u v) :
    let f (t : ℝ) := g t + (k - h) * (g t / (t + h))
    leftHermite f u v < 0 ∧ 0 < cubicHermite f u v := by
  let d (t : ℝ) := g t / (t + h)
  have hdu : DifferentiableAt ℝ d u := hgu.div (hasDerivAt_shift h u).differentiableAt
    (add_pos hu hh).ne'
  have hv := hu.trans huv
  have hdv : DifferentiableAt ℝ d v := hgv.div (hasDerivAt_shift h v).differentiableAt
    (add_pos hv hh).ne'
  have hdpos : 0 < deriv d u := by
    rw [show deriv d u = (deriv g u * (u + h) - g u * 1) / (u + h)^2 from
      (hgu.hasDerivAt.div (hasDerivAt_shift h u) (add_pos hu hh).ne').deriv]
    have hgu' := pos_of_mul_pos_right (hpos.trans hel) hu.le
    exact div_pos (by nlinarith only [hel, mul_pos hgu' hh]) (sq_pos_of_pos (add_pos hu hh))
  have hdata := shifted_product_hermite (h := h) huv hdu hdv
  have hreplace : (fun t ↦ (t + h) * d t) =ᶠ[𝓝 u] g := by
    filter_upwards [Ioi_mem_nhds hu] with t ht
    change (t + h) * (g t / (t + h)) = g t
    field_simp [(add_pos ht hh).ne']
  have hreplace' : (fun t ↦ (t + h) * d t) =ᶠ[𝓝 v] g := by
    filter_upwards [Ioi_mem_nhds hv] with t ht
    change (t + h) * (g t / (t + h)) = g t
    field_simp [(add_pos ht hh).ne']
  have huEq : (u + h) * d u = g u := hreplace.eq_of_nhds
  have hvEq : (v + h) * d v = g v := hreplace'.eq_of_nhds
  have h₂ : leftHermite g u v = (v + h) * leftHermite d u v + deriv d u := by
    simpa only [leftHermite, huEq, hvEq, hreplace.deriv_eq] using
      hdata.1
  have h₃ : cubicHermite g u v = (v + h) * cubicHermite d u v + leftHermite d u v := by
    simpa only [cubicHermite, huEq, hvEq, hreplace.deriv_eq,
      hreplace'.deriv_eq] using hdata.2
  have hneg : leftHermite d u v < 0 := by
    apply Left.neg_of_mul_neg_right _ (add_pos hv hh).le
    linarith only [h₂, hsecond, hdpos]
  have hpositive : 0 < cubicHermite d u v := by
    apply pos_of_mul_pos_right _ (add_pos hv hh).le
    linarith only [h₃, hthird, hneg]
  obtain ⟨hleft, hcubic⟩ := shifted_sum_hermite (c := k - h) hgu hgv hdu hdv
  constructor
  · rw [hleft]
    exact add_neg hsecond (mul_neg_of_pos_of_neg (sub_pos.mpr hhk) hneg)
  · rw [hcubic]
    exact add_pos_of_nonneg_of_pos hthird (mul_pos (sub_pos.mpr hhk) hpositive)

/-- The projective quadratic before multiplication by the three increasing factors. -/
def projectiveBase (A D E t : ℝ) : ℝ := t^2 / (A * t^2 + D * t + E)

private theorem projectiveBase_hasDerivAt {A D E t : ℝ} (ht : A * t^2 + D * t + E ≠ 0) :
    HasDerivAt (projectiveBase A D E) (t * (D * t + 2 * E) / (A * t^2 + D * t + E)^2) t := by
  have hnum : HasDerivAt (fun t : ℝ ↦ t^2) (2 * t) t := by
    simpa using (hasDerivAt_id t).pow 2
  have hden : HasDerivAt (fun t : ℝ ↦ A * t^2 + D * t + E) (A * (2 * t) + D) t := by
    simpa only [mul_one] using
      (HasDerivAt.add (hnum.const_mul A) ((hasDerivAt_id t).const_mul D)).add_const E
  convert hnum.div hden ht using 1
  ring

private theorem projective_den_pos {A D E t : ℝ}
    (hA : 0 < A) (hD : 0 ≤ D) (hE : 0 < E) (ht : 0 < t) :
    0 < A * t^2 + D * t + E := by positivity

/-- The exact base third difference has the sign of `A * u * v - E`. -/
theorem projectiveBase_cubicHermite {A D E u v : ℝ}
    (hA : 0 < A) (hD : 0 ≤ D) (hE : 0 < E) (hu : 0 < u) (huv : u < v) :
    cubicHermite (projectiveBase A D E) u v =
      (A * u * v - E) * (A * D * u * v + 2 * A * E * (u + v) + D * E) /
        ((A * u^2 + D * u + E)^2 * (A * v^2 + D * v + E)^2) := by
  have hnu := (projective_den_pos hA hD hE hu).ne'
  have hnv := (projective_den_pos hA hD hE (hu.trans huv)).ne'
  unfold cubicHermite
  rw [(projectiveBase_hasDerivAt hnu).deriv, (projectiveBase_hasDerivAt hnv).deriv]
  unfold projectiveBase
  generalize hdu : A * u^2 + D * u + E = dU at hnu ⊢
  generalize hdv : A * v^2 + D * v + E = dV at hnv ⊢
  field_simp [hnu, hnv, (sub_pos.mpr huv).ne']
  subst dU
  subst dV
  ring

/-- When `A * u * v ≤ E`, the base quotient has elasticity exceeding
one at the earlier node. -/
theorem projectiveBase_elastic_at_first {A D E u v : ℝ}
    (hA : 0 < A) (hD : 0 ≤ D) (hE : 0 < E) (hu : 0 < u) (huv : u < v)
    (hlim : A * u * v ≤ E) :
    0 < projectiveBase A D E u ∧ projectiveBase A D E u < u * deriv (projectiveBase A D E) u := by
  have hden := projective_den_pos hA hD hE hu
  have hbd : A * u^2 < E := by
    rw [pow_two, ← mul_assoc]
    exact (mul_lt_mul_of_pos_left huv (mul_pos hA hu)).trans_le hlim
  refine ⟨div_pos (sq_pos_of_pos hu) hden, ?_⟩
  rw [(projectiveBase_hasDerivAt hden.ne').deriv, projectiveBase, ← mul_div_assoc]
  apply (div_lt_div_iff₀ hden (sq_pos_of_pos hden)).mpr
  nlinarith only [mul_pos (mul_pos (sq_pos_of_pos hu) hden) (sub_pos.mpr hbd)]

/-- Multiply a function by a finite sequence of projective factors `(t+h)/(t+k)`. -/
def projectiveFactors : List (ℝ × ℝ) → (ℝ → ℝ) → ℝ → ℝ
  | [], f => f
  | (h, k) :: fs, f => fun t ↦ ((t + h) / (t + k)) * projectiveFactors fs f t

private theorem projectiveFactor_at {h k t : ℝ} (ht : 0 < t) (hh : 0 < h) (hhk : h < k) :
    HasDerivAt (fun x ↦ (x + h) / (x + k)) ((k - h) / (t + k)^2) t := by
  have h := (hasDerivAt_shift h t).div (hasDerivAt_shift k t) (add_pos ht (hh.trans hhk)).ne'
  convert h using 1
  ring

private theorem projectiveFactors_elastic {fs : List (ℝ × ℝ)} {f : ℝ → ℝ} {t : ℝ}
    (hfs : ∀ p ∈ fs, 0 < p.1 ∧ p.1 < p.2) (ht : 0 < t)
    (hf : DifferentiableAt ℝ f t) (hpos : 0 < f t) (hel : f t < t * deriv f t) :
    let g := projectiveFactors fs f
    DifferentiableAt ℝ g t ∧ 0 < g t ∧ g t < t * deriv g t := by
  induction fs with
  | nil => exact ⟨hf, hpos, hel⟩
  | cons p fs ih =>
    obtain ⟨h, k⟩ := p
    obtain ⟨hh, hhk⟩ := hfs (h, k) (by simp)
    obtain ⟨hd, hp, he⟩ := ih (fun p hp ↦ hfs p (List.mem_cons_of_mem _ hp))
    let g := projectiveFactors fs f
    change DifferentiableAt ℝ (fun x ↦ ((x + h) / (x + k)) * g x) t ∧
      0 < ((t + h) / (t + k)) * g t ∧
      ((t + h) / (t + k)) * g t < t * deriv (fun x ↦ ((x + h) / (x + k)) * g x) t
    have hfac := projectiveFactor_at (t := t) ht hh hhk
    have hder : HasDerivAt (fun x ↦ ((x + h) / (x + k)) * g x)
        (((k - h) / (t + k)^2) * g t + ((t + h) / (t + k)) * deriv g t) t :=
      hfac.mul hd.hasDerivAt
    have hratio := div_pos (add_pos ht hh) (add_pos ht (hh.trans hhk))
    have hratio' := div_pos (sub_pos.mpr hhk) (sq_pos_of_pos (add_pos ht (hh.trans hhk)))
    refine ⟨hder.differentiableAt, mul_pos hratio hp, ?_⟩
    rw [hder.deriv]
    change g t < t * deriv g t at he
    change 0 < g t at hp
    change 0 < (t + h) / (t + k) at hratio
    change 0 < (k - h) / (t + k)^2 at hratio'
    have hmul := mul_lt_mul_of_pos_left he hratio
    nlinarith only [hmul, mul_pos ht (mul_pos hratio' hp)]

private theorem projectiveFactors_differentiableAt {fs : List (ℝ × ℝ)} {f : ℝ → ℝ} {t : ℝ}
    (hfs : ∀ p ∈ fs, 0 < p.1 ∧ p.1 < p.2) (ht : 0 < t) (hf : DifferentiableAt ℝ f t) :
    DifferentiableAt ℝ (projectiveFactors fs f) t := by
  induction fs with
  | nil => exact hf
  | cons p fs ih =>
    obtain ⟨hh, hhk⟩ := hfs p (by simp)
    exact (projectiveFactor_at ht hh hhk).differentiableAt.mul
      (ih fun p hp ↦ hfs p (List.mem_cons_of_mem _ hp))

/-- Remove all increasing factors from the two Hermite signs. The strict
first-node elasticity of the base function is preserved by every partial product. -/
theorem remove_projectiveFactors {fs : List (ℝ × ℝ)} {f : ℝ → ℝ} {u v : ℝ}
    (hfs : ∀ p ∈ fs, 0 < p.1 ∧ p.1 < p.2) (hu : 0 < u) (huv : u < v)
    (hfu : DifferentiableAt ℝ f u) (hfv : DifferentiableAt ℝ f v)
    (hfpos : 0 < f u) (hfel : f u < u * deriv f u)
    (hsecond : leftHermite (projectiveFactors fs f) u v < 0)
    (hthird : 0 ≤ cubicHermite (projectiveFactors fs f) u v) (hne : fs ≠ []) :
    0 < cubicHermite f u v := by
  induction fs with
  | nil => exact (hne rfl).elim
  | cons p fs ih =>
    obtain ⟨h, k⟩ := p
    obtain ⟨hh, hhk⟩ := hfs (h, k) (by simp)
    let g := projectiveFactors ((h, k) :: fs) f
    let d := projectiveFactors fs f
    obtain ⟨hgu, hgp, hge⟩ := projectiveFactors_elastic hfs hu hfu hfpos hfel
    have hgv := projectiveFactors_differentiableAt hfs (hu.trans huv) hfv
    obtain ⟨hl, hc⟩ := remove_increasing_factor hu huv hh hhk hgu hgv hgp hge hsecond hthird
    let drop (t : ℝ) := g t + (k - h) * (g t / (t + h))
    have heq {x : ℝ} (hx : 0 < x) : drop =ᶠ[𝓝 x] d := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      change ((t + h) / (t + k)) * d t + (k - h) * (((t + h) / (t + k)) * d t / (t + h)) = d t
      field_simp [(add_pos ht hh).ne', (add_pos ht (hh.trans hhk)).ne']
      ring
    have heu := heq hu
    have hev := heq (hu.trans huv)
    change leftHermite drop u v < 0 at hl
    change 0 < cubicHermite drop u v at hc
    unfold leftHermite at hl
    rw [heu.eq_of_nhds, hev.eq_of_nhds, heu.deriv_eq] at hl
    unfold cubicHermite at hc
    rw [heu.eq_of_nhds, hev.eq_of_nhds, heu.deriv_eq, hev.deriv_eq] at hc
    by_cases hnil : fs = []
    · subst fs
      exact hc
    · exact ih (fun p hp ↦ hfs p (List.mem_cons_of_mem _ hp)) hl hc.le hnil

/-- Negative second and nonnegative third Hermite differences after any
nonempty sequence of increasing projective factors force `E < A * u * v`. -/
theorem projectiveBase_price {A D E u v : ℝ} (hA : 0 < A) (hD : 0 ≤ D) (hE : 0 < E)
    (hu : 0 < u) (huv : u < v) {fs : List (ℝ × ℝ)} (hne : fs ≠ [])
    (hfs : ∀ p ∈ fs, 0 < p.1 ∧ p.1 < p.2)
    (hsecond : leftHermite (projectiveFactors fs (projectiveBase A D E)) u v < 0)
    (hthird : 0 ≤ cubicHermite (projectiveFactors fs (projectiveBase A D E)) u v) : E < A * u * v := by
  by_contra! hlim
  have hv := hu.trans huv
  have hdu := projective_den_pos hA hD hE hu
  have hdv := projective_den_pos hA hD hE hv
  obtain ⟨hp, he⟩ := projectiveBase_elastic_at_first hA hD hE hu huv hlim
  have hc := remove_projectiveFactors hfs hu huv (projectiveBase_hasDerivAt hdu.ne').differentiableAt
    (projectiveBase_hasDerivAt hdv.ne').differentiableAt hp he hsecond hthird hne
  rw [projectiveBase_cubicHermite hA hD hE hu huv] at hc
  have hnonneg : 0 ≤ A * D * u * v + 2 * A * E * (u + v) + D * E := by positivity
  exact hc.not_ge (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hlim) hnonneg) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Two contacts with one concave quadratic fix the signs of the second
and third differences of a projective product. -/
theorem projectiveFactors_hermite_of_quadratic_contacts {f : ℝ → ℝ} {u v p q k : ℝ}
    (hu : 0 < u) (huv : u < v) (hk : 0 < k)
    (hfd : ∀ x ∈ ({u, v} : Set ℝ), DifferentiableAt ℝ f x)
    {fs : List (ℝ × ℝ)} (hfs : ∀ p ∈ fs, 0 < p.1 ∧ p.1 < p.2)
    (hcontact : ∀ x ∈ ({u, v} : Set ℝ),
      let g := projectiveFactors fs f
      g x = k * (x - p) * (q - x) ∧ ∀ᶠ t in 𝓝 x, k * (t - p) * (q - t) ≤ g t) :
    leftHermite (projectiveFactors fs f) u v < 0 ∧ 0 ≤ cubicHermite (projectiveFactors fs f) u v := by
  let g := projectiveFactors fs f
  let P (t : ℝ) := k * (t - p) * (q - t)
  have hPd (t : ℝ) : HasDerivAt P (k * (p + q - 2 * t)) t := by
    have h := (((hasDerivAt_id t).sub_const p).mul ((hasDerivAt_id t).const_sub q)).const_mul k
    convert h using 1
    · funext y
      dsimp [P, Pi.mul_apply]
      ring
    · dsimp
      ring
  have hag (x : ℝ) (hx : 0 < x) (hxuv : x ∈ ({u, v} : Set ℝ)) :
      g x = P x ∧ deriv g x = k * (p + q - 2 * x) := by
    obtain ⟨heq, hnear⟩ := hcontact x hxuv
    change g x = P x at heq
    have hdg := projectiveFactors_differentiableAt hfs hx (hfd x hxuv)
    have hmin : IsLocalMin (fun t ↦ g t - P t) x := by
      filter_upwards [hnear] with t ht
      change g x - P x ≤ g t - P t
      rw [heq, sub_self]
      exact sub_nonneg.mpr ht
    have hd := hmin.hasDerivAt_eq_zero (hdg.hasDerivAt.sub (hPd x))
    exact ⟨heq, by linarith only [hd]⟩
  obtain ⟨hgu, hdu⟩ := hag u hu (by simp)
  obtain ⟨hgv, hdv⟩ := hag v (hu.trans huv) (by simp)
  have hleft : leftHermite g u v = -k := by
    rw [leftHermite, hgu, hgv, hdu]
    dsimp only [P]
    field_simp [(sub_pos.mpr huv).ne']
    ring
  have hcub : cubicHermite g u v = 0 := by
    rw [cubicHermite, hgu, hgv, hdu, hdv]
    dsimp only [P]
    field_simp [(sub_pos.mpr huv).ne']
    ring
  refine ⟨?_, ?_⟩
  · change leftHermite g u v < 0
    rw [hleft]
    exact neg_lt_zero.mpr hk
  · change 0 ≤ cubicHermite g u v
    rw [hcub]

/-- Touching the same concave quadratic at both projective nodes supplies
the two Hermite signs needed to compare the ordinary width prices. -/
theorem projectiveBase_price_of_quadratic_contacts {A D E u v p q k : ℝ}
    (hA : 0 < A) (hD : 0 ≤ D) (hE : 0 < E) (hu : 0 < u) (huv : u < v) (hk : 0 < k)
    {fs : List (ℝ × ℝ)} (hne : fs ≠ []) (hfs : ∀ p ∈ fs, 0 < p.1 ∧ p.1 < p.2)
    (hcontact : ∀ x ∈ ({u, v} : Set ℝ),
      let g := projectiveFactors fs (projectiveBase A D E)
      g x = k * (x - p) * (q - x) ∧ ∀ᶠ t in 𝓝 x, k * (t - p) * (q - t) ≤ g t) :
    E < A * u * v := by
  have hfd (x : ℝ) (hx : x ∈ ({u, v} : Set ℝ)) : DifferentiableAt ℝ (projectiveBase A D E) x := by
    have hx' : x = u ∨ x = v := by simpa using hx
    have hpos : 0 < x := hx'.elim (fun he ↦ he ▸ hu) (fun he ↦ he ▸ hu.trans huv)
    exact (projectiveBase_hasDerivAt (projective_den_pos hA hD hE hpos).ne').differentiableAt
  obtain ⟨hl, hc⟩ := projectiveFactors_hermite_of_quadratic_contacts hu huv hk hfd hfs hcontact
  exact projectiveBase_price hA hD hE hu huv hne hfs hl hc

end

end SPR.N7
