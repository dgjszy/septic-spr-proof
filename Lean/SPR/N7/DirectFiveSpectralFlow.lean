import SPR.N7.DirectFiveBase
import SPR.N7.DirectFiveMonotone
import SPR.N7.DirectFiveRootWindow

/-!
# The two spectra on the fixed-head path

This module fixes the original ordinary width and the four lower and
upper contacts. The head value is unchanged along the path. Below the
last moving root, the lower spectrum keeps its nonnegativity above the
head by monotonicity of the relative ratio. Beyond the moving root it
has the correct sign from the strict cubic root window.
-/

namespace SPR.N7

open Polynomial Set

/-- The fixed coordinates and width of the physical direct chart. -/
structure DirectFiveGeometry where
  f : ℝ
  u : ℝ
  v : ℝ
  a : ℝ
  b : ℝ
  width : ℝ[X]
  head_pos : 0 < f
  head_before : f < u
  upper_order : u < v
  contact_gap : v < a
  lower_order : a < b
  width_degree : width.natDegree ≤ 3
  width_coeff_nonneg : ∀ i, 0 ≤ width.coeff i
  width_pos : ∀ t : ℝ, 0 < t → 0 < width.eval t

namespace DirectFiveGeometry

variable (F : DirectFiveGeometry)

/-- The Hermite jets of the fixed ordinary-width base. -/
noncomputable def jets : DirectFiveJets :=
  directFiveBaseJets F.width F.u F.v F.a F.b

/-- The two fixed upper contact factors before squaring. -/
def earlyProduct (t : ℝ) : ℝ := (t - F.u) * (t - F.v)

/-- The lower spectral value with the transported ordinary width. -/
noncomputable def lowerValue (w β t : ℝ) : ℝ :=
  DirectFiveJets.outer w β t * F.earlyProduct t ^ 2 -
    t * F.width.eval t * (F.jets.curve w β).eval t

private theorem a_pos : 0 < F.a :=
  F.head_pos.trans (F.head_before.trans (F.upper_order.trans F.contact_gap))

private theorem width_eval_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ F.width.eval t := by
  rcases ht.eq_or_lt with h | h
  · rw [← h, ← coeff_zero_eq_eval_zero]
    exact F.width_coeff_nonneg 0
  · exact (F.width_pos t h).le

/-- The double-contact factor is nonzero at the fixed head. -/
theorem head_doubleContact_ne : F.jets.doubleContact.eval F.f ≠ 0 := by
  have hfa := F.head_before.trans (F.upper_order.trans F.contact_gap)
  simpa only [jets, DirectFiveJets.doubleContact, directFiveBaseJets,
    eval_mul, eval_sub, eval_C, eval_X] using
    mul_ne_zero (sub_ne_zero.mpr hfa.ne) (sub_ne_zero.mpr (hfa.trans F.lower_order).ne)

/-- The two lower-contact values of the cubic are strictly positive for
every last root to their right and nonnegative negative-root shift. -/
theorem curve_eval_lower_pos {w β : ℝ} (hw : F.b < w) (hβ : 0 ≤ β) :
    0 < (F.jets.curve w β).eval F.a ∧ 0 < (F.jets.curve w β).eval F.b := by
  have hb := F.a_pos.trans F.lower_order
  have βpos (t : ℝ) (ht : 0 < t) : 0 < t + β := add_pos_of_pos_of_nonneg ht hβ
  have hbase (t : ℝ) (ht : F.v < t) : 0 < fiveBase F.width F.u F.v t := by
    have ht' := F.head_pos.trans (F.head_before.trans (F.upper_order.trans ht))
    exact div_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr (F.upper_order.trans ht)))
      (sq_pos_of_pos (sub_pos.mpr ht))) (mul_pos ht' (F.width_pos t ht'))
  unfold jets DirectFiveJets.curve
  dsimp only [directFiveBaseJets]
  let yₐ := (w - F.a) ^ 2 * ((F.a + β) * fiveBase F.width F.u F.v F.a)
  let yᵦ := (w - F.b) ^ 2 * ((F.b + β) * fiveBase F.width F.u F.v F.b)
  obtain ⟨ha, _, hB, _⟩ := directHermite_jets F.lower_order.ne yₐ yᵦ
    ((w - F.a) ^ 2 * ((F.a + β) * deriv (fiveBase F.width F.u F.v) F.a +
      fiveBase F.width F.u F.v F.a) - 2 * (w - F.a) * ((F.a + β) * fiveBase F.width F.u F.v F.a))
    ((w - F.b) ^ 2 * ((F.b + β) * deriv (fiveBase F.width F.u F.v) F.b +
      fiveBase F.width F.u F.v F.b) - 2 * (w - F.b) * ((F.b + β) * fiveBase F.width F.u F.v F.b))
  rw [ha, hB]
  exact ⟨mul_pos (sq_pos_of_pos (sub_pos.mpr (F.lower_order.trans hw)))
    (mul_pos (βpos _ F.a_pos) (hbase _ F.contact_gap)),
    mul_pos (sq_pos_of_pos (sub_pos.mpr hw))
      (mul_pos (βpos _ hb) (hbase _ (F.contact_gap.trans F.lower_order)))⟩

/-- At either an interior parameter or a weak last-root limit, the
physical head equation and two strict upper tests recover the full
three-root factorization. -/
theorem curve_factor {p w β : ℝ} (hp : 0 < p) (hw : F.b < w) (hβ : 0 ≤ β)
    (hlevel : (F.jets.curve w β).eval F.f = p * DirectFiveJets.outer w β F.f)
    (hU : (F.jets.curve w β).eval F.u < 0) (hV : (F.jets.curve w β).eval F.v < 0)
    (hW : (F.jets.curve w β).eval w ≤ 0) :
    ∃ c₁ c₂ c₃ : ℝ, c₁ ∈ Ioo F.f F.u ∧ c₂ ∈ Ioo F.v F.a ∧ c₃ ∈ Ioc F.b w ∧
      0 < F.jets.gain w β ∧
      ∀ t, (F.jets.curve w β).eval t = F.jets.gain w β * ((c₁ - t) * (c₂ - t) * (c₃ - t)) := by
  have hfw : F.f < w := F.head_before.trans (F.upper_order.trans
    (F.contact_gap.trans (F.lower_order.trans hw)))
  have hf : 0 < (F.jets.curve w β).eval F.f := by
    rw [hlevel]
    exact mul_pos hp (mul_pos (sq_pos_of_pos (sub_pos.mpr hfw))
      (add_pos_of_pos_of_nonneg F.head_pos hβ))
  obtain ⟨ha, hb⟩ := F.curve_eval_lower_pos hw hβ
  exact cubic_direct_root_windows (directHermite_degree _ _ _ _ _ _)
    F.head_before F.upper_order F.contact_gap F.lower_order hw hf hU hV ha hb hW

/-- The last-root collision has negative gain for the same fixed geometry. -/
theorem collision_neg {β : ℝ} (hβ : 0 ≤ β) : F.jets.gain F.b β < 0 :=
  directFiveBaseJets_collision F.width_degree F.width_coeff_nonneg
    (F.head_pos.trans F.head_before) F.upper_order F.contact_gap F.lower_order hβ
    (F.width_pos _ F.a_pos)

/-- With the head and the three root windows fixed, the lower spectrum
is nonnegative at every frequency on or beyond the last moving root. -/
theorem lowerValue_nonneg_tail {p w β : ℝ} (hp : 0 < p) (hw : F.b < w) (hβ : 0 ≤ β)
    (hlevel : (F.jets.curve w β).eval F.f = p * DirectFiveJets.outer w β F.f)
    (hU : (F.jets.curve w β).eval F.u < 0) (hV : (F.jets.curve w β).eval F.v < 0)
    (hW : (F.jets.curve w β).eval w ≤ 0) {t : ℝ} (ht : w ≤ t) :
    0 ≤ F.lowerValue w β t := by
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hg, he⟩ := F.curve_factor hp hw hβ hlevel hU hV hW
  have hw' := F.a_pos.trans (F.lower_order.trans hw)
  have ht' := hw'.le.trans ht
  have h₁ : c₁ ≤ t := (hc₁.2.trans (F.upper_order.trans F.contact_gap)).le.trans
    ((F.lower_order.trans hw).le.trans ht)
  have h₂ : c₂ ≤ t := (hc₂.2.trans (F.lower_order.trans hw)).le.trans ht
  have h₃ : c₃ ≤ t := hc₃.2.trans ht
  have hP : (F.jets.curve w β).eval t ≤ 0 := by
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos hg.le (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h₁) (sub_nonpos.mpr h₂))
      (sub_nonpos.mpr h₃))
  exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg ht' (F.width_eval_nonneg ht')) hP).trans (mul_nonneg
    (mul_nonneg (sq_nonneg (w - t)) (add_nonneg ht' hβ)) (sq_nonneg (F.earlyProduct t))))

/-- Below the last root, moving left along a regular interval can
only increase the lower spectrum divided by the outer factor. -/
theorem lowerValue_relative_le {p x y t : ℝ} (hxy : x ≤ y) (hft : F.f ≤ t) (htx : t < x)
    (h : ∀ w ∈ Icc x y, F.jets.RegularHead F.f p w) :
    F.lowerValue y (F.jets.headShift F.f p y) t /
        DirectFiveJets.outer y (F.jets.headShift F.f p y) t ≤
      F.lowerValue x (F.jets.headShift F.f p x) t /
        DirectFiveJets.outer x (F.jets.headShift F.f p x) t := by
  have ht := F.head_pos.le.trans hft
  have hm := F.jets.relative_monoOn (convex_Icc x y) h F.lower_order.ne
    F.head_pos F.head_doubleContact_ne hft (fun _ hw ↦ htx.trans_le hw.1)
  have hrel := hm ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  have he {w : ℝ} (hw : w ∈ Icc x y) :
      F.lowerValue w (F.jets.headShift F.f p w) t /
          DirectFiveJets.outer w (F.jets.headShift F.f p w) t =
        F.earlyProduct t ^ 2 - t * F.width.eval t * F.jets.relative F.f p t w := by
    have hW := (htx.trans_le hw.1).ne'
    have hb := (add_pos_of_nonneg_of_pos ht (h w hw).shift_pos).ne'
    unfold lowerValue DirectFiveJets.relative DirectFiveJets.outer
    field_simp [sub_ne_zero.mpr hW, hb]
  rw [he (show y ∈ Icc x y from ⟨hxy, le_rfl⟩), he (show x ∈ Icc x y from ⟨le_rfl, hxy⟩)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hrel (mul_nonneg ht (F.width_eval_nonneg ht))) _

end DirectFiveGeometry
end SPR.N7
