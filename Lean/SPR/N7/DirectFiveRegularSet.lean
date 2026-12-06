import SPR.N7.DirectFiveSpectralFlow
import SPR.N7.DirectFiveInterval

/-!
# The open interval condition for the physical transport

Continuity of the interpolant and compactness of the closed head band
give an open condition on the last-root coordinate. In this set the
fixed-head branch is regular and both partial gains are positive.
-/

namespace SPR.N7

open Polynomial Set Filter

namespace DirectFiveJets

variable (J : DirectFiveJets) {α : Type*} [TopologicalSpace α]

/-- The cubic evaluated at a moving test frequency is continuous in both
parameters and in that frequency. -/
theorem continuous_curve_eval {w β t : α → ℝ} (hw : Continuous w) (hβ : Continuous β)
    (ht : Continuous t) : Continuous (fun z ↦ (J.curve (w z) (β z)).eval (t z)) := by
  unfold curve
  apply continuous_directHermite_eval J.a J.b _ _ _ _ ht <;> fun_prop

/-- The gain is jointly continuous in both parameters. -/
theorem continuous_gain {w β : α → ℝ} (hw : Continuous w) (hβ : Continuous β) :
    Continuous (fun z ↦ J.gain (w z) (β z)) := by
  unfold gain curve
  apply Continuous.neg
  apply continuous_directHermite_readout (lcoeff ℝ 3) J.a J.b <;> fun_prop

end DirectFiveJets

namespace DirectFiveGeometry

variable (F : DirectFiveGeometry)

/-- The physical lower spectral value depends continuously on parameters
and squared frequency. -/
theorem continuous_lowerValue {α : Type*} [TopologicalSpace α]
    {w β t : α → ℝ} (hw : Continuous w) (hβ : Continuous β) (ht : Continuous t) :
    Continuous (fun z ↦ F.lowerValue (w z) (β z) (t z)) := by
  have he := F.jets.continuous_curve_eval hw hβ ht
  have hV : Continuous (fun z ↦ F.width.eval (t z)) := F.width.continuous.comp ht
  unfold lowerValue DirectFiveJets.outer earlyProduct
  fun_prop

/-- The last-root coordinates for which all strict interior signs and
the lower head-band positivity hold on the explicit head branch. -/
noncomputable def regularSet (p : ℝ) : Set ℝ :=
  {w | let β := F.jets.headShift F.f p w
       F.b < w ∧ F.jets.headCoefficient F.f p w ≠ 0 ∧ 0 < β ∧
       (F.jets.curve w β).eval F.u < 0 ∧ (F.jets.curve w β).eval F.v < 0 ∧
       (F.jets.curve w β).eval w < 0 ∧
       ∀ t ∈ Icc (0 : ℝ) F.f, 0 < F.lowerValue w β t}

set_option maxHeartbeats 700000 in
-- The joint continuity proof unfolds the nested product coordinates.
/-- The entire head-band condition is open, along with the finitely many
strict cubic tests. -/
theorem isOpen_regularSet (p : ℝ) : IsOpen (F.regularSet p) := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  let B := F.jets.headShift F.f p
  obtain ⟨hb, hc, hβ, hu, hv, hl, hlow⟩ := hw
  have hD := (F.jets.differentiable_headCoefficient F.f p w).continuousAt
  have hB : ContinuousAt B w := (F.jets.differentiableAt_headShift hc).continuousAt
  have he {t : ℝ → ℝ} (ht : ContinuousAt t w) :
      ContinuousAt (fun s ↦ (F.jets.curve s (B s)).eval (t s)) w := by
    have hC := F.jets.continuous_curve_eval (α := ℝ × ℝ × ℝ)
      continuous_fst continuous_snd.fst continuous_snd.snd
    exact hC.continuousAt.comp (continuousAt_id.prodMk (hB.prodMk ht))
  have hf : ∀ᶠ s in nhds w, ∀ t ∈ Icc (0 : ℝ) F.f, 0 < F.lowerValue s (B s) t := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hC := F.continuous_lowerValue (α := ℝ × ℝ × ℝ)
      continuous_fst continuous_snd.fst continuous_snd.snd
    have hb' : ContinuousAt (fun x : ℝ × ℝ ↦ B x.1) (w, t) :=
      (show ContinuousAt B (w, t).1 from hB).comp
        (continuous_fst.continuousAt (x := (w, t)))
    have hp : ContinuousAt (fun z : ℝ × ℝ ↦ (z.1, B z.1, z.2)) (w, t) :=
      continuous_fst.continuousAt.prodMk (hb'.prodMk continuous_snd.continuousAt)
    have hC' : ContinuousAt (fun z : ℝ × ℝ × ℝ ↦ F.lowerValue z.1 z.2.1 z.2.2)
        (w, B w, t) := hC.continuousAt
    have hv : ContinuousAt (fun z : ℝ × ℝ ↦ F.lowerValue z.1 (B z.1) z.2) (w, t) :=
      hC'.comp' (f := fun z : ℝ × ℝ ↦ (z.1, B z.1, z.2)) (x := (w, t)) hp
    exact continuousAt_const.eventually_lt hv (hlow t ht)
  filter_upwards [Ioi_mem_nhds hb, hD.eventually_ne hc, continuousAt_const.eventually_lt hB hβ,
    (he continuousAt_const).eventually_lt continuousAt_const hu,
    (he continuousAt_const).eventually_lt continuousAt_const hv,
    (he continuousAt_id).eventually_lt continuousAt_const hl, hf] with s hs hcs hβs hus hvs hls hfs
  exact ⟨hs, hcs, hβs, hus, hvs, hls, hfs⟩

/-- On the explicit head level, the strict test at the moving root and
the weak-closed root windows imply both gain partials are positive. -/
theorem regularHead_of_signs {p w : ℝ} (hp : 0 < p) (hb : F.b < w)
    (hc : F.jets.headCoefficient F.f p w ≠ 0) (hβ : 0 < F.jets.headShift F.f p w)
    (hu : (F.jets.curve w (F.jets.headShift F.f p w)).eval F.u < 0)
    (hv : (F.jets.curve w (F.jets.headShift F.f p w)).eval F.v < 0)
    (hw : (F.jets.curve w (F.jets.headShift F.f p w)).eval w < 0) :
    F.jets.RegularHead F.f p w := by
  let J := F.jets
  let β := J.headShift F.f p w
  have hfa := F.head_before.trans (F.upper_order.trans F.contact_gap)
  have hfb := hfa.trans F.lower_order
  have hab : J.a < J.b := F.lower_order
  have hβf : -β < F.f := (neg_lt_zero.mpr hβ).trans F.head_pos
  have h₁ : w ≠ J.a := (hab.trans hb).ne'
  have h₂ : w ≠ J.b := hb.ne'
  have h₃ : -β ≠ J.a := (hβf.trans hfa).ne
  have h₄ : -β ≠ J.b := (hβf.trans hfb).ne
  have hlevel := J.curve_headShift_level hc
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hk, he⟩ := F.curve_factor hp hb hβ.le hlevel hu hv hw.le
  have hn (s : ℝ) (ha : s ≠ J.a) (hb : s ≠ J.b) : J.doubleContact.eval s ≠ 0 := by
    simpa only [DirectFiveJets.doubleContact, eval_mul, eval_sub, eval_X, eval_C] using
      mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)
  refine ⟨hfb.trans hb, hβ, hc, ?_, ?_⟩
  · rw [J.shiftGain_eq hab.ne h₃ h₄, he]
    have hr₁ := hβf.trans hc₁.1
    have hr₂ := hβf.trans (F.head_before.trans (F.upper_order.trans hc₂.1))
    have hr₃ := hβf.trans (hfb.trans hc₃.1)
    exact div_pos (mul_pos hk (mul_pos (mul_pos (sub_pos.mpr hr₁)
      (sub_pos.mpr hr₂)) (sub_pos.mpr hr₃))) (sq_pos_of_ne_zero (hn _ h₃ h₄))
  · rw [J.lastGain_eq hab.ne h₁ h₂]
    exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num) hw))
      (sq_pos_of_ne_zero (hn _ h₁ h₂))

/-- Every point in the open physical continuation set is regular. -/
theorem regularHead_of_mem {p w : ℝ} (hp : 0 < p) (h : w ∈ F.regularSet p) :
    F.jets.RegularHead F.f p w := by
  obtain ⟨hb, hc, hβ, hu, hv, hw, _⟩ := h
  exact F.regularHead_of_signs hp hb hc hβ hu hv hw

end DirectFiveGeometry
end SPR.N7
