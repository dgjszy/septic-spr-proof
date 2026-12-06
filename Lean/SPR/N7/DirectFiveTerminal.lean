import SPR.N7.DirectFiveRegularSet
import SPR.N7.DirectFiveLastWindow

/-!
# Terminal parameters of the fixed-head transport

The regular component has a finite left endpoint. Monotonicity keeps the
two strict upper readings and the lower spectrum above the head. The
two collision estimates exclude both ways of losing the strict last
root window. The remaining exits are zero shift or a new lower zero.
-/

namespace SPR.N7.DirectFiveGeometry

open Polynomial Set Filter

variable (F : DirectFiveGeometry)

/-- A terminal configuration reached with the same head level and fixed
physical width shape. -/
structure Terminal (p w₀ : ℝ) where
  w : ℝ
  shift : ℝ
  last_after : F.b < w
  last_le_start : w ≤ w₀
  shift_nonneg : 0 ≤ shift
  head_level : (F.jets.curve w shift).eval F.f = p * DirectFiveJets.outer w shift F.f
  early_neg : (F.jets.curve w shift).eval F.u < 0
  late_neg : (F.jets.curve w shift).eval F.v < 0
  last_neg : (F.jets.curve w shift).eval w < 0
  gain_pos : 0 < F.jets.gain w shift
  gain_le_start : F.jets.gain w shift ≤ F.jets.gain w₀ (F.jets.headShift F.f p w₀)
  lower_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ F.lowerValue w shift t
  stopped : shift = 0 ∨ ∃ t ∈ Ioo (0 : ℝ) F.f, F.lowerValue w shift t = 0

set_option maxHeartbeats 1000000 in
-- Composition with the pair of parameter limits unfolds the physical chart.
/-- From a regular starting position with a globally weak lower spectrum,
the fixed-head path reaches a terminal configuration while preserving
the gain bounds, the entire positive axis and the strict root windows. -/
theorem exists_terminal {p w₀ : ℝ} (hp : 0 < p) (h₀ : w₀ ∈ F.regularSet p)
    (hlow₀ : ∀ t : ℝ, 0 ≤ t → 0 ≤ F.lowerValue w₀ (F.jets.headShift F.f p w₀) t) :
    Nonempty (F.Terminal p w₀) := by
  let J := F.jets
  let B := J.headShift F.f p
  have hG : F.regularSet p ⊆ Ioi F.b := fun _ h ↦ h.1
  obtain ⟨w, hbw, hww, hreg, hnot⟩ :=
    exists_left_transport_endpoint (F.isOpen_regularSet p) h₀ hG
  have hR (s : ℝ) (hs : s ∈ Ioc w w₀) := F.regularHead_of_mem hp (hreg hs)
  have mono := J.shift_gain_strictMonoOn (convex_Ioc w w₀) hR
    F.lower_order.ne F.head_pos F.head_doubleContact_ne
  obtain ⟨β, hβ, hlim⟩ := exists_monotone_transport_limit hww mono.1.monotoneOn
    (fun s hs ↦ (hR s hs).shift_pos.le)
  let N := nhdsWithin w (Ioi w)
  have hI : ∀ᶠ s in N, s ∈ Ioc w w₀ := by
    filter_upwards [Ioo_mem_nhdsGT hww] with s hs
    exact ⟨hs.1, hs.2.le⟩
  have hid : Tendsto (fun s : ℝ ↦ s) N (nhds w) := continuousAt_id.continuousWithinAt
  have hpair : Tendsto (fun s : ℝ ↦ (s, B s)) N (nhds (w, β)) := hid.prodMk_nhds hlim
  have hread {g : ℝ × ℝ → ℝ} (hc : Continuous g) :
      Tendsto (fun s ↦ g (s, B s)) N (nhds (g (w, β))) := by
    have h : Tendsto g (nhds (w, β)) (nhds (g (w, β))) := hc.continuousAt
    exact h.comp hpair
  have hEval {t : ℝ → ℝ} (ht : Continuous t) :
      Tendsto (fun s ↦ (J.curve s (B s)).eval (t s)) N (nhds ((J.curve w β).eval (t w))) := by
    have h : Continuous (fun q : ℝ × ℝ ↦ (J.curve q.1 q.2).eval (t q.1)) :=
      J.continuous_curve_eval continuous_fst continuous_snd (ht.comp continuous_fst)
    exact hread h
  have hLower (t : ℝ) :
      Tendsto (fun s ↦ F.lowerValue s (B s) t) N (nhds (F.lowerValue w β t)) := by
    have h : Continuous (fun q : ℝ × ℝ ↦ F.lowerValue q.1 q.2 t) :=
      F.continuous_lowerValue continuous_fst continuous_snd continuous_const
    exact hread h
  have hGain : Tendsto (fun s ↦ J.gain s (B s)) N (nhds (J.gain w β)) := by
    have h : Continuous (fun q : ℝ × ℝ ↦ J.gain q.1 q.2) :=
      J.continuous_gain continuous_fst continuous_snd
    exact hread h
  have hgle : J.gain w β ≤ J.gain w₀ (B w₀) :=
    le_of_tendsto hGain (hI.mono (fun s hs ↦ mono.2.monotoneOn hs ⟨hww, le_rfl⟩ hs.2))
  have hg₀ : 0 ≤ J.gain w β := by
    apply ge_of_tendsto hGain
    filter_upwards [hI] with s hs
    obtain ⟨hb, hc, hbs, hu, hv, hw, _⟩ := hreg hs
    obtain ⟨_, _, _, _, _, _, hg, _⟩ :=
      F.curve_factor hp hb hbs.le (J.curve_headShift_level hc) hu hv hw.le
    exact hg.le
  have hb : F.b < w := by
    apply lt_of_le_of_ne hbw
    intro he
    have hn := F.collision_neg hβ.1
    rw [he] at hn
    exact hn.not_ge hg₀
  have hOut : Tendsto (fun s ↦ DirectFiveJets.outer s (B s) F.f) N
      (nhds (DirectFiveJets.outer w β F.f)) :=
    ((hid.sub_const F.f).pow 2).mul (hlim.const_add F.f)
  have hle : (J.curve w β).eval F.f = p * DirectFiveJets.outer w β F.f := by
    apply tendsto_nhds_unique_of_eventuallyEq (hEval (continuous_const (y := F.f)))
      (hOut.const_mul p)
    exact hI.mono (fun s hs ↦ J.curve_headShift_level (hR s hs).coefficient_ne)
  have htest {t : ℝ} (hft : F.f ≤ t) (htw : t < w)
      (hn : (J.curve w₀ (B w₀)).eval t < 0) : (J.curve w β).eval t < 0 := by
    have ht := F.head_pos.trans_le hft
    have hpos : 0 < DirectFiveJets.outer w β t :=
      mul_pos (sq_pos_of_pos (sub_pos.mpr htw)) (add_pos_of_pos_of_nonneg ht hβ.1)
    have hpos₀ : 0 < DirectFiveJets.outer w₀ (B w₀) t :=
      mul_pos (sq_pos_of_pos (sub_pos.mpr (htw.trans hww)))
        (add_pos ht (hR w₀ ⟨hww, le_rfl⟩).shift_pos)
    have hOt : Tendsto (fun s ↦ DirectFiveJets.outer s (B s) t) N
        (nhds (DirectFiveJets.outer w β t)) :=
      ((hid.sub_const t).pow 2).mul (hlim.const_add t)
    have hrel : Tendsto (J.relative F.f p t) N
        (nhds ((J.curve w β).eval t / DirectFiveJets.outer w β t)) :=
      (hEval (continuous_const (y := t))).div hOt hpos.ne'
    have hmono : MonotoneOn (J.relative F.f p t) (Ioc w w₀) :=
      J.relative_monoOn (convex_Ioc w w₀) hR F.lower_order.ne
        F.head_pos F.head_doubleContact_ne hft (fun _ hs ↦ htw.trans hs.1)
    have hle : (J.curve w β).eval t / DirectFiveJets.outer w β t ≤ J.relative F.f p t w₀ := by
      apply le_of_tendsto hrel
      filter_upwards [hI] with s hs
      exact hmono hs ⟨hww, le_rfl⟩ hs.2
    have hneg₀ : J.relative F.f p t w₀ < 0 := div_neg_of_neg_of_pos hn hpos₀
    simpa only [zero_mul] using (div_lt_iff₀ hpos).mp (hle.trans_lt hneg₀)
  have hu : (J.curve w β).eval F.u < 0 :=
    htest F.head_before.le
      (F.upper_order.trans (F.contact_gap.trans (F.lower_order.trans hb))) h₀.2.2.2.1
  have hv : (J.curve w β).eval F.v < 0 :=
    htest (F.head_before.trans F.upper_order).le
      (F.contact_gap.trans (F.lower_order.trans hb)) h₀.2.2.2.2.1
  have hw : (J.curve w β).eval w ≤ 0 :=
    le_of_tendsto (hEval continuous_id) (hI.mono (fun _ hs ↦ (hreg hs).2.2.2.2.2.1.le))
  obtain ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, hg, he⟩ := F.curve_factor hp hb hβ.1 hle hu hv hw
  have hfa := F.head_before.trans (F.upper_order.trans F.contact_gap)
  have hfb := hfa.trans F.lower_order
  have hfβ := add_pos_of_pos_of_nonneg F.head_pos hβ.1
  have hβf := (neg_nonpos.mpr hβ.1).trans_lt F.head_pos
  have hna : -β ≠ J.a := (hβf.trans hfa).ne
  have hnb : -β ≠ J.b := (hβf.trans hfb).ne
  have hne (x : ℝ) (ha : x ≠ J.a) (hb : x ≠ J.b) : J.doubleContact.eval x ≠ 0 := by
    simpa only [DirectFiveJets.doubleContact, eval_mul, eval_sub, eval_X, eval_C] using
      mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)
  have hsg : 0 < J.shiftGain w := by
    rw [J.shiftGain_eq F.lower_order.ne hna hnb, he]
    have h₁ := hβf.trans hc₁.1
    have h₂ := hβf.trans (F.head_before.trans (F.upper_order.trans hc₂.1))
    have h₃ := hβf.trans (hfb.trans hc₃.1)
    exact div_pos (mul_pos hg (mul_pos (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂))
      (sub_pos.mpr h₃))) (sq_pos_of_ne_zero (hne _ hna hnb))
  have hC := J.head_coefficient_neg F.lower_order.ne hle hfβ F.head_doubleContact_ne hsg
  have hB : J.headShift F.f p w = β := (J.eq_headShift hC.ne hle).symm
  have hw' : (J.curve w β).eval w < 0 := by
    apply lt_of_le_of_ne hw
    intro hz
    have hpos : ∀ᶠ s in N, 0 < J.lastGain s (B s) :=
      hI.mono (fun s hs ↦ (hR s hs).last_gain_pos)
    have hn := J.lastGain_ne_zero_of_right F.lower_order.ne hC.ne (hfb.trans hb).ne'
      (by rw [hB]; exact hfβ.ne') F.head_doubleContact_ne hsg.ne' (by rwa [hB])
      (by rw [hB]; exact F.collision_neg hβ.1) hpos
    rw [hB, J.lastGain_eq F.lower_order.ne (F.lower_order.trans hb).ne' hb.ne',
      hz, mul_zero, neg_zero, zero_div] at hn
    exact hn rfl
  have hLow (t : ℝ) (ht : 0 ≤ t) : 0 ≤ F.lowerValue w β t := by
    by_cases htw : w ≤ t
    · exact F.lowerValue_nonneg_tail hp hb hβ.1 hle hu hv hw htw
    apply ge_of_tendsto (hLower t)
    filter_upwards [hI] with s hs
    by_cases htf : t ≤ F.f
    · exact ((hreg hs).2.2.2.2.2.2 t ⟨ht, htf⟩).le
    · have hts := (lt_of_not_ge htw).trans hs.1
      have h := F.lowerValue_relative_le hs.2 (le_of_not_ge htf) hts (fun r hr ↦
        hR r ⟨hs.1.trans_le hr.1, hr.2⟩)
      have hspos : 0 < DirectFiveJets.outer s (B s) t :=
        mul_pos (sq_pos_of_pos (sub_pos.mpr hts))
          (add_pos_of_nonneg_of_pos ht (hR s hs).shift_pos)
      have hz : 0 ≤ F.lowerValue s (B s) t / DirectFiveJets.outer s (B s) t :=
        (div_nonneg (hlow₀ t ht) (mul_nonneg (sq_nonneg _)
          (add_nonneg ht (hR w₀ ⟨hww, le_rfl⟩).shift_pos.le))).trans h
      simpa only [zero_mul] using (le_div_iff₀ hspos).mp hz
  refine ⟨⟨w, β, hb, hww.le, hβ.1, hle, hu, hv, hw', hg, hgle, hLow, ?_⟩⟩
  by_cases hz : β = 0
  · exact Or.inl hz
  right
  have hβpos := lt_of_le_of_ne hβ.1 (Ne.symm hz)
  have hf₀ : 0 < F.lowerValue w₀ (B w₀) F.f := h₀.2.2.2.2.2.2 F.f ⟨F.head_pos.le, le_rfl⟩
  have hfac (s δ : ℝ)
      (hs : (J.curve s δ).eval F.f = p * DirectFiveJets.outer s δ F.f) :
      F.lowerValue s δ F.f = DirectFiveJets.outer s δ F.f *
        (F.earlyProduct F.f ^ 2 - F.f * F.width.eval F.f * p) := by
    unfold lowerValue
    rw [hs]
    ring
  have hd₀ := J.curve_headShift_level (hR w₀ ⟨hww, le_rfl⟩).coefficient_ne
  rw [hfac w₀ (B w₀) hd₀] at hf₀
  have hm : 0 < F.earlyProduct F.f ^ 2 - F.f * F.width.eval F.f * p :=
    pos_of_mul_pos_right hf₀ (mul_nonneg (sq_nonneg _)
      (add_nonneg F.head_pos.le (hR w₀ ⟨hww, le_rfl⟩).shift_pos.le))
  have hfw : F.f < w := hfb.trans hb
  have hfpos : 0 < F.lowerValue w β F.f := by
    rw [hfac w β hle]
    exact mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr hfw)) hfβ) hm
  have hzpos : 0 < F.lowerValue w β 0 := by
    unfold lowerValue earlyProduct DirectFiveJets.outer
    simp only [sub_zero, zero_add, zero_sub, zero_mul, sub_zero]
    have hu' := F.head_pos.trans F.head_before
    have hv' := hu'.trans F.upper_order
    exact mul_pos (mul_pos (sq_pos_of_pos (F.head_pos.trans hfw)) hβpos)
      (sq_pos_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr hu'.ne') (neg_ne_zero.mpr hv'.ne')))
  by_contra! hnone
  apply hnot
  change F.b < w ∧ J.headCoefficient F.f p w ≠ 0 ∧ 0 < B w ∧
    (J.curve w (B w)).eval F.u < 0 ∧ (J.curve w (B w)).eval F.v < 0 ∧
    (J.curve w (B w)).eval w < 0 ∧ ∀ t ∈ Icc (0 : ℝ) F.f, 0 < F.lowerValue w (B w) t
  rw [show B w = β from hB]
  refine ⟨hb, hC.ne, hβpos, hu, hv, hw', ?_⟩
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · rwa [← h]
  rcases eq_or_lt_of_le ht.2 with j | j
  · rwa [j]
  exact lt_of_le_of_ne (hLow t h.le) (Ne.symm (hnone t ⟨h, j⟩))

end SPR.N7.DirectFiveGeometry
