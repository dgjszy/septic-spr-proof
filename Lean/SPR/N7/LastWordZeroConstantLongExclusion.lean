import SPR.N7.OriginLastRefinedPayment
import SPR.N7.OriginLastGapBridge
import SPR.N7.OriginLastCompensationFromJets
import SPR.N7.LastWordZeroConstantShortExclusion

/-!
# Contradiction for the actual zero-constant long window

The first fee yields a sharp restriction through the actual upper
jets and strict chord. The stronger fee on that restricted region
returns through the same physical inverse and contradicts the chord.
-/

namespace SPR.N7

open Polynomial

/-- The same physical scale works after the simultaneous normalization
of the cutoff, frequencies, and squared distance. -/
theorem lastWord_long_chart_inverse {T μ l a : ℝ}
    (hμ : 0 < μ) (hl : 0 < l) (ha : 0 < a) :
    lastWordLatePhysical (μ * (T ^ 2 + 4) / l) (T / l) (lastWordLongNode T μ l a) = a := by
  have h := lastWord_flat_chart_inverse (T := T) hμ ha
  unfold lastWordLatePhysical lastWordLongNode at *
  rw [← sub_div, div_div_div_cancel_right₀ hl.ne']
  exact h

/-- Both physical endpoints of the conjugate residual have exactly
the same center and radius after the common normalization. -/
theorem lastWord_long_chart_residual {T μ l : ℝ} (hl : 0 < l) :
    lastWordLatePhysicalCenter (μ * (T ^ 2 + 4) / l) (T / l) ((l ^ 2)⁻¹) = μ * T ∧
      lastWordLatePhysicalRadius (μ * (T ^ 2 + 4) / l) (T / l) ((l ^ 2)⁻¹) = 2 * μ := by
  have hs : √((l ^ 2)⁻¹) = l⁻¹ := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (inv_pos.mpr hl).le).mp
    rw [Real.sq_sqrt (by positivity), inv_pow]
  have hd : (T / l) ^ 2 + 4 * (l ^ 2)⁻¹ = (T ^ 2 + 4) / l ^ 2 := by
    rw [div_pow, ← div_eq_mul_inv, ← add_div]
  have hT : 0 < T ^ 2 + 4 := by positivity
  constructor
  · unfold lastWordLatePhysicalCenter
    rw [hd]
    field_simp [hl.ne', hT.ne'] <;> ring
  · unfold lastWordLatePhysicalRadius
    rw [hs, hd]
    field_simp [hl.ne', hT.ne'] <;> ring

/-- In the genuine long window both actual upper contacts are
impossible for every nonnegative ordinary cubic odd width. -/
theorem LastWordZeroConstantLongReadout.reject {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    {C : LastWordZeroConstantChart p x} (N : LastWordZeroConstantLongReadout C)
    {u v : ℝ} {V : ℝ[X]}
    (A : LastWordPhysicalChargeReadout p x u v (C.scale * C.center) (2 * C.scale) V)
    (hp : StrictMono p) (hx : StrictMono x) (hp₀ : 0 < p 0) (hx₀ : 0 < x 0)
    (hps : p 0 < x 0) (hay : x 1 < p 1) (hby : x 2 < p 1) (hyc : p 1 < x 3)
    (hez : x 5 < p 2) (hzf : p 2 < x 6) (hub : u < x 2) (hcv : x 3 < v)
    (hVd : V.natDegree ≤ 3) (hV : ∀ i, 0 ≤ V.coeff i)
    (hVb : 0 < V.eval (x 2)) (hVc : 0 < V.eval (x 3))
    (hmove :
      let S (t : ℝ) := √(C.amp ^ 2 * lastWordLateDistanceSq (C.scale * C.center) (2 * C.scale) t)
      let l := S (p 0) + ((S (p 1) - S (p 0)) / (p 1 - p 0)) * (x 4 - p 0)
      let j := ((S (p 2) - S (p 1)) / (p 2 - p 1) - (S (p 1) - S (p 0)) / (p 1 - p 0)) /
        (p 2 - p 0)
      0 < l → ∀ t ∈ Set.Ioo (p 1) (x 4),
        (x 4 - p 1) * (j * (x 4 - p 0) * (p 2 - x 4) / l) ≤ x 4 - t → t < x 3) : False := by
  let h := 1 - N.c
  let T := C.center / N.l
  let m := C.scale * (C.center ^ 2 + 4) / N.l
  let κ := C.amp ^ 2
  let q (i : Fin 3) := lastWordLongNode C.center C.scale N.l (p i)
  let t (i : Fin 7) := lastWordLongNode C.center C.scale N.l (x i)
  let Q := lastWordLatePhysical m T
  have hh : 0 < h := sub_pos.mpr (N.c_upper.trans (by norm_num))
  have hm : 0 < m := by unfold m; positivity [C.scale_pos, N.l_pos]
  have hκ : 0 < κ := sq_pos_of_pos C.amp_pos
  have hpPos (i : Fin 3) : 0 < p i := hp₀.trans_le (hp.monotone (Fin.zero_le i))
  have hxPos (i : Fin 7) : 0 < x i := hx₀.trans_le (hx.monotone (Fin.zero_le i))
  have hpInv (i : Fin 3) : lastWordLatePhysical m T (q i) = p i :=
    lastWord_long_chart_inverse C.scale_pos N.l_pos (hpPos i)
  have hxInv (i : Fin 7) : lastWordLatePhysical m T (t i) = x i :=
    lastWord_long_chart_inverse C.scale_pos N.l_pos (hxPos i)
  have hRes := lastWord_long_chart_residual (T := C.center) (μ := C.scale) N.l_pos
  rw [N.h_scale] at hRes
  obtain ⟨hα, hβ⟩ := hRes
  change lastWordLatePhysicalCenter m T h = C.scale * C.center at hα
  change lastWordLatePhysicalRadius m T h = 2 * C.scale at hβ
  have hpInvQ (i : Fin 3) : Q (q i) = p i := hpInv i
  have hxInvQ (i : Fin 7) : Q (t i) = x i := hxInv i
  have A' : LastWordPhysicalChargeReadout (fun i ↦ Q (q i)) (fun i ↦ Q (t i)) u v
      (lastWordLatePhysicalCenter m T h) (lastWordLatePhysicalRadius m T h) V := by
    rw [show (fun i ↦ Q (q i)) = p from funext hpInv, show (fun i ↦ Q (t i)) = x from funext hxInv,
      hα, hβ]
    exact A
  have hf {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      lastWordLongNode C.center C.scale N.l a < lastWordLongNode C.center C.scale N.l b :=
    div_lt_div_of_pos_right
      (lastWordFlatFrequency_strictMonoOn C.center (div_pos ha C.scale_pos)
        (div_pos (ha.trans hab) C.scale_pos) (div_lt_div_of_pos_right hab C.scale_pos)) N.l_pos
  have hq : StrictMono q := fun i _ hi ↦ hf (hpPos i) (hp hi)
  have ht : StrictMono t := fun i _ hi ↦ hf (hxPos i) (hx hi)
  have hps' : q 0 < t 0 := hf hp₀ hps
  have hay' : t 1 < q 1 := hf (hxPos 1) hay
  have hyc' : q 1 < t 3 := hf (hpPos 1) hyc
  have hez' : t 5 < q 2 := hf (hxPos 5) hez
  have hzf' : q 2 < t 6 := hf (hpPos 2) hzf
  have hfT : t 6 < T :=
    div_lt_div_of_pos_right (lastWordFlatFrequency_lt (div_pos (hxPos 6) C.scale_pos)) N.l_pos
  have hs : 0 < t 0 := N.early_pos
  have hcd := ht (show (3 : Fin 7) < 4 by decide)
  have hde := ht (show (4 : Fin 7) < 5 by decide)
  have hef := ht (show (5 : Fin 7) < 6 by decide)
  have hyd := hyc'.trans hcd
  have hcT := hcd.trans (hde.trans (hef.trans hfT))
  have hAngle : Q (t 3) * (Q (t 3) - lastWordLatePhysicalCenter m T h) /
      lastWordLateDistanceSq (lastWordLatePhysicalCenter m T h) (lastWordLatePhysicalRadius m T h)
        (Q (t 3)) = 1 + lastWordFlatAngleIncrement T h (t 3) :=
    lastWordLatePhysical_angle hm hh hcT
  have hMargin {K : ℝ} (hK : 0 ≤ K) (P : LastWordLongPayment q t T h K) :=
    lastWord_flat_late_margin A' hm hh hκ hK hq ht hs hps' hay' hyc' hez' hzf' hfT
      (by dsimp only; simpa only [hpInv, hxInv, hα, hβ] using hmove)
      P.affine P.slope P.moves
  obtain ⟨K₀, hK₀, P₀, hAngle₀⟩ := N.initial_payment ht hps' hay' hyc' hzf' hfT
  have hAngleP₀ := hAngle₀
  rw [← hAngle] at hAngleP₀
  have hInvX : StrictMono (fun i ↦ Q (t i)) := by simpa only [hxInvQ] using hx
  have hComp :=
    A'.origin_compensation hInvX (by rw [hxInvQ]; exact hx₀)
      (by simpa only [hxInvQ, hpInvQ] using hby) (by simpa only [hxInvQ, hpInvQ] using hyc)
      (by simpa only [hxInvQ] using hub) (by simpa only [hxInvQ] using hcv) hVd hV
      (by rw [hxInvQ]; exact hVb) (by rw [hxInvQ]; exact hVc) hK₀.le hAngleP₀.le
      (by rw [hAngle]; exact hMargin hK₀.le P₀)
  obtain ⟨hδ, hδ₁, hEarly, hChord, _, hgInv, hCross⟩ := hComp
  let τ := (Q (t 3) - Q (q 1)) / (Q (t 4) - Q (q 1))
  have hτ : 0 < τ := by
    unfold τ
    rw [hpInvQ, hxInvQ 3, hxInvQ 4]
    exact div_pos (sub_pos.mpr hyc) (sub_pos.mpr (hyc.trans (hx (by decide : (3 : Fin 7) < 4))))
  have hsy := (ht (show (0 : Fin 7) < 1 by decide)).trans hay'
  let S := √((q 1) ^ 2 + 4 * h)
  have hS : q 1 - t 0 < S := by
    have hq₁ := hs.trans hsy
    have hp := mul_pos hs (show 0 < 2 * q 1 - t 0 by linarith only [hq₁, hsy])
    exact (Real.lt_sqrt (sub_nonneg.mpr hsy.le)).mpr (by nlinarith only [hp, hh])
  have hY : (q 1 - t 0) * (q 1 - t 1) * (t 6 - q 1) =
    (t 4 - q 1) * (t 5 - q 1) * S := N.middle_product
  have hGap := originLast_gap_bridge hm hsy hay' hyd hde hef hfT hS hτ hY hCross
  obtain ⟨K, hK, P, hAngle', hℓ₂, hTail⟩ := N.refined_payment ht hps' hay' hyc' hez' hzf' hfT hGap
    ⟨K₀, hK₀, P₀⟩
  have hdy : t 4 - q 1 = N.H + N.k := by
    have hM : q 1 = N.k⁻¹ - h / N.k⁻¹ := N.middle
    have hD : t 4 = N.k⁻¹ + N.c * N.k + N.H := N.late
    rw [hM, hD, div_inv_eq_mul]
    unfold h
    ring
  have hg₁ : (Q (q 1) - Q (t 1)) / (Q (t 4) - Q (q 1)) < 1 := by
    have hA : 0 < Q (q 1) - Q (t 1) := by unfold Q; rw [hpInv, hxInv]; exact sub_pos.mpr hay
    have hD : 0 < Q (t 4) - Q (q 1) := by
      unfold Q
      rw [hpInv, hxInv]
      exact sub_pos.mpr (hyc.trans (hx (by decide : (3 : Fin 7) < 4)))
    have he := (lt_div_iff₀ hA).mp hgInv
    have hS := Real.sqrt_nonneg (2 : ℝ)
    exact (div_lt_one hD).mpr (by nlinarith only [he, hA, hS, mul_nonneg hA.le hS])
  have hEarly' := originLast_refund_bridge hm hsy hay' hyc' hcd hde hef hfT hS N.H_pos
    N.k_pos hℓ₂ hGap hTail hdy hδ hY hg₁ (by simpa only [mul_assoc] using hEarly)
  let θ := (N.H / N.k) / (1 + N.H / N.k)
  have hℓ : N.H / N.k < 1 := by
    have h := div_pos N.H_pos N.k_pos
    apply (sq_lt_sq₀ h.le zero_le_one).mp
    nlinarith only [hℓ₂]
  have hθ : θ ≤ 1 / 2 := by
    unfold θ
    apply (div_le_iff₀ (by positivity [N.H_pos, N.k_pos])).mpr
    linarith only [hℓ]
  rw [← hAngle] at hAngle'
  have hMix : 0 ≤ Q (t 3) * (Q (t 3) - Q (q 1)) /
      ((Q (t 4) - Q (t 3)) * (Q (t 5) - Q (t 3))) := by
    unfold Q
    rw [hpInv, hxInv, hxInv, hxInv]
    exact div_nonneg (mul_nonneg (hxPos 3).le (sub_nonneg.mpr hyc.le))
      (mul_nonneg (sub_nonneg.mpr (hx.le_iff_le.mpr (by decide : (3 : Fin 7) ≤ 4)))
        (sub_nonneg.mpr (hx.le_iff_le.mpr (by decide : (3 : Fin 7) ≤ 5))))
  exact originLast_final_charge hδ hδ₁ hθ hMix hEarly' hAngle'
    (by rw [hAngle]; exact hMargin hK P) hChord

end SPR.N7
