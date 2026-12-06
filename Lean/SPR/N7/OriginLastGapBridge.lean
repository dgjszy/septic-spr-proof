import SPR.N7.OriginLastPhysicalRefund

/-!
# Compensation and the early refund on one reciprocal spectrum

The same genuine middle-pole product gives the absolute late gap
and later returns the early fee. Only physical spacings are read
from the two upper contacts.
-/

namespace SPR.N7

/-- On the true middle-pole product, the physical compensation
implies the sharp late gap in the common flat coordinate. -/
theorem originLast_gap_bridge {m T s a y d e f S τ : ℝ}
    (hm : 0 < m) (hsy : s < y) (hay : a < y) (hyd : y < d)
    (hde : d < e) (hef : e < f) (hfT : f < T)
    (hS : y - s < S) (hτ : 0 < τ)
    (hY : (y - s) * (y - a) * (f - y) = (d - y) * (e - y) * S)
    (hcomp :
      let q := lastWordLatePhysical m T
      let g := (q y - q a) / (q d - q y)
      let B := q y / (q e - q y)
      g / (g + τ) + (B + 1 / 2) * τ < 1 / 2) :
    f - d < (√(2 : ℝ) - 1) * (d - y) := by
  have heT := hef.trans hfT
  obtain ⟨hg, hB⟩ := originLast_physical_spacings hm hay hyd hde heT
  dsimp only at hcomp hg hB
  rw [hg, hB] at hcomp
  rw [← show (T - y) - (d - y) = T - d by ring] at hcomp
  have h₁ := originLast_late_gap_of_compensated_product
    (sub_pos.mpr hyd) (sub_lt_sub_right hde y) (sub_lt_sub_right hef y)
    (sub_pos.mpr hsy) hS (sub_pos.mpr hay) (sub_le_sub_right hfT.le y) hτ hY hcomp
  linarith only [h₁]

/-- The small true final gap and the same first offset return the
sharp portion of the original early upper-contact allowance. -/
theorem originLast_refund_bridge {m T s a y b d e f S H k δ E : ℝ}
    (hm : 0 < m) (hsy : s < y) (hay : a < y) (hyb : y < b) (hbd : b < d)
    (hde : d < e) (hef : e < f) (hfT : f < T) (hS : y - s < S)
    (hH : 0 < H) (hk : 0 < k) (hℓ₂ : (H / k) ^ 2 ≤ 1 / 2)
    (hGap : f - d < (√(2 : ℝ) - 1) * (d - y))
    (hTail : H < f - d) (hdy : d - y = H + k) (hδ : 0 < δ)
    (hY : (y - s) * (y - a) * (f - y) = (d - y) * (e - y) * S)
    (hg₁ :
      let q := lastWordLatePhysical m T
      (q y - q a) / (q d - q y) < 1)
    (hE :
      let q := lastWordLatePhysical m T
      δ * ((q d - q y) / (q d - q b)) * ((q y - q a) / (q b - q a)) < E) :
    δ * ((H / k) / (1 + H / k)) < E := by
  let q := lastWordLatePhysical m T
  have hyd := hyb.trans hbd
  have heT := hef.trans hfT
  obtain ⟨hgPhys, _⟩ := originLast_physical_spacings hm hay hyd hde heT
  let ℓ := H / k
  have hℓ : 0 < ℓ := div_pos hH hk
  have hD := sub_pos.mpr hyd
  have hθ : ℓ / (1 + ℓ) = H / (d - y) := by
    rw [hdy]
    unfold ℓ
    field_simp [hk.ne', (add_pos hH hk).ne', (show 0 < 1 + H / k by positivity).ne'] <;> ring
  have hG₁ : ℓ / (1 + ℓ) < ((f - y) - (d - y)) / (d - y) := by
    rw [hθ, show f - y - (d - y) = f - d by ring]
    exact div_lt_div_of_pos_right hTail hD
  have hG₂ : ((f - y) - (d - y)) / (d - y) < 1 := by
    rw [show f - y - (d - y) = f - d by ring]
    apply (div_lt_one hD).mpr
    have hS := (Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 2)).mpr
      (by norm_num)
    exact hGap.trans (by simpa only [one_mul] using
      mul_lt_mul_of_pos_right (show √(2 : ℝ) - 1 < 1 by linarith only [hS]) hD)
  have hG : ℓ / (1 + ℓ) < 4 * ((q y - q a) / (q d - q y)) /
      (1 + (q y - q a) / (q d - q y)) ^ 2 := by
    change (q y - q a) / (q d - q y) < 1 at hg₁
    change (q y - q a) / (q d - q y) = _ at hgPhys
    rw [hgPhys, ← show (T - y) - (d - y) = T - d by ring] at hg₁ ⊢
    exact originLast_refund_from_factors hD (sub_lt_sub_right hde y) (sub_lt_sub_right hef y)
      (sub_pos.mpr hsy) hS (sub_pos.mpr hay) (sub_le_sub_right hfT.le y)
      hℓ hℓ₂ hG₁ hG₂ hY hg₁
  have hMono {u v : ℝ} (huv : u < v) (hv : v < T) : q u < q v := by
    apply sub_pos.mp
    rw [lastWordLatePhysical_sub (huv.trans hv) hv]
    exact div_pos (mul_pos hm (sub_pos.mpr huv))
      (mul_pos (sub_pos.mpr hv) (sub_pos.mpr (huv.trans hv)))
  have hdt := hde.trans heT
  obtain ⟨hg, hτ, hτ₁, hread⟩ := originLast_physical_refund_factor
    (hMono hay (hyd.trans hdt)) (hMono hyb (hbd.trans hdt)) (hMono hbd hdt)
  change δ * ((q d - q y) / (q d - q b)) * ((q y - q a) / (q b - q a)) < E at hE
  rw [mul_assoc, hread, ← mul_div_assoc] at hE
  exact originLast_early_refund hg hτ hτ₁ hδ hG.le hE

/-- The strict refined late fee and the refunded early charge
contradict the actual nonpositive weighted sum. -/
theorem originLast_final_charge {E L P K j θ X : ℝ}
    (hδ : 0 < j - 2) (hδ₁ : j - 2 ≤ 1) (hθ : θ ≤ 1 / 2) (hX : 0 ≤ X)
    (hE : (j - 2) * θ < E)
    (hAngle : 2 - θ < K + P)
    (hLate : K + P - (1 + j) / 2 + X < L) (hChord : E + L < 0) : False := by
  have hRefund := mul_nonneg (sub_nonneg.mpr hδ₁) (sub_nonneg.mpr hθ)
  linarith only [hX, hAngle, hE, hLate, hChord, hRefund]

end SPR.N7
