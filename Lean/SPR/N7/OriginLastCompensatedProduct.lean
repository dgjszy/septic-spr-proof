import SPR.N7.OriginLastLateDistance

/-!
# The actual late cross term and the early derivative allowance

The two charges keep the same quadratic weights and share the
genuine late contact positions. The original late cross term gives
the strict compensated product inequality on the physical interval.
-/

namespace SPR.N7

/-- Retaining the late cross term with the actual early charge gives
the normalized inequality at the same middle and upper positions. -/
theorem originLast_compensated_product_of_charges {o a y c d e J A L : ℝ}
    (hoy : o < y) (hay : a < y) (hyc : y < c) (hcd : c < d) (hde : d < e)
    (hJ : 0 < J) (hJ₁ : J ≤ 1)
    (hA : J * ((d - y) / (d - c)) * ((y - a) / (c - a)) < A)
    (hL : -J / 2 + (c - o) * (c - y) / ((d - c) * (e - c)) ≤ L)
    (hsum : A + L < 0) :
    let g := (y - a) / (d - y)
    let B := (y - o) / (e - y)
    let τ := (c - y) / (d - y)
    g / (g + τ) + (B + 1 / 2) * τ < 1 / 2 := by
  let g := (y - a) / (d - y)
  let B := (y - o) / (e - y)
  let τ := (c - y) / (d - y)
  have hcy := sub_pos.mpr hyc
  have hco := sub_pos.mpr (hoy.trans hyc)
  have hdc := sub_pos.mpr hcd
  have hdy := sub_pos.mpr (hyc.trans hcd)
  have hec := sub_pos.mpr (hcd.trans hde)
  have hey := sub_pos.mpr (hyc.trans (hcd.trans hde))
  have hca := sub_pos.mpr (hay.trans hyc)
  have hg : 0 < g := div_pos (sub_pos.mpr hay) hdy
  have hB : 0 < B := div_pos (sub_pos.mpr hoy) hey
  have hτ : 0 < τ := div_pos hcy hdy
  have hτ₁ : τ < 1 := (div_lt_one hdy).mpr (sub_lt_sub_right hcd y)
  have hratio : B ≤ (c - o) / (e - c) := by
    apply (div_le_div_iff₀ hey hec).mpr
    nlinarith only [mul_pos hcy (sub_pos.mpr (hoy.trans (hyc.trans (hcd.trans hde))))]
  have hcross : J * B * ((c - y) / (d - c)) ≤
      (c - o) * (c - y) / ((d - c) * (e - c)) := by
    have h' : J * B ≤ B := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hJ₁ hB.le
    have h := h'.trans hratio
    have hm := mul_le_mul_of_nonneg_right h (div_pos hcy hdc).le
    rw [div_mul_div_comm, mul_comm (e - c), mul_comm (c - o)] at hm
    simpa only [mul_comm (c - y) (c - o)] using hm
  have hmain : J * (((d - y) / (d - c)) * ((y - a) / (c - a)) +
      B * ((c - y) / (d - c))) < J * (1 / 2) := by
    linarith only [hA, hL, hsum, hcross]
  have hp := lt_of_mul_lt_mul_left hmain hJ.le
  have h₁ : (d - y) / (d - c) = 1 / (1 - τ) := by
    unfold τ
    field_simp [hdy.ne', hdc.ne', (sub_pos.mpr hτ₁).ne']
    ring
  have h₂ : (y - a) / (c - a) = g / (g + τ) := by
    unfold g τ
    field_simp [hdy.ne', hca.ne', (add_pos hg hτ).ne']
    ring
  have h₃ : (c - y) / (d - c) = τ / (1 - τ) := by
    unfold τ
    field_simp [hdy.ne', hdc.ne', (sub_pos.mpr hτ₁).ne']
    ring
  rw [h₁, h₂, h₃] at hp
  have h := mul_lt_mul_of_pos_right hp (sub_pos.mpr hτ₁)
  have hcalc :
      (1 / (1 - τ) * (g / (g + τ)) + B * (τ / (1 - τ))) * (1 - τ) =
        g / (g + τ) + B * τ := by
    field_simp [(sub_pos.mpr hτ₁).ne', (add_pos hg hτ).ne']
  rw [hcalc] at h
  linarith only [h]

end SPR.N7
