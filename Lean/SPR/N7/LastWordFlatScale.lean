import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Normalize the same two early reference poles and the last pole

The positive scale is the square root of one plus the actual first
two parameter product. Both late windows, the common first height
and the three reference positions use that same scale.
-/

namespace SPR.N7

/-- Exact positions and first height after the positive normalization. -/
theorem lastWordFlat_scaled_readings {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    let l := √(1 + u * v)
    let h := (1 + u * v)⁻¹
    let c := 1 - h
    let k := l / v
    let N := k⁻¹ + c * k
    let W := w / l
    let x := (u - u⁻¹) / l
    let y := (v - v⁻¹) / l
    let z := (w - w⁻¹) / l
    let M := (x + y + z + (u * v * w - (u * v * w)⁻¹) / l) / 2
    0 < h ∧ 0 < c ∧ c < 1 ∧ 0 < k ∧
      x = c * k - h / (c * k) ∧ y = k⁻¹ - h * k ∧ z = W - h / W ∧
      (u + v) / l = N ∧ y = N - k ∧
      2 * M = W / h + (c - h) * N / c - h / (c * W) := by
  let l := √(1 + u * v)
  let h := (1 + u * v)⁻¹
  let c := 1 - h
  let k := l / v
  let N := k⁻¹ + c * k
  let W := w / l
  let x := (u - u⁻¹) / l
  let y := (v - v⁻¹) / l
  let z := (w - w⁻¹) / l
  let M := (x + y + z + (u * v * w - (u * v * w)⁻¹) / l) / 2
  have huv := mul_pos hu hv
  have hP := add_pos zero_lt_one huv
  have hl : 0 < l := Real.sqrt_pos.mpr hP
  have hl₂ : l ^ 2 = 1 + u * v := Real.sq_sqrt hP.le
  have hh : 0 < h := inv_pos.mpr hP
  have hcE : c = u * v / (1 + u * v) := by unfold c h; field_simp [hP.ne']; ring
  have hc : 0 < c := hcE.symm ▸ div_pos huv hP
  have hc₁ : c < 1 := sub_lt_self _ hh
  have hk : 0 < k := div_pos hl hv
  have hW : 0 < W := div_pos hw hl
  have hi : k⁻¹ = v / l := by unfold k; rw [inv_div]
  have hck : c * k = u / l := by
    rw [hcE]
    unfold k
    field_simp [hv.ne', hl.ne', hP.ne']
    linear_combination hl₂
  have hkl : h * l = l⁻¹ := by
    unfold h
    field_simp [hP.ne', hl.ne']
    linear_combination hl₂
  have hx : x = c * k - h / (c * k) := by
    rw [hck, div_div_eq_mul_div, hkl]
    unfold x
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hy : y = k⁻¹ - h * k := by
    rw [hi]
    change _ = v / l - h * (l / v)
    rw [← mul_div_assoc, hkl]
    unfold y
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hz : z = W - h / W := by
    unfold z W
    rw [div_div_eq_mul_div, hkl]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hN : (u + v) / l = N := by unfold N; rw [hi, hck, add_div]; ring
  have hyN : y = N - k := by
    rw [hy]
    unfold N c
    ring
  have hcK : c = (u / l) * (v / l) := by
    rw [hcE, ← hl₂, div_mul_div_comm, ← pow_two]
  have hxy : x + y = (c - h) * N / c := by
    rw [hx, hy, hck, hi, ← hN, hcK]
    rw [show h * k = l⁻¹ / v from by unfold k; rw [← mul_div_assoc, hkl]]
    field_simp [hl.ne', hu.ne', hv.ne']
    have hll : l ^ 2 * h = 1 := by
      rw [hl₂]
      unfold h
      exact mul_inv_cancel₀ hP.ne'
    linear_combination u * hll
  have hZ : z + (u * v * w - (u * v * w)⁻¹) / l = W / h - h / (c * W) := by
    rw [hcE]
    unfold z W h
    field_simp [hl.ne', hu.ne', hv.ne', hw.ne', hP.ne']
    linear_combination hl₂
  have hM : 2 * M = W / h + (c - h) * N / c - h / (c * W) := by
    unfold M
    linarith only [hxy, hZ]
  exact ⟨hh, hc, hc₁, hk, hx, hy, hz, hN, hyN, hM⟩

end SPR.N7
