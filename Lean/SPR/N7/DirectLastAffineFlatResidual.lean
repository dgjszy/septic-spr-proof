import SPR.N7.DirectFlatContactZeros

/-!
# The affine residual on the same flat chart

The original residual roots (0,0,r) become the three negative
parameters (-h,-h,-a). Their residual distance is positive and
strictly decreasing up to the physical cutoff, including (r=0).
-/

namespace SPR.N7

/-- The elementary symmetric sums of the three flat affine residual roots. -/
noncomputable def directAffineFlatSums (h a : ℝ) : ℝ × ℝ × ℝ :=
  (-a - 2 * h, 2 * a * h + h ^ 2, -a * h ^ 2)

/-- The exact positive decreasing residual, including the
degenerate constant-width case with all three equal roots. -/
theorem directAffine_flat_decreasing {h a : ℝ} (hh : 0 < h) (ha : 0 < a) :
    let b := directAffineFlatSums h a
    let T := directPhysicalEndpoint h
    let g := directResidualG b.1 b.2.1 b.2.2
    StrictAntiOn g (Set.Iic T) ∧ ∀ t ≤ T, 0 < g t := by
  let T := directPhysicalEndpoint h
  let J (t : ℝ) := 1 + 2 * a * h + h ^ 2 - a * h ^ 2 * t
  let B := a + 2 * h + a * h ^ 2
  let g (t : ℝ) := -t + (t + B) / J t
  let δ := (1 + h ^ 2) * (1 + a * h) ^ 2
  have hJt : J T = (1 + h ^ 2) * (1 + a * h) := by
    unfold J T directPhysicalEndpoint
    field_simp [hh.ne'] <;> ring
  have hJ₀ : 0 < J T := by rw [hJt]; positivity
  have hJ {t : ℝ} (ht : t ≤ T) : J T ≤ J t := by
    unfold J
    nlinarith only [mul_nonneg (mul_pos ha (sq_pos_of_pos hh)).le (sub_nonneg.mpr ht)]
  have hδ : δ < (J T) ^ 2 := by
    rw [hJt]
    unfold δ
    nlinarith only [mul_pos (mul_pos (sq_pos_of_pos hh) (show 0 < 1 + h ^ 2 by positivity))
      (show 0 < (1 + a * h) ^ 2 by positivity)]
  have hGt : g T = h := by
    unfold g
    rw [hJt]
    unfold T B directPhysicalEndpoint
    field_simp [hh.ne', (show 0 < 1 + h ^ 2 by positivity).ne',
      (show 0 < 1 + a * h by positivity).ne'] <;> ring
  have hAnti : StrictAntiOn g (Set.Iic T) := by
    intro t ht x hx htx
    have hJx := hJ hx
    have hJt' := hJ ht
    have hPx := hJ₀.trans_le hJx
    have hPt := hJ₀.trans_le hJt'
    have hD : δ < J t * J x := hδ.trans_le (by
      simpa only [pow_two] using mul_le_mul hJt' hJx hJ₀.le hPt.le)
    have he : g t - g x = (x - t) * (J t * J x - δ) / (J t * J x) := by
      unfold g
      field_simp [hPx.ne', hPt.ne']
      unfold J B δ
      ring
    exact sub_pos.mp (he.symm ▸ div_pos (mul_pos (sub_pos.mpr htx) (sub_pos.mpr hD)) (mul_pos hPt hPx))
  have hG : ∀ t ≤ T, 0 < g t := by
    intro t ht
    have h := hAnti.antitoneOn ht (le_refl T) ht
    rw [hGt] at h
    exact hh.trans_le h
  have hForm (t : ℝ) :
      directResidualG (directAffineFlatSums h a).1 (directAffineFlatSums h a).2.1
        (directAffineFlatSums h a).2.2 t = g t := by
    unfold directResidualG directResidualJ directAffineFlatSums g J B
    dsimp only
    ring_nf
  change StrictAntiOn
    (fun t ↦ directResidualG (directAffineFlatSums h a).1 (directAffineFlatSums h a).2.1
      (directAffineFlatSums h a).2.2 t) (Set.Iic T) ∧
    ∀ t ≤ T, 0 < directResidualG (directAffineFlatSums h a).1 (directAffineFlatSums h a).2.1
      (directAffineFlatSums h a).2.2 t
  rw [show (fun t ↦ directResidualG (directAffineFlatSums h a).1 (directAffineFlatSums h a).2.1
    (directAffineFlatSums h a).2.2 t) = g from funext hForm]
  simpa only [hForm] using And.intro hAnti hG

/-- The same original affine late square is a filled quadratic
zero after changing to the flat origin. -/
theorem directAffine_flat_late_zero {h r u v w z : ℝ}
    (hh : 0 < h) (hr : 0 ≤ r) (hrh : r < h) (hu : h < u) (hv : h < v) (hw : h < w)
    (hz : h < z)
    (he : directCayley r z * directCayley u z * z ^ 2 *
      (directCayley v z * directCayley w z) = -1) :
    let a := directPhysicalRoot h r
    let b := directAffineFlatSums h a
    let q := directFlatParameter h z
    let t := q - q⁻¹
    directFilledQuadratic (directFlatParameter h u) (directFlatParameter h v)
      (directFlatParameter h w) (directResidualG b.1 b.2.1 b.2.2 t) t = 0 := by
  let a := directPhysicalRoot h r
  let b := directAffineFlatSums h a
  let q := directFlatParameter h z
  let U := directResidualU b.1 b.2.1 b.2.2 q
  let V := directResidualV b.1 b.2.1 b.2.2 q
  have ⟨hq, hQ⟩ := directFlatParameter_mem hh hz
  have hz₀ := hh.trans hz
  have hD : 0 < 1 + r * h := by positivity
  have ha : 0 < a := div_pos (sub_pos.mpr hrh) hD
  have hah : a ≤ h := by
    unfold a directPhysicalRoot
    apply (div_le_iff₀ hD).mpr
    nlinarith only [hr, mul_nonneg hr (sq_nonneg h)]
  have hM : 0 < 1 - h * q := sub_pos.mpr (by
    simpa only [mul_inv_cancel₀ hh.ne'] using mul_lt_mul_of_pos_left hQ hh)
  have haM : 0 < 1 - a * q :=
    (sub_pos.mpr ((mul_le_mul_of_nonneg_right hah hq.le).trans_lt (sub_pos.mp hM)))
  have hU : U = (q + a) * (q + h) ^ 2 := by
    unfold U b directResidualU directAffineFlatSums
    dsimp only
    ring
  have hV : V = (1 - a * q) * (1 - h * q) ^ 2 := by
    unfold V b directResidualV directAffineFlatSums
    dsimp only
    ring
  have hU₀ : 0 < U := hU.symm ▸ (by positivity)
  have hV₀ : 0 < V := hV.symm ▸ mul_pos haM (sq_pos_of_pos hM)
  have hZ : z = (q + h) / (1 - h * q) := (directPhysical_flatParameter hh hz).symm
  have hR : directCayley r z = (q + a) / (1 - a * q) := by
    have hDen : 0 < 1 + r * z := by positivity
    unfold directCayley
    apply (div_eq_div_iff hDen.ne' haM.ne').mpr
    rw [hZ]
    unfold a directPhysicalRoot
    field_simp [hM.ne', hD.ne']
    ring_nf
    have hM' : 1 - q * h ≠ 0 := by simpa only [mul_comm q h] using hM.ne'
    field_simp [hM'] <;> ring
  have hRat : directCayley r z * z ^ 2 = U / V := by
    rw [hR, hU, hV, hZ]
    field_simp [haM.ne', hM.ne'] <;> ring
  have hProd : directCayley (directFlatParameter h u) q * directCayley (directFlatParameter h v) q *
      directCayley (directFlatParameter h w) q * (U / V) = (if false then 1 else -1) := by
    rw [directCayley_flatParameter hh hu hz, directCayley_flatParameter hh hv hz,
      directCayley_flatParameter hh hw hz, ← hRat]
    simp only [Bool.false_eq_true, if_false]
    linear_combination he
  exact directFlatContact_zero (directFlatParameter_mem hh hu).1 (directFlatParameter_mem hh hv).1
    (directFlatParameter_mem hh hw).1 hq hU₀ hV₀ false hProd

end SPR.N7
