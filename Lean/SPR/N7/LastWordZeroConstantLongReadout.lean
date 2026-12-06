import SPR.N7.LastWordZeroConstantShortChart
import SPR.N7.LastWordZeroConstantNormalizedPoles
import SPR.N7.LastWordLongOffsetReadout
import SPR.N7.LastWordZeroConstantRawLateSum
import SPR.N7.LastWordZeroConstantLateSum
import SPR.N7.LastWordFlatCubicNormalization

/-!
# Every genuine zero-constant long window has the exact normalized data

The two filled offsets, the two early pole products and the terminal
cubic sign all refer to a single original square source. The readout
keeps the common positive scale for transporting the upper charges.
-/

namespace SPR.N7

open Polynomial

/-- A flat contact after dividing by one positive scale. -/
noncomputable def lastWordLongNode (T μ l a : ℝ) : ℝ := lastWordFlatFrequency T (a / μ) / l

/-- The genuine normalized data of the same zero-constant source. -/
structure LastWordZeroConstantLongReadout {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    (C : LastWordZeroConstantChart p x) where
  l : ℝ
  c : ℝ
  k : ℝ
  H : ℝ
  K : ℝ
  w : ℝ
  g : ℝ
  M : ℝ
  l_pos : 0 < l
  h_scale : (l ^ 2)⁻¹ = 1 - c
  c_pos : 0 < c
  c_upper : c < 3 / 4
  k_pos : 0 < k
  k_upper : k < 1
  H_pos : 0 < H
  H_upper : H < 1
  offsets : H < K
  product : H * K ≤ 1
  w_pos : k⁻¹ < w
  g_nonneg : 0 ≤ g
  sum : w = k⁻¹ + c * k + H + K + g
  frozen : w * g = (1 - c) * (1 - H * K)
  middle_sum : 2 * k < k⁻¹ + c * k
  middle_sum_small : (6 * (1 - c) - 2) * k ≤ k⁻¹ + c * k
  middle_bound :
    (7 / 12 : ℝ) * √(1 - c) ≤ lastWordLongNode C.center C.scale l (p 1)
  head_height : 2 * M = w / (1 - c) + (c - (1 - c)) * (k⁻¹ + c * k) / c -
    (1 - c) / (c * w)
  first_height : 2 * c * k < M
  middle_square : 3 * (1 - c) * k ^ 2 ≤ 1
  first_square : (1 + c) * k ^ 2 ≤ 1
  small_disjunction : k ^ 2 < c / (2 * (1 - c) ^ 2) ∨ k ^ 2 < 4 / (25 * (1 - c))
  first : lastWordLongNode C.center C.scale l (p 0) = c * k - (1 - c) / (c * k)
  middle : lastWordLongNode C.center C.scale l (p 1) = k⁻¹ - (1 - c) / k⁻¹
  last : lastWordLongNode C.center C.scale l (p 2) = w - (1 - c) / w
  late : lastWordLongNode C.center C.scale l (x 4) = k⁻¹ + c * k + H
  early_pos : 0 < lastWordLongNode C.center C.scale l (x 0)
  first_product :
    let q := lastWordLongNode C.center C.scale l (p 0)
    let a (i : Fin 7) := lastWordLongNode C.center C.scale l (x i)
    (a 0 - q) * (a 1 - q) * (a 6 - q) = (a 4 - q) * (a 5 - q) * √(q ^ 2 + 4 * (1 - c))
  middle_product :
    let q := lastWordLongNode C.center C.scale l (p 1)
    let a (i : Fin 7) := lastWordLongNode C.center C.scale l (x i)
    (q - a 0) * (q - a 1) * (a 6 - q) = (a 4 - q) * (a 5 - q) * √(q ^ 2 + 4 * (1 - c))
  cubic_nonpos :
    originLastFilledP (1 - c) (k⁻¹ + c * k) w g (lastWordLongNode C.center C.scale l (x 6)) ≤ 0

/-- Distances are scaled by the same positive factor as the contacts. -/
theorem lastWord_flat_long_distance {l q : ℝ} (hl : 0 < l) :
    lastWordFlatAmplitude q / l = √((q / l) ^ 2 + 4 * (l ^ 2)⁻¹) := by
  have hleft : 0 ≤ lastWordFlatAmplitude q / l := by
    unfold lastWordFlatAmplitude
    positivity
  apply (sq_eq_sq₀ hleft (Real.sqrt_nonneg _)).mp
  rw [div_pow, lastWordFlatAmplitude, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [hl.ne'] <;> ring

/-- Normalize all actual factors and the terminal root without changing
the original source or the positive inverse-frequency coordinates. -/
theorem LastWordZeroConstantFactor.long_readout {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    {C : LastWordZeroConstantChart p x} (F : LastWordZeroConstantFactor C)
    (hp : StrictMono p) (hx : StrictMono x) (hp₀ : 0 < p 0) (hx₀ : 0 < x 0)
    (hps : p 0 < x 0) (hay : x 1 < p 1) (hpd : p 1 < x 4)
    (hez : x 5 < p 2) (hzf : p 2 < x 6)
    (hLong : lastWordFlatPole C.center (p 0 / C.scale) + lastWordFlatPole C.center (p 1 / C.scale) <
      lastWordFlatFrequency C.center (x 4 / C.scale)) :
    Nonempty (LastWordZeroConstantLongReadout C) := by
  let T := C.center
  let u (i : Fin 3) := lastWordFlatPole T (p i / C.scale)
  let q (i : Fin 3) := lastWordFlatFrequency T (p i / C.scale)
  let a (i : Fin 7) := lastWordFlatFrequency T (x i / C.scale)
  let b (i : Fin 7) := lastWordLongNode T C.scale (√(1 + u 0 * u 1)) (x i)
  let l := √(1 + u 0 * u 1)
  let h := (1 + u 0 * u 1)⁻¹
  let c := 1 - h
  let k := l / u 1
  let w := u 2 / l
  let N := k⁻¹ + c * k
  let H := b 4 - N
  let M := ((u 0 - (u 0)⁻¹) / l + (u 1 - (u 1)⁻¹) / l + (u 2 - (u 2)⁻¹) / l +
    (u 0 * u 1 * u 2 - (u 0 * u 1 * u 2)⁻¹) / l) / 2
  let Q := lastWordCayleyCoordinate T 0
  let S := (directPhysicalPair Q F.σ F.δ).1
  let D := (directPhysicalPair Q F.σ F.δ).2
  let γ := directResidualG (-S) D 0 (a 4)
  let K := (u 2 - γ - a 4) / l
  let g := γ / l
  have hpPos (i : Fin 3) : 0 < p i := hp₀.trans_le (hp.monotone (Fin.zero_le i))
  have hxPos (i : Fin 7) : 0 < x i := hx₀.trans_le (hx.monotone (Fin.zero_le i))
  have hFlat {r s : ℝ} (hr : 0 < r) (hrs : r < s) :
      lastWordFlatFrequency T (r / C.scale) < lastWordFlatFrequency T (s / C.scale) :=
    lastWordFlatFrequency_strictMonoOn T (div_pos hr C.scale_pos)
      (div_pos (hr.trans hrs) C.scale_pos) (div_lt_div_of_pos_right hrs C.scale_pos)
  have hu (i : Fin 3) : 0 < u i := lastWordCayleyCoordinate_pos _ _
  have ha : StrictMono a := fun i _ hij ↦ hFlat (hxPos i) (hx hij)
  have hq : StrictMono q := fun i _ hij ↦ hFlat (hpPos i) (hp hij)
  have huOrd : StrictMono u := fun _ _ hi ↦ lastWordCayleyCoordinate_strictMono 0 (hq hi)
  have hr (i : Fin 3) : q i = u i - (u i)⁻¹ := by
    simpa only [lastWordCayleyFrequency, zero_add] using
      (lastWordCayleyFrequency_coordinate 0 (q i)).symm
  have hq₀₁ := hq (show (0 : Fin 3) < 1 by decide)
  have hq₁₂ := hq (show (1 : Fin 3) < 2 by decide)
  have h0l : 0 < 1 + u 0 * u 1 := add_pos zero_lt_one (mul_pos (hu 0) (hu 1))
  have hl : 0 < l := Real.sqrt_pos.mpr h0l
  have hl₂ : l ^ 2 = 1 + u 0 * u 1 := Real.sq_sqrt h0l.le
  have hhh : h = 1 - c := by unfold c; ring
  have hhs : (l ^ 2)⁻¹ = 1 - c := by rw [hl₂, ← hhh]
  obtain ⟨hh, hc, hc₁, hk, hxq, hyq, hzq, hN, _, hM⟩ :=
    lastWordFlat_scaled_readings (hu 0) (hu 1) (hu 2)
  change (u 0 + u 1) / l = N at hN
  change 2 * M = w / h + (c - h) * N / c - h / (c * w) at hM
  have hp0 : q 0 / l = c * k - h / (c * k) := by rw [hr]; exact hxq
  have hp1 : q 1 / l = k⁻¹ - h / k⁻¹ := by rw [hr, div_inv_eq_mul]; exact hyq
  have hp2 : q 2 / l = w - h / w := by rw [hr]; exact hzq
  have hx4 : b 4 = N + H := by unfold H; ring
  have hw : k⁻¹ < w := by
    have h := div_lt_div_of_pos_right (huOrd (by decide : (1 : Fin 3) < 2)) hl
    simpa only [k, w, inv_div] using h
  have hclip (i : Fin 7) : a i < T :=
    lastWordFlatFrequency_lt (div_pos (hxPos i) C.scale_pos)
  have hlast : q 2 < a 6 := hFlat (hpPos 2) hzf
  have hsecond : a 5 < q 2 := hFlat (hxPos 5) hez
  have hde := ha (show (4 : Fin 7) < 5 by decide)
  have hdz := hde.trans hsecond
  obtain ⟨hR, hRsmall⟩ := F.flat_pole_bounds hx hx₀ hp hp₀ hps hay hpd hez
  obtain ⟨_, hD, hD₂, hs, ha₁, hP₀, hP₁, hP₆, hD₄, hD₅⟩ :=
    F.actual_flat_spectra hx hx₀ hp hp₀ hps hay hpd hez
  have hEarlyY : 2 * u 0 < u 1 - (u 1)⁻¹ := by rw [← hr 1]; exact ha₁.trans (hFlat (hxPos 1) hay)
  obtain ⟨hk₁, hy, hn₂, hn₆, hR₃, hV, hsm⟩ :=
    lastWord_zeroConstant_scaled_pole_bounds (hu 0) (hu 1) hR hRsmall hEarlyY
  have hwT : q 2 < T := hlast.trans (hclip 6)
  have hQ : 0 < Q := lastWordCayleyCoordinate_pos _ _
  have hQi : T = Q⁻¹ - Q := by
    have he := lastWordCayleyFrequency_coordinate T 0
    change T + Q - Q⁻¹ = 0 at he
    linarith only [he]
  have hQi₁ : u 2 < Q⁻¹ := by
    apply ((lastWordCayleyFrequency_strictMono 0).lt_iff_lt (hu 2) (inv_pos.mpr hQ)).mp
    have h : lastWordCayleyFrequency 0 (u 2) = q 2 := lastWordCayleyFrequency_coordinate _ _
    rw [h, lastWordCayleyFrequency, zero_add, inv_inv, ← hQi]
    exact hwT
  have hDw : D ≤ ((u 2) ^ 2)⁻¹ := by
    have hi : Q < (u 2)⁻¹ := (lt_inv_comm₀ (hu 2) hQ).mp hQi₁
    rw [← inv_pow]
    exact hD₂.trans ((sq_le_sq₀ hQ.le (inv_pos.mpr (hu 2)).le).mpr hi.le)
  have hγ : 0 ≤ γ := F.flat_tilt_nonneg hx hx₀ hp hp₀ hps hay hpd hez (hclip 4).le
  have h₄ : directFilledQuadratic (u 0) (u 1) (u 2) γ (a 4) = 0 := by
    rw [← (zeroConstantFlatSpectra_eval (u := u 0) (v := u 1) (w := u 2) (S := S)
      (t := a 4) hD).1]
    exact hD₄
  have h₅ : directFilledQuadratic (u 0) (u 1) (u 2)
      (directResidualG (-S) D 0 (a 5)) (a 5) = 0 := by
    rw [← (zeroConstantFlatSpectra_eval (u := u 0) (v := u 1) (w := u 2) (S := S)
      (t := a 5) hD).1]
    exact hD₅
  have hqe : directFilledQuadratic (u 0) (u 1) (u 2) γ (a 5) ≤ 0 := by
    exact lastWord_filled_quadratic_nonpos (d := a 4) (hu 0) (hu 1) (hu 2) (hr 2 ▸ hsecond)
      (zeroConstant_flat_tilt_antitone (S := S) hD hde.le) h₅
  have hOffsets := lastWord_flat_long_offset_readout (hu 0) (hu 1) (hu 2) hγ hLong hde h₄ hqe
  dsimp only at hOffsets
  rw [hN] at hOffsets
  obtain ⟨hH, hH₁, hHK, hHK₁, _, hSum⟩ := hOffsets
  change w = N + H + K + h * (1 - H * K) / w at hSum
  have hsum₀ : w = N + H + K + g := by
    unfold w H K g
    change u 2 / l = N + (a 4 / l - N) + (u 2 - γ - a 4) / l + γ / l
    ring
  have hw₀ := (inv_pos.mpr hk).trans hw
  have hProd : w * g = h * (1 - H * K) := by
    have he : g = h * (1 - H * K) / w := by linarith only [hSum, hsum₀]
    rw [he, mul_div_cancel₀ _ hw₀.ne']
  obtain ⟨hDshape, hPshape⟩ := zeroConstantFlatSpectra_exact_factors hD
    (ha (by decide : (0 : Fin 7) < 1)) (ha (by decide : (1 : Fin 7) < 6)) hde
    hP₀ hP₁ hP₆ hD₄ hD₅
  have hRootSum := zeroConstant_flat_last_root_sum (d := a 4) hD hPshape
  have hfd : 0 < a 4 := (add_pos (hu 0) (hu 1)).trans hLong
  have hRawTail := zeroConstant_flat_last_root_lt (hu 0) (hu 1) (hu 2) hD hDw hγ hfd hs ha₁ hRootSum
  have hck : c * k = u 0 / l := by
    have he : c = u 0 * u 1 / (1 + u 0 * u 1) := by
      unfold c h
      field_simp [h0l.ne']
      ring
    rw [he]
    unfold k
    field_simp [hl.ne', (hu 1).ne', h0l.ne']
    linear_combination u 0 * hl₂
  have hTail : b 6 < N + w + c / w - 4 * c * k := by
    have htail := div_lt_div_of_pos_right hRawTail hl
    change b 6 < _ at htail
    have he : u 0 * u 1 / u 2 / l = c / w := by
      unfold w c h
      field_simp [hl.ne', (hu 2).ne', h0l.ne']
      linear_combination -(u 0 * u 1) * hl₂
    rw [sub_div, add_div, add_div, hN, he, mul_div_assoc, ← hck] at htail
    simpa only [w, mul_assoc] using htail
  obtain ⟨hfFirst, hfLast⟩ := lastWordFlat_physical_heights
    (div_pos hp₀ C.scale_pos)
    (div_lt_div_of_pos_right (hp (by decide : (0 : Fin 3) < 1)) C.scale_pos)
    (div_lt_div_of_pos_right (hp (by decide : (1 : Fin 3) < 2)) C.scale_pos)
    (div_pos hx₀ C.scale_pos) (div_pos (hxPos 6) C.scale_pos) C.head_prices.1 C.head_prices.2
  have hHeight :
      (q 0 / l + q 1 / l + q 2 / l +
        (u 0 * u 1 * u 2 - (u 0 * u 1 * u 2)⁻¹) / l) / 2 = M := by
    rw [hr 0, hr 1, hr 2]
  let A₀ := q 0 + q 1 + q 2 + (u 0 * u 1 * u 2 - (u 0 * u 1 * u 2)⁻¹)
  have hHeight' : A₀ / 2 / l = M := by
    calc
      _ = A₀ / l / 2 := by rw [div_div, div_div, mul_comm (2 : ℝ)]
      _ = M := by
        unfold A₀
        simp only [add_div, hHeight]
  have hFirst : 2 * c * k < M := by
    have h := div_lt_div_of_pos_right (hs.trans hfFirst) hl
    change (2 * u 0) / l < A₀ / 2 / l at h
    rw [mul_div_assoc, ← hck, hHeight'] at h
    simpa only [mul_assoc] using h
  have hMf : M < b 6 := by
    have h := div_lt_div_of_pos_right hfLast hl
    change A₀ / 2 / l < b 6 at h
    rwa [hHeight'] at h
  have hH' : 0 < H := hH
  have hK' : 0 < K := hH'.trans hHK
  have hg : 0 ≤ g := div_nonneg hγ hl.le
  have hNw : N < w := by linarith only [hsum₀, hH', hK', hg]
  have hc3 := zeroConstant_c_lt_three_quarters_of_tail hc hh hhh hk hw hNw hM hMf hTail
  have hA₀ := zeroConstantFlatSpectra_first_pole (v := u 1) (w := u 2) (S := S) (hu 0) hD
  have hA₁ := zeroConstantFlatSpectra_middle_pole (u := u 0) (w := u 2) (S := S) (hu 1) hD
  have hX := zeroConstantFlatSpectra_pole_distance hD hDshape hPshape hA₀
  have hY := zeroConstantFlatSpectra_pole_distance hD hDshape hPshape hA₁
  have hDistance (i : Fin 3) : lastWordFlatAmplitude (q i) / l =
      √((q i / l) ^ 2 + 4 * (1 - c)) := by rw [← hhs]; exact lastWord_flat_long_distance hl
  have hX' : (b 0 - q 0 / l) * (b 1 - q 0 / l) * (b 6 - q 0 / l) =
      (b 4 - q 0 / l) * (b 5 - q 0 / l) * √((q 0 / l) ^ 2 + 4 * (1 - c)) := by
    rw [← hDistance]
    change (a 0 / l - q 0 / l) * (a 1 / l - q 0 / l) * (a 6 / l - q 0 / l) =
      (a 4 / l - q 0 / l) * (a 5 / l - q 0 / l) * (lastWordFlatAmplitude (q 0) / l)
    rw [← hr 0] at hX
    field_simp [hl.ne']
    linear_combination hX
  have hY' : (q 1 / l - b 0) * (q 1 / l - b 1) * (b 6 - q 1 / l) =
      (b 4 - q 1 / l) * (b 5 - q 1 / l) * √((q 1 / l) ^ 2 + 4 * (1 - c)) := by
    rw [← hDistance]
    change (q 1 / l - a 0 / l) * (q 1 / l - a 1 / l) * (a 6 / l - q 1 / l) =
      (a 4 / l - q 1 / l) * (a 5 / l - q 1 / l) * (lastWordFlatAmplitude (q 1) / l)
    rw [← hr 1] at hY
    field_simp [hl.ne']
    linear_combination hY
  have hCube := lastWord_flat_filled_cubic_nonpos (hu 0) (hu 1) (hu 2) hD hLong
    (hr 2 ▸ hdz) (hr 2 ▸ hlast) hP₆
  have hCube' := lastWord_flat_scaled_filled_cubic (hu 0) (hu 1) hCube
  change originLastFilledP h ((u 0 + u 1) / l) w g (b 6) ≤ 0 at hCube'
  rw [hN, hhh] at hCube'
  have hYbound : (7 / 12 : ℝ) * √(1 - c) ≤ q 1 / l := by rw [← hhh, hr 1]; exact hy
  have hYpos : 0 < b 0 := div_pos ((mul_pos (by norm_num : (0 : ℝ) < 2) (hu 0)).trans hs) hl
  change (6 * h - 2) * k ≤ N at hn₆
  change 3 * h * k ^ 2 ≤ 1 at hR₃
  change k ^ 2 < c / (2 * h ^ 2) ∨ k ^ 2 < 4 / (25 * h) at hsm
  rw [hhh] at hProd hM hn₆ hR₃ hsm hp0 hp1 hp2
  exact ⟨⟨l, c, k, H, K, w, g, M, hl, hhs, hc, hc3, hk, hk₁, hH, hH₁, hHK, hHK₁,
    hw, div_nonneg hγ hl.le, hsum₀, hProd, hn₂, hn₆, hYbound, hM, hFirst, hR₃, hV,
    hsm, hp0, hp1, hp2, hx4, hYpos, hX', hY', hCube'⟩⟩

end SPR.N7
