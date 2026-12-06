import SPR.N7.InfiniteSquareActualPrices
import SPR.N7.InfiniteSquareSignPolynomials

/-!
# The exact eight signs on the open infinite-exterior cube

The rational coordinates preserve the positive real heights.
Each cleared coefficient is expressed as its original price
times a strictly positive product of the common denominators.
-/

namespace SPR.N7

open Set

namespace InfiniteSquareActualPrices

variable (F : InfiniteSquareActualPrices)

/-- The three open amplitude coordinates represent the original prices. -/
theorem cube_coordinates :
    ∃ k ∈ Ioo (0 : ℝ) 1, ∃ h ∈ Ioo (0 : ℝ) 1, ∃ y ∈ Ioo (0 : ℝ) 1,
      let g := k * h
      let dt := 1 + 2 * g + k ^ 2
      let Z := 1 + k - (1 - k) * y ^ 2
      F.g = g ∧ 0 < Z ∧ F.t = 2 * k ^ 2 * (1 + g) / dt ∧
        F.a = 2 * k * y / Z ∧ F.B = k * (1 + k + (1 - k) * y ^ 2) / Z := by
  let b := F.t * (1 + 2 * F.g) / (2 + 2 * F.g - F.t)
  let k := Real.sqrt b
  let h := F.g / k
  have hd : 0 < 2 + 2 * F.g - F.t := by linarith only [F.g_pos, F.t_lt_one]
  have hb : 0 < b := div_pos (mul_pos F.t_pos (by linarith only [F.g_pos])) hd
  have hk : 0 < k := Real.sqrt_pos.mpr hb
  have hk₂ : k ^ 2 = b := Real.sq_sqrt hb.le
  have hb₁ : b < 1 := by
    apply (div_lt_one hd).mpr
    have h := mul_pos (sub_pos.mpr F.t_lt_one) (by linarith only [F.g_pos] :
      0 < 2 + 2 * F.g)
    nlinarith only [h]
  have hk₁ : k < 1 := by
    apply (sq_lt_sq₀ hk.le zero_le_one).mp
    rw [hk₂, one_pow]
    exact hb₁
  have hbt : F.t ^ 2 < b := by
    apply (lt_div_iff₀ hd).mpr
    have h := mul_pos (mul_pos F.t_pos (sub_pos.mpr F.t_lt_one))
      (by linarith only [F.t_lt_one, F.g_pos] : 0 < 1 - F.t + 2 * F.g)
    nlinarith only [h]
  have htt : F.t < k := (sq_lt_sq₀ F.t_pos.le hk.le).mp (hk₂.symm ▸ hbt)
  have hh : 0 < h := div_pos F.g_pos hk
  have hh₁ : h < 1 := (div_lt_one hk).mpr (F.g_lt_t.trans htt)
  have hg : F.g = k * h := (mul_div_cancel₀ _ hk.ne').symm
  have heq : F.B ^ 2 = k ^ 2 + (1 - k ^ 2) * F.a ^ 2 := by
    rw [hk₂]
    exact F.conic
  obtain ⟨y, hy, hyZ, ha, hB⟩ := infiniteSquare_conic_param F.a_mem
    (F.t_pos.trans F.B_gt_t) ⟨hk, hk₁⟩ heq
  refine ⟨k, ⟨hk, hk₁⟩, h, ⟨hh, hh₁⟩, y, hy, hg, hyZ, ?_, ha, hB⟩
  rw [← hg]
  apply (eq_div_iff (show 0 < 1 + 2 * F.g + k ^ 2 by positivity [F.g_pos]).ne').mpr
  have hbprod : k ^ 2 * (2 + 2 * F.g - F.t) = F.t * (1 + 2 * F.g) := by
    rw [hk₂]
    exact div_mul_cancel₀ _ hd.ne'
  linear_combination -hbprod

private theorem infinite_square_constant_clearing (e g a i d z c : ℝ) :
    (d * e + g * d) * (z ^ 2 * c * i) + 2 * (z * a) * z * c * (d * e) +
      2 * (z * a) ^ 2 * c * (d * e - d) =
      d * z ^ 2 * c * ((e + g) * i + 2 * a * e + 2 * a ^ 2 * (e - 1)) := by
  ring

private theorem infinite_square_linear_clearing (e g a i d z c s t : ℝ) :
    (z * a) ^ 2 * c * d * s + z ^ 2 * c * i *
      (2 * (d * e) * s - d * (s * (1 - t) * (1 + 2 * g) + 3 * g ^ 2 * s)) =
      d * z ^ 2 * c * s * (a ^ 2 + i * (2 * e - (1 - t) * (1 + 2 * g) - 3 * g ^ 2)) := by
  ring

private theorem infinite_square_discriminant_clearing (d z L t a b u v : ℝ) :
    (d ^ 2 * z ^ 3 * L) ^ 2 - 4 * (d * (1 - t)) * d * (z * a) ^ 2 *
      (z * b) ^ 2 * (d * z * u) * (d * z * v) =
        d ^ 4 * z ^ 6 * (L ^ 2 - 4 * (1 - t) * a ^ 2 * b ^ 2 * u * v) := by
  ring

set_option maxHeartbeats 2000000 in
/-- Exactly one cleared comparison may have equality, corresponding
to the true constant ordinary width at the same infinite endpoint. -/
theorem cube_signs (F : InfiniteSquareActualPrices) :
    ∃ k ∈ Ioo (0 : ℝ) 1, ∃ h ∈ Ioo (0 : ℝ) 1, ∃ y ∈ Ioo (0 : ℝ) 1,
      let P := infiniteSquareCubeSigns (fun n : ℤ ↦ (n : ℝ)) k h y
      ∀ i : Fin 8, if i = 4 then 0 ≤ P i else 0 < P i := by
  obtain ⟨k, hk, h, hh, y, hy, hg, hZ, ht, ha, hB⟩ := F.cube_coordinates
  let g := k * h
  let dt := 1 + 2 * g + k ^ 2
  let Z := 1 + k - (1 - k) * y ^ 2
  let T := 2 * k ^ 2 * (1 + g)
  let w := dt - T
  let J := T - g * dt
  let a := 2 * k * y
  let B := k * (1 + k + (1 - k) * y ^ 2)
  let N := w * a + dt * B - T * Z
  let A := J * B - g * dt * a
  let A₀ := w * B - g * dt * (Z - B)
  let At := J * Z - (w + g * dt) * a
  let en := w * A
  let ed := dt * N
  let di := 2 * (1 + g) * (1 + 2 * g)
  let i₂ := dt * (Z ^ 2 - a ^ 2)
  let i₁ := (w + 2 * g * dt) * (Z ^ 2 - a ^ 2)
  let L := T * A * Z ^ 2 - w * a ^ 2 * A₀ - dt * B ^ 2 * At
  let N₀ := (infiniteSquarePrices F.t F.g F.a F.B).1
  let W := (infiniteSquarePrices F.t F.g F.a F.B).2.1
  let W₀ := (infiniteSquarePrices F.t F.g F.a F.B).2.2.1
  let Wt := (infiniteSquarePrices F.t F.g F.a F.B).2.2.2
  let L₀ := F.t * W - (1 - F.t) * F.a ^ 2 * W₀ - F.B ^ 2 * Wt
  let i₂₀ := (1 - F.a ^ 2) / (2 + 2 * F.g - F.t)
  let i₁₀ := (1 + 2 * F.g - F.t) * i₂₀
  have hdt : 0 < dt := by
    have hk₀ := hk.1
    have hh₀ := hh.1
    unfold dt g
    positivity
  have hTf : T = dt * F.t := by
    change F.t = T / dt at ht
    exact ((eq_div_iff hdt.ne').mp ht).symm.trans (mul_comm _ _)
  have haw : a = Z * F.a := by
    change F.a = a / Z at ha
    exact ((eq_div_iff hZ.ne').mp ha).symm.trans (mul_comm _ _)
  have hBw : B = Z * F.B := by
    change F.B = B / Z at hB
    exact ((eq_div_iff hZ.ne').mp hB).symm.trans (mul_comm _ _)
  have hw : w = dt * (1 - F.t) := by unfold w; rw [hTf]; ring
  have hJ : J = dt * (F.t - F.g) := by unfold J; rw [hTf, hg]; ring
  have hN : N = dt * Z * N₀ := by
    unfold N N₀ infiniteSquarePrices
    rw [hw, haw, hBw, hTf]
    ring
  have hA : A = dt * Z * W := by
    unfold A W infiniteSquarePrices
    rw [hJ, hBw, haw, hg]
    ring
  have hA₀ : A₀ = dt * Z * W₀ := by
    unfold A₀ W₀ infiniteSquarePrices
    rw [hw, hBw, hg]
    ring
  have hAt : At = dt * Z * Wt := by
    unfold At Wt infiniteSquarePrices
    rw [hJ, hw, haw, hg]
    ring
  obtain ⟨hN₀, hW, hW₀, hWt, he, _, _⟩ := infiniteSquare_price_identities
    F.t_pos F.t_lt_one F.a_mem.1 F.B_gt_t F.e_pos F.Kzero_pos F.Kfirst_pos F.contact_eq
  have hed : 0 < ed := by unfold ed; rw [hN]; positivity
  have hen : en = ed * F.e := by
    unfold en ed
    rw [hw, hA, hN]
    change F.e * N₀ = (1 - F.t) * W at he
    linear_combination -dt ^ 2 * Z * he
  have hdi : di = dt * (2 + 2 * F.g - F.t) := by
    unfold di dt at hTf ⊢
    rw [hg] at *
    unfold T at hTf
    linear_combination -hTf
  have hd : 0 < di := by rw [hdi]; exact mul_pos hdt (by linarith only [F.g_pos, F.t_lt_one])
  have hi₂ : i₂ = Z ^ 2 * di * i₂₀ := by
    unfold i₂ i₂₀
    rw [haw, hdi]
    let D := 2 + 2 * F.g - F.t
    have hD : 0 < D := by unfold D; linarith only [F.g_pos, F.t_lt_one]
    have hcancel : D * ((1 - F.a ^ 2) / D) = 1 - F.a ^ 2 := mul_div_cancel₀ _ hD.ne'
    change dt * (Z ^ 2 - (Z * F.a) ^ 2) = Z ^ 2 * (dt * D) * ((1 - F.a ^ 2) / D)
    calc
      _ = Z ^ 2 * dt * (1 - F.a ^ 2) := by ring
      _ = Z ^ 2 * dt * (D * ((1 - F.a ^ 2) / D)) := by rw [hcancel]
      _ = _ := by ring
  have hi₁ : i₁ = Z ^ 2 * di * i₁₀ := by
    have heq : w + 2 * g * dt = dt * (1 + 2 * F.g - F.t) := by
      rw [hw, hg]
      ring
    have hi₂' : dt * (Z ^ 2 - a ^ 2) = Z ^ 2 * di * i₂₀ := hi₂
    unfold i₁ i₁₀
    rw [heq]
    linear_combination (1 + 2 * F.g - F.t) * hi₂'
  have hL : L = dt ^ 2 * Z ^ 3 * L₀ := by
    unfold L L₀
    rw [hTf, hA, hw, haw, hA₀, hBw, hAt]
    ring
  have hstrict := infiniteSquare_price_discriminants F.t_pos F.t_lt_one F.a_mem.1 F.B_gt_t
    F.e_pos F.Kzero_pos F.Kfirst_pos F.contact_eq F.strict_price
  refine ⟨k, hk, h, hh, y, hy, ?_⟩
  dsimp only
  intro i
  fin_cases i <;> split_ifs with hi <;> try (exfalso; revert hi; decide)
  all_goals
    simp only [infiniteSquareCubeSigns, infiniteSquareCubeDenominators, Int.cast_ofNat,
      Int.cast_one]
  · change 0 < J
    rw [hJ]
    exact mul_pos hdt (sub_pos.mpr F.g_lt_t)
  · change 0 < A
    rw [hA]
    exact mul_pos (mul_pos hdt hZ) hW
  · change 0 < A₀
    rw [hA₀]
    exact mul_pos (mul_pos hdt hZ) hW₀
  · change 0 < At
    rw [hAt]
    exact mul_pos (mul_pos hdt hZ) hWt
  · change 0 ≤ (en + g * ed) * i₁ + 2 * a * Z * di * en + 2 * a ^ 2 * di * (en - ed)
    have h := mul_nonneg (mul_nonneg (mul_nonneg hed.le (sq_nonneg Z)) hd.le) F.constant_budget
    change 0 ≤ ed * Z ^ 2 * di * ((F.e + F.g) * i₁₀ + 2 * F.a * F.e +
      2 * F.a ^ 2 * (F.e - 1)) at h
    rw [hen, hi₁, haw, infinite_square_constant_clearing]
    rwa [show g = F.g from hg.symm]
  · change 0 < a ^ 2 * di * ed * dt + i₂ *
      (2 * en * dt - ed * (w * (1 + 2 * g) + 3 * g ^ 2 * dt))
    have h := mul_pos (mul_pos (mul_pos (mul_pos hed (sq_pos_of_pos hZ)) hd) hdt) F.linear_budget
    change 0 < ed * Z ^ 2 * di * dt *
      (F.a ^ 2 + i₂₀ * (2 * F.e - (1 - F.t) * (1 + 2 * F.g) - 3 * F.g ^ 2)) at h
    rw [hen, hi₂, hw, haw, infinite_square_linear_clearing]
    rwa [show g = F.g from hg.symm]
  · change 0 < L
    rw [hL]
    exact mul_pos (mul_pos (sq_pos_of_pos hdt) (pow_pos hZ 3)) hstrict.1
  · change 0 < L ^ 2 - 4 * w * dt * a ^ 2 * B ^ 2 * A₀ * At
    have h := mul_pos (mul_pos (pow_pos hdt 4) (pow_pos hZ 6)) hstrict.2
    change 0 < dt ^ 4 * Z ^ 6 * (L₀ ^ 2 - 4 * (1 - F.t) * F.a ^ 2 * F.B ^ 2 * W₀ * Wt) at h
    rw [hL, hw, haw, hBw, hA₀, hAt, infinite_square_discriminant_clearing]
    exact h

end InfiniteSquareActualPrices

end SPR.N7
