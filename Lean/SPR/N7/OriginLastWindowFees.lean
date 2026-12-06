import SPR.N7.LastWordZeroConstantLongReadout
import SPR.N7.OriginLastSmallWindow
import SPR.N7.OriginLastRepaidWindow
import SPR.N7.LastWordLateTransport

/-!
# Two payments at the same long-window contact

The first payment recovers the sharp late-gap restriction from the
actual upper charges. The second uses that restriction and the
Bernstein inequality to pay the refined late fee.
-/

namespace SPR.N7

/-- The same late affine distance, positive chord slope and physical fee. -/
structure LastWordLongPayment (p : Fin 3 → ℝ) (x : Fin 7 → ℝ) (T h K : ℝ) : Prop where
  affine :
    let S (t : ℝ) := √(t ^ 2 + 4 * h)
    0 < S (p 0) + (S (p 1) - S (p 0)) / (p 1 - p 0) * (x 4 - p 0)
  slope :
    let H := lastWordFlatLateHeight h (p 0) (x 0) (x 1)
    0 < (T - p 1) * (1 - H (p 1) / H (x 4)) / (x 4 - p 1)
  moves :
    let S (t : ℝ) := √(t ^ 2 + 4 * h)
    let a := (S (p 1) - S (p 0)) / (p 1 - p 0)
    let l := S (p 0) + a * (x 4 - p 0)
    let j := ((S (p 2) - S (p 1)) / (p 2 - p 1) - a) / (p 2 - p 0)
    let H := lastWordFlatLateHeight h (p 0) (x 0) (x 1)
    K * min 1 (j * (x 4 - p 0) * (p 2 - x 4) * (T - p 1) / (l * (T - x 4))) ≤
      (T - p 1) * (1 - H (p 1) / H (x 4)) / (x 4 - p 1)

/-- The initial strict fee applies to the normalized genuine data
and pays the complete derivative allowance of an ordinary quadratic. -/
theorem LastWordZeroConstantLongReadout.initial_payment
    {p : Fin 3 → ℝ} {x : Fin 7 → ℝ} {C : LastWordZeroConstantChart p x}
    (A : LastWordZeroConstantLongReadout C)
    (hx : StrictMono (fun i ↦ lastWordLongNode C.center C.scale A.l (x i)))
    (hxs : lastWordLongNode C.center C.scale A.l (p 0) <
      lastWordLongNode C.center C.scale A.l (x 0))
    (hay : lastWordLongNode C.center C.scale A.l (x 1) <
      lastWordLongNode C.center C.scale A.l (p 1))
    (hyc : lastWordLongNode C.center C.scale A.l (p 1) <
      lastWordLongNode C.center C.scale A.l (x 3))
    (hzf : lastWordLongNode C.center C.scale A.l (p 2) <
      lastWordLongNode C.center C.scale A.l (x 6))
    (hfT : lastWordLongNode C.center C.scale A.l (x 6) < C.center / A.l) :
    let q (i : Fin 3) := lastWordLongNode C.center C.scale A.l (p i)
    let a (i : Fin 7) := lastWordLongNode C.center C.scale A.l (x i)
    let T := C.center / A.l
    ∃ K > 0, LastWordLongPayment q a T (1 - A.c) K ∧
      3 / 2 < K + (1 + lastWordFlatAngleIncrement T (1 - A.c) (a 3)) := by
  let q (i : Fin 3) := lastWordLongNode C.center C.scale A.l (p i)
  let a (i : Fin 7) := lastWordLongNode C.center C.scale A.l (x i)
  let T := C.center / A.l
  let h := 1 - A.c
  let ζ := A.H * A.K
  have hh : 0 < h := sub_pos.mpr (A.c_upper.trans (by norm_num))
  have hw := (inv_pos.mpr A.k_pos).trans A.w_pos
  have hζ : A.H ^ 2 < ζ := by rw [pow_two]; exact mul_lt_mul_of_pos_left A.offsets A.H_pos
  have hSum : A.w = A.k⁻¹ + A.c * A.k + A.H + ζ / A.H + h * (1 - ζ) / A.w := by
    have h₁ : ζ / A.H = A.K := mul_div_cancel_left₀ _ A.H_pos.ne'
    have h₂ : h * (1 - ζ) / A.w = A.g := by
      apply (div_eq_iff hw.ne').mpr
      simpa only [mul_comm A.g A.w] using A.frozen.symm
    rw [h₁, h₂]
    exact A.sum
  have hhead : 2 * A.c * A.k - 2 * (h + A.c ^ 2 * A.k ^ 2) / (A.w + A.c * A.k) < A.M :=
    (sub_le_self _ (by positivity [A.c_pos, A.k_pos])).trans_lt A.first_height
  have hX := A.first_product
  have hY := A.middle_product
  change (a 0 - q 0) * (a 1 - q 0) * (a 6 - q 0) =
    (a 4 - q 0) * (a 5 - q 0) * √((q 0) ^ 2 + 4 * h) at hX
  change (q 1 - a 0) * (q 1 - a 1) * (a 6 - q 1) =
    (a 4 - q 1) * (a 5 - q 1) * √((q 1) ^ 2 + 4 * h) at hY
  have hx₀ : q 0 = A.c * A.k - h / (A.c * A.k) := A.first
  have hy₀ : q 1 = A.k⁻¹ - h / A.k⁻¹ := A.middle
  have hz₀ : q 2 = A.w - h / A.w := A.last
  have hd₀ : a 4 = A.k⁻¹ + A.c * A.k + A.H := A.late
  change q 0 < a 0 at hxs
  change a 1 < q 1 at hay
  change q 1 < a 3 at hyc
  change q 2 < a 6 at hzf
  have hde := hx (show (4 : Fin 7) < 5 by decide)
  have hy := A.middle_bound
  change (7 / 12 : ℝ) * √h ≤ q 1 at hy
  have hde' : a 4 < a 5 := hde
  have hxs₀ := hx₀ ▸ hxs
  have hay₀ := hy₀ ▸ hay
  have hzf₀ := hz₀ ▸ hzf
  have hy₀' := hy₀ ▸ hy
  rw [hx₀] at hX
  rw [hy₀] at hY
  rw [hd₀] at hde' hX hY
  have hFee := directEnd_long_window_payment A.c_pos (A.c_upper.trans (by norm_num)).le
    A.k_pos A.k_upper A.H_pos A.H_upper hw hζ A.product hSum A.head_height hhead
    (hx (by decide : (0 : Fin 7) < 1)) (hx (by decide : (5 : Fin 7) < 6)) hfT zero_lt_one
    hxs₀ hay₀ hde' hzf₀ hy₀' (by simpa only [one_mul] using hX) (by simpa only [one_mul] using hY)
  have hyc' : q 1 ≤ a 3 := hyc.le
  have hcd : a 3 ≤ a 4 := (hx (by decide : (3 : Fin 7) < 4)).le
  have hRatio := lastWordFlat_actual_height_ratio hh hxs
    (hx (by decide : (0 : Fin 7) < 1)) hay
    (hyc.trans_le hcd)
  let S (t : ℝ) := √(t ^ 2 + 4 * h)
  let U (t : ℝ) := (t - a 0) * (t - a 1) / (t - q 0)
  let L₀ := (S (a 4) ^ 2 / S (q 1) ^ 2) / (U (a 4) / U (q 1))
  let b := (S (q 1) - S (q 0)) / (q 1 - q 0)
  let l := S (q 0) + b * (a 4 - q 0)
  let j := ((S (q 2) - S (q 1)) / (q 2 - q 1) - b) / (q 2 - q 0)
  let χ := j * (a 4 - q 0) * (q 2 - a 4) * (T - q 1) / (l * (T - a 4))
  let sD := (T - q 1) * (1 - L₀) / (a 4 - q 1)
  have hFee' : ∃ K > 0, 0 < l ∧
      0 < (j * (a 4 - q 0) * (a 4 - q 1) / l) ∧ 0 < sD ∧ K * min 1 χ ≤ sD ∧
      ∀ t ∈ Set.Icc (q 1) (a 4), 3 / 2 < K + (1 + lastWordFlatAngleIncrement T h t) := by
    dsimp only [l, j, b, χ, sD, L₀, U, S]
    rw [hx₀, hy₀, hz₀, hd₀]
    exact hFee
  obtain ⟨K, hK, hl, _, hs, hPay, hAngle⟩ := hFee'
  have hRat : lastWordFlatLateHeight h (q 0) (a 0) (a 1) (q 1) /
      lastWordFlatLateHeight h (q 0) (a 0) (a 1) (a 4) = L₀ := hRatio
  refine ⟨K, hK, ⟨hl, ?_, ?_⟩, hAngle (a 3) ⟨hyc', hcd⟩⟩
  · dsimp only
    rw [hRat]
    exact hs
  · dsimp only
    rw [hRat]
    exact hPay

end SPR.N7
