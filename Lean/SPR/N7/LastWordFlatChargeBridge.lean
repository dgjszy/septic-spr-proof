import SPR.N7.LastWordPhysicalChargeGate
import SPR.N7.LastWordEvenMotionTransport

/-!
# The analytic late prices return to one original physical chart

One reciprocal denominator moves the two lower and upper contacts,
all reference poles, and the same residual. Both the moving cost
and angular term retain their exact original scales.
-/

namespace SPR.N7

open Polynomial

/-- The positive late quotient and flat fee supply the strict
physical late margin, including the mixed term. -/
theorem lastWord_flat_late_margin_of_physical_head {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    {m T h u v κ K : ℝ} {V : ℝ[X]}
    (F : LastWordPhysicalChargeReadout (fun i ↦ lastWordLatePhysical m T (p i))
      (fun i ↦ lastWordLatePhysical m T (x i)) u v
      (lastWordLatePhysicalCenter m T h) (lastWordLatePhysicalRadius m T h) V)
    (hm : 0 < m) (hh : 0 < h) (hκ : 0 < κ) (hK : 0 ≤ K)
    (hp : StrictMono p) (hx : StrictMono x)
    (hs : lastWordLatePhysicalCenter m T h < lastWordLatePhysical m T (x 0))
    (hps : p 0 < x 0)
    (hay : x 1 < p 1) (hyc : p 1 < x 3) (hez : x 5 < p 2) (hzf : p 2 < x 6) (hf : x 6 < T)
    (hmove :
      let q := lastWordLatePhysical m T
      let α := lastWordLatePhysicalCenter m T h
      let β := lastWordLatePhysicalRadius m T h
      let S (t : ℝ) := √(κ * lastWordLateDistanceSq α β t)
      let x' := q (p 0)
      let y' := q (p 1)
      let z' := q (p 2)
      let d' := q (x 4)
      let l := S x' + ((S y' - S x') / (y' - x')) * (d' - x')
      let j := ((S z' - S y') / (z' - y') - (S y' - S x') / (y' - x')) / (z' - x')
      0 < l → ∀ t ∈ Set.Ioo y' d', (d' - y') * (j * (d' - x') * (z' - d') / l) ≤ d' - t →
        t < q (x 3)) :
    let c := x 3
    let d := x 4
    let y := p 1
    let z := p 2
    let q := lastWordLatePhysical m T
    let c' := q c
    let d' := q d
    let e' := q (x 5)
    let y' := q y
    let S (t : ℝ) := √(t ^ 2 + 4 * h)
    let H := lastWordFlatLateHeight h (p 0) (x 0) (x 1)
    let l := S (p 0) + ((S y - S (p 0)) / (y - p 0)) * (d - p 0)
    let j := ((S z - S y) / (z - y) - (S y - S (p 0)) / (y - p 0)) / (z - p 0)
    let L₀ := H y / H d
    let χ := j * (d - p 0) * (z - d) * (T - y) / (l * (T - d))
    let J := (T - y) * (1 - L₀) / (d - y)
    let P := 1 + lastWordFlatAngleIncrement T h c
    let j' := c' * V.derivative.eval c' / V.eval c'
    0 < l → 0 < J → K * min 1 χ ≤ J →
      K + P - (1 + j') / 2 + c' * (c' - y') / ((d' - c') * (e' - c')) < c' * F.late := by
  let c := x 3
  let d := x 4
  let y := p 1
  let z := p 2
  let q := lastWordLatePhysical m T
  let c' := q c
  let d' := q d
  let e' := q (x 5)
  let y' := q y
  let α := lastWordLatePhysicalCenter m T h
  let β := lastWordLatePhysicalRadius m T h
  let S (t : ℝ) := √(t ^ 2 + 4 * h)
  let G (t : ℝ) := √(κ * lastWordLateDistanceSq α β t)
  let A := √κ * (m / √(T ^ 2 + 4 * h))
  let H := lastWordFlatLateHeight h (p 0) (x 0) (x 1)
  let l := S (p 0) + ((S y - S (p 0)) / (y - p 0)) * (d - p 0)
  let j := ((S z - S y) / (z - y) - (S y - S (p 0)) / (y - p 0)) / (z - p 0)
  let L₀ := H y / H d
  let χ := j * (d - p 0) * (z - d) * (T - y) / (l * (T - d))
  let J := (T - y) * (1 - L₀) / (d - y)
  let P := 1 + lastWordFlatAngleIncrement T h c
  let j' := c' * V.derivative.eval c' / V.eval c'
  change 0 < l → 0 < J → K * min 1 χ ≤ J →
    K + P - (1 + j') / 2 + c' * (c' - y') / ((d' - c') * (e' - c')) < c' * F.late
  intro hl hJ hFee
  have hzt := hzf.trans hf
  have hdez := (hx (by decide : (4 : Fin 7) < 5)).trans hez
  have hyd := hyc.trans (hx (by decide : (3 : Fin 7) < 4))
  have hp₀y : p 0 < y := hp (by decide)
  have hdt := hdez.trans hzt
  have hct := (hx (by decide : (3 : Fin 7) < 4)).trans hdt
  have hxt (i : Fin 7) : x i < T := (hx.monotone (Fin.le_last i)).trans_lt hf
  have hpt (i : Fin 3) : p i < T := (hp.monotone (Fin.le_last i)).trans_lt hzt
  have hMon {a b : ℝ} (hb : b < T) (hab : a < b) : q a < q b := by
    apply sub_pos.mp
    rw [lastWordLatePhysical_sub (hab.trans hb) hb]
    exact div_pos (mul_pos hm (sub_pos.mpr hab))
      (mul_pos (sub_pos.mpr hb) (sub_pos.mpr (hab.trans hb)))
  have hQx : StrictMono (fun i ↦ q (x i)) := fun _ i hij ↦ hMon (hxt i) (hx hij)
  have hp₀ : 0 < q (p 0) := div_pos hm (sub_pos.mpr (hpt 0))
  have hβ : 0 < β := by unfold β lastWordLatePhysicalRadius; positivity
  have hα : α < q (x 0) := hs
  have hA : 0 < A := by unfold A; positivity
  have hg {t : ℝ} (ht : t < T) : G (q t) = A * S t / (T - t) := by
    unfold G
    rw [Real.sqrt_mul hκ.le, lastWordLatePhysical_amplitude hm hh ht]
    unfold A S
    ring
  have hχ := lastWordLatePhysical_interpolation_cost (Sx := S (p 0)) (Sy := S y)
    (Sz := S z) hm hA hp₀y hyd hdez hzt
  have hxg := hg (hpt 0)
  have hyg := hg (hpt 1)
  have hzg := hg (hpt 2)
  have hMove : ∀ t ∈ Set.Ioo y' d', (d' - y') * χ ≤ d' - t → t < c' := by
    dsimp only at hmove
    rw [show √(κ * lastWordLateDistanceSq α β (q (p 0))) = G (q (p 0)) from rfl,
      show √(κ * lastWordLateDistanceSq α β (q (p 1))) = G (q (p 1)) from rfl,
      show √(κ * lastWordLateDistanceSq α β (q (p 2))) = G (q (p 2)) from rfl,
      hxg, hyg, hzg] at hmove
    intro t ht hPaid
    exact hmove (hχ.1.symm ▸ div_pos (mul_pos hA hl) (sub_pos.mpr hdt)) t ht
      (by rwa [hχ.2])
  have hJ' := lastWordLatePhysical_slope hm hh hps (hx (by decide : (0 : Fin 7) < 1)) hay hyd hdt
  change lastWordLateHeightSlope 0 (q (p 0)) (q (x 0)) (q (x 1)) α β y' d' = J at hJ'
  have hP := lastWordLatePhysical_angle hm hh hct
  change c' * (c' - α) / lastWordLateDistanceSq α β c' = P at hP
  have h := F.late_margin (χ := χ) hp₀ hQx (hMon (hxt 0) hps) (hMon (hpt 1) hay)
    (hMon hct hyc) (hMon hzt hez) (hMon hf hzf) hα hβ hK
  dsimp only at h
  rw [hJ', hP] at h
  exact h hJ hFee hMove


/-- A positive flat first contact in particular lies beyond the physical center. -/
theorem lastWord_flat_late_margin {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    {m T h u v κ K : ℝ} {V : ℝ[X]}
    (F : LastWordPhysicalChargeReadout (fun i ↦ lastWordLatePhysical m T (p i))
      (fun i ↦ lastWordLatePhysical m T (x i)) u v
      (lastWordLatePhysicalCenter m T h) (lastWordLatePhysicalRadius m T h) V)
    (hm : 0 < m) (hh : 0 < h) (hκ : 0 < κ) (hK : 0 ≤ K)
    (hp : StrictMono p) (hx : StrictMono x) (hs : 0 < x 0) (hps : p 0 < x 0)
    (hay : x 1 < p 1) (hyc : p 1 < x 3) (hez : x 5 < p 2) (hzf : p 2 < x 6) (hf : x 6 < T)
    (hmove :
      let q := lastWordLatePhysical m T
      let α := lastWordLatePhysicalCenter m T h
      let β := lastWordLatePhysicalRadius m T h
      let S (t : ℝ) := √(κ * lastWordLateDistanceSq α β t)
      let x' := q (p 0)
      let y' := q (p 1)
      let z' := q (p 2)
      let d' := q (x 4)
      let l := S x' + ((S y' - S x') / (y' - x')) * (d' - x')
      let j := ((S z' - S y') / (z' - y') - (S y' - S x') / (y' - x')) / (z' - x')
      0 < l → ∀ t ∈ Set.Ioo y' d', (d' - y') * (j * (d' - x') * (z' - d') / l) ≤ d' - t →
        t < q (x 3)) :
    let c := x 3
    let d := x 4
    let y := p 1
    let z := p 2
    let q := lastWordLatePhysical m T
    let c' := q c
    let d' := q d
    let e' := q (x 5)
    let y' := q y
    let S (t : ℝ) := √(t ^ 2 + 4 * h)
    let H := lastWordFlatLateHeight h (p 0) (x 0) (x 1)
    let l := S (p 0) + ((S y - S (p 0)) / (y - p 0)) * (d - p 0)
    let j := ((S z - S y) / (z - y) - (S y - S (p 0)) / (y - p 0)) / (z - p 0)
    let L₀ := H y / H d
    let χ := j * (d - p 0) * (z - d) * (T - y) / (l * (T - d))
    let J := (T - y) * (1 - L₀) / (d - y)
    let P := 1 + lastWordFlatAngleIncrement T h c
    let j' := c' * V.derivative.eval c' / V.eval c'
    0 < l → 0 < J → K * min 1 χ ≤ J →
      K + P - (1 + j') / 2 + c' * (c' - y') / ((d' - c') * (e' - c')) < c' * F.late := by
  have hxT := (hx.monotone (show (0 : Fin 7) ≤ 6 by decide)).trans_lt hf
  have hT : 0 < T := hs.trans hxT
  have hα : lastWordLatePhysicalCenter m T h < lastWordLatePhysical m T (x 0) := by
    unfold lastWordLatePhysicalCenter lastWordLatePhysical
    apply (div_lt_div_iff₀ (by positivity) (sub_pos.mpr hxT)).mpr
    nlinarith only [mul_pos hm (show 0 < 4 * h + T * x 0 by positivity)]
  exact lastWord_flat_late_margin_of_physical_head F hm hh hκ hK hp hx hα hps hay hyc hez hzf hf hmove

end SPR.N7
