import SPR.N7.OriginLastWindowFees
import SPR.N7.LastWordFlatChargeBridge

/-!
# A flat fee excludes a real ordinary quadratic odd width

The common physical coordinate keeps the true moving pole and both
actual upper contacts. Once the angular fee plus the secant pays
three halves, the original weighted chord is impossible.
-/

namespace SPR.N7

open Polynomial

/-- Return any verified flat fee to the actual weighted chord. -/
theorem lastWord_flat_quadratic_odd_impossible {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    {m T h u v κ K : ℝ} {V : ℝ[X]}
    (F : LastWordPhysicalChargeReadout (fun i ↦ lastWordLatePhysical m T (p i))
      (fun i ↦ lastWordLatePhysical m T (x i)) u v
      (lastWordLatePhysicalCenter m T h) (lastWordLatePhysicalRadius m T h) V)
    (hm : 0 < m) (hh : 0 < h) (hκ : 0 < κ) (hK : 0 ≤ K)
    (hp : StrictMono p) (hx : StrictMono x)
    (hs : lastWordLatePhysicalCenter m T h < lastWordLatePhysical m T (x 0))
    (hps : p 0 < x 0)
    (hay : x 1 < p 1) (hyc : p 1 < x 3) (hez : x 5 < p 2) (hzf : p 2 < x 6) (hf : x 6 < T)
    (hub : u < lastWordLatePhysical m T (x 2)) (hcv : lastWordLatePhysical m T (x 3) < v)
    (hVd : V.natDegree ≤ 2) (hV : ∀ i, 0 ≤ V.coeff i)
    (hVc : 0 < V.eval (lastWordLatePhysical m T (x 3)))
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
        t < q (x 3))
    (P : LastWordLongPayment p x T h K)
    (hAngle : 3 / 2 ≤ K + (1 + lastWordFlatAngleIncrement T h (x 3))) : False := by
  let R := lastWordLatePhysical m T
  have hxT (i : Fin 7) : x i < T := (hx.monotone (Fin.le_last i)).trans_lt hf
  have hR {s t : ℝ} (hst : s < t) (ht : t < T) : R s < R t := by
    apply sub_pos.mp
    rw [lastWordLatePhysical_sub (hst.trans ht) ht]
    exact div_pos (mul_pos hm (sub_pos.mpr hst)) (mul_pos (sub_pos.mpr ht) (sub_pos.mpr (hst.trans ht)))
  have hxR : StrictMono (fun i ↦ R (x i)) := fun _ i hij ↦ hR (hx hij) (hxT i)
  have hb : 0 < R (x 2) := div_pos hm (sub_pos.mpr (hxT 2))
  have hc : 0 < R (x 3) := div_pos hm (sub_pos.mpr (hxT 3))
  have hP := lastWordLatePhysical_angle hm hh (hxT 3)
  have hJ := (lastWord_odd_width_order hV hVd hc hVc).2
  have hL := lastWord_flat_late_margin_of_physical_head F hm hh hκ hK hp hx hs hps hay hyc hez hzf hf hmove
    P.affine P.slope P.moves
  apply F.contradiction_of_late_margin hxR hb hub hcv (K := K)
  · rw [hP]
    norm_num at hJ
    linarith only [hJ, hAngle]
  · rw [hP]
    exact hL
  · exact hR hyc (hxT 3)

end SPR.N7
