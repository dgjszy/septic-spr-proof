import SPR.N7.LastWordOddWidthOrder
import SPR.N7.LastWordPhysicalJetShapes
import SPR.N7.LastWordLateFactorReadout
import SPR.N7.LastWordEarlyJetCharge

/-!
# Both upper charges from the original ordinary odd width

The two actual zero jets and their common width give the strict
early lower bound and the exact late expression including the
mixed distance term. The residual amplitude retains its actual gain.
-/

namespace SPR.N7

open Polynomial

/-- Both physical upper contacts retain the common residual normalization
and the complete logarithmic order of the same ordinary odd width. -/
theorem lastWord_upper_charges_of_jets {x s a b y c d e z f u v α β Sy κ γ ν : ℝ}
    {V S₁ S₂ : ℝ[X]}
    (hx : 0 < x) (hxs : x < s) (hsa : s < a) (hab : a < b) (hby : b < y) (hyc : y < c)
    (hcd : c < d) (hde : d < e) (hez : e < z) (hzf : z < f)
    (hub : u < b) (hcv : c < v) (hβ : 0 < β) (hSy : 0 < Sy)
    (hκ : 0 < κ) (hγ : 0 < γ) (hν : 0 < ν)
    (hVb : 0 < V.eval b) (hVc : 0 < V.eval c)
    (hY : (y - s) * (y - a) * (f - y) = (d - y) * (e - y) * Sy)
    (hSy₂ : Sy ^ 2 = κ * lastWordLateDistanceSq α β y)
    (hS₁ : S₁ = C γ * ((X - C s) * (X - C a) * (C f - X)) ^ 2 -
      lastWordPhysicalOddMultiplier ν V * lastWordOddQuadratic u v)
    (hS₂ : S₂ = ((C d - X) * (C e - X)) ^ 2 *
      (C (γ * κ) * ((X - C α) ^ 2 + C (β ^ 2))) -
        lastWordPhysicalOddMultiplier ν V * lastWordOddQuadratic u v)
    (h0₁ : S₁.eval b = 0) (h1₁ : S₁.derivative.eval b = 0)
    (h0₂ : S₂.eval c = 0) (h1₂ : S₂.derivative.eval c = 0) :
    let Sb := lastWordLeftAmplitude s a d e f b
    let Sc := κ * lastWordLateDistanceSq α β c / lastWordLeftAmplitude s a d e f c
    let E := lastWordEarlyFactor 0 x z b y Sb Sy
    let L := lastWordLateFactor 0 x z c y Sc Sy
    let U := lastWordPhysicalOddMultiplier ν V
    let I := lastWordLateDistanceSq α β
    let H := lastWordLateHeight 0 x s a α β
    let j := c * V.derivative.eval c / V.eval c
    let A := (d - y) / (d - c) * ((e - y) / (e - c))
    let Z := (z - y) * (f - c) / ((z - c) * (f - y))
    (y - b) / ((b - a) * (b - s)) + 1 / (f - b) + (U.derivative.eval b / U.eval b) / 2 <
      lastWordEarlyCharge u v b y E ∧
    lastWordLateCharge u v c y L = A * (Z * (H c / H y) - 1) / (c - y) +
      (c - y) / ((d - c) * (e - c)) + (c * ((c - α) / I c)) / c - (1 + j) / (2 * c) := by
  let Sb := lastWordLeftAmplitude s a d e f b
  let Sc := κ * lastWordLateDistanceSq α β c / lastWordLeftAmplitude s a d e f c
  let E := lastWordEarlyFactor 0 x z b y Sb Sy
  let L := lastWordLateFactor 0 x z c y Sc Sy
  let U := lastWordPhysicalOddMultiplier ν V
  let I := lastWordLateDistanceSq α β
  let H := lastWordLateHeight 0 x s a α β
  let j := c * V.derivative.eval c / V.eval c
  let A := (d - y) / (d - c) * ((e - y) / (e - c))
  let Z := (z - y) * (f - c) / ((z - c) * (f - y))
  have hbc := hby.trans hyc
  have hcy := hyc.trans hcd
  have hb := hx.trans (hxs.trans (hsa.trans hab))
  have hc := hb.trans hbc
  have hbf := hbc.trans (hcd.trans (hde.trans (hez.trans hzf)))
  have hU₁ : 0 < U.eval b := lastWord_physical_oddMultiplier_pos hν hb hVb
  have hU₂ : 0 < U.eval c := lastWord_physical_oddMultiplier_pos hν hc hVc
  have hy : lastWordLeftAmplitude s a d e f y = Sy := by
    unfold lastWordLeftAmplitude
    apply (div_eq_iff (mul_pos (sub_pos.mpr hcy) (sub_pos.mpr (hcy.trans hde))).ne').mpr
    simpa [mul_comm] using hY
  have hEarly := lastWord_early_log_of_actual_jet (hsa.trans hab) hab hbf hub (hbc.trans hcv)
    hU₁ hS₁ h0₁ h1₁
  have hE := lastWord_early_factor_lower hx hxs hsa hab hby hcy hde hez hzf
  rw [hy] at hE
  refine ⟨lastWord_early_charge_lower hsa hab hby hub (hbc.trans hcv) hbf hE hEarly, ?_⟩
  have hLate := lastWord_late_log_of_actual_jet hcd (hcd.trans hde) (hub.trans hbc) hcv
    hβ (mul_pos hγ hκ) hU₂ hS₂ h0₂ h1₂
  have hu : U.derivative.eval c / U.eval c = (1 + j) / c := lastWord_width_log hν hc hVc
  rw [hu] at hLate
  have hLate' : lastWordOddWindowSlope u v c / (2 * lastWordOddWindow u v c) =
      -1 / (d - c) - 1 / (e - c) + (c - α) / I c - (1 + j) / (2 * (c - 0)) := by
    rw [hLate, sub_zero]
    ring
  have hL : L = A * (Z * (H c / H y)) :=
    lastWord_late_factor_product hx hxs hsa (hab.trans hby) hyc hcd hde hez hzf hSy hβ hκ hY hSy₂
  simpa only [sub_zero] using lastWord_late_charge_exact (u := u) (v := v) hc hyc hcd hde
    rfl hL hLate'

end SPR.N7
