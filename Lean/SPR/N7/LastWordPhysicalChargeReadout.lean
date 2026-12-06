import SPR.N7.LastWordActualUpperCharges

/-!
# Physical charge readings shared by the two original words

One pair of scalar charges uses the actual reference odd roots, the
original ordinary odd width, and the same quadratic residual.
The strict chord, early jet, and late jet keep their original points.
-/

namespace SPR.N7

open Polynomial

/-- The original two contact charges with the strict chord and exact jets. -/
structure LastWordPhysicalChargeReadout (p : Fin 3 → ℝ) (x : Fin 7 → ℝ)
    (u v α β : ℝ) (V : ℝ[X]) where
  early : ℝ
  late : ℝ
  early_pos : 0 < early
  chord : lastWordOddWindow u v (x 2) * early + lastWordOddWindow u v (x 3) * late < 0
  early_jet :
    let b := x 2
    let j := b * V.derivative.eval b / V.eval b
    (p 1 - b) / ((b - x 1) * (b - x 0)) + 1 / (x 6 - b) + (1 + j) / (2 * b) < early
  early_slope :
    let b := x 2
    lastWordOddWindowSlope u v b / (2 * lastWordOddWindow u v b) <
      1 / (b - x 1) + 1 / (b - x 0)
  late_slope :
    let c := x 3
    let j := c * V.derivative.eval c / V.eval c
    lastWordOddWindowSlope u v c / (2 * lastWordOddWindow u v c) =
      -1 / (x 4 - c) - 1 / (x 5 - c) + (c - α) / lastWordLateDistanceSq α β c -
        (1 + j) / (2 * c)
  late_jet :
    let y := p 1
    let z := p 2
    let c := x 3
    let d := x 4
    let e := x 5
    let f := x 6
    let H := lastWordLateHeight 0 (p 0) (x 0) (x 1) α β
    let P := c * (c - α) / lastWordLateDistanceSq α β c
    let j := c * V.derivative.eval c / V.eval c
    let A := (d - y) / (d - c) * ((e - y) / (e - c))
    let Z := (z - y) * (f - c) / ((z - c) * (f - y))
    late = A * (Z * (H c / H y) - 1) / (c - y) +
      (c - y) / ((d - c) * (e - c)) + P / c - (1 + j) / (2 * c)

/-- The actual polynomial jets and the strict chord yield the
physical charges without changing the residual's amplitude. -/
theorem lastWord_physical_charge_readout {p : Fin 3 → ℝ} {x : Fin 7 → ℝ}
    {u v α β κ γ ν : ℝ} {V S₁ S₂ G : ℝ[X]}
    (hx₀ : 0 < p 0) (hx : StrictMono x) (hpx : p 0 < x 0)
    (hby : x 2 < p 1) (hyc : p 1 < x 3) (hez : x 5 < p 2) (hzf : p 2 < x 6)
    (hub : u < x 2) (hcv : x 3 < v) (hβ : 0 < β) (hκ : 0 < κ) (hγ : 0 < γ) (hν : 0 < ν)
    (hVd : V.natDegree ≤ 3) (hV : ∀ i, 0 ≤ V.coeff i)
    (hVb : 0 < V.eval (x 2)) (hVc : 0 < V.eval (x 3))
    (hG : G = C (γ * κ) * ((X - C α) ^ 2 + C (β ^ 2)))
    (hY : (p 1 - x 0) * (p 1 - x 1) * (x 6 - p 1) =
      (x 4 - p 1) * (x 5 - p 1) * √(G.eval (p 1) / γ))
    (hS₁ : S₁ = C γ * ((X - C (x 0)) * (X - C (x 1)) * (C (x 6) - X)) ^ 2 -
      lastWordPhysicalOddMultiplier ν V * lastWordOddQuadratic u v)
    (hS₂ : S₂ = ((C (x 4) - X) * (C (x 5) - X)) ^ 2 * G -
        lastWordPhysicalOddMultiplier ν V * lastWordOddQuadratic u v)
    (h0₁ : S₁.eval (x 2) = 0) (h1₁ : S₁.derivative.eval (x 2) = 0)
    (h0₂ : S₂.eval (x 3) = 0) (h1₂ : S₂.derivative.eval (x 3) = 0)
    (hchord :
      let b := x 2
      let c := x 3
      let Sy := √(G.eval (p 1) / γ)
      let Sb := lastWordLeftAmplitude (x 0) (x 1) (x 4) (x 5) (x 6) b
      let Sc := (G.eval c / γ) / lastWordLeftAmplitude (x 0) (x 1) (x 4) (x 5) (x 6) c
      lastWordOddWindow u v b * lastWordEarlyCharge u v b (p 1)
        (lastWordEarlyFactor 0 (p 0) (p 2) b (p 1) Sb Sy) +
      lastWordOddWindow u v c * lastWordLateCharge u v c (p 1)
        (lastWordLateFactor 0 (p 0) (p 2) c (p 1) Sc Sy) < 0) :
    Nonempty (LastWordPhysicalChargeReadout p x u v α β V) := by
  let s := x 0
  let a := x 1
  let b := x 2
  let c := x 3
  let d := x 4
  let e := x 5
  let f := x 6
  let y := p 1
  let z := p 2
  let I := lastWordLateDistanceSq α β
  let H := lastWordLateHeight 0 (p 0) s a α β
  let Sb := lastWordLeftAmplitude s a d e f b
  let Sy := √(G.eval y / γ)
  let Sc := κ * I c / lastWordLeftAmplitude s a d e f c
  let Mb := lastWordEarlyCharge u v b y (lastWordEarlyFactor 0 (p 0) z b y Sb Sy)
  let Mc := lastWordLateCharge u v c y (lastWordLateFactor 0 (p 0) z c y Sc Sy)
  have hI (t : ℝ) : 0 < I t := by unfold I lastWordLateDistanceSq; positivity
  have hEval (t : ℝ) : G.eval t / γ = κ * I t := by
    rw [hG]
    simp only [eval_mul, eval_C, eval_add, eval_sub, eval_pow, eval_X, I, lastWordLateDistanceSq]
    field_simp [hγ.ne']
  have hSy : 0 < Sy := Real.sqrt_pos.mpr (by rw [hEval]; exact mul_pos hκ (hI y))
  have hSy₂ : Sy ^ 2 = κ * I y := by
    unfold Sy
    rw [hEval, Real.sq_sqrt (mul_pos hκ (hI y)).le]
  have hbc : b < c := hx (by decide)
  have hb : 0 < b := hx₀.trans (hpx.trans (hx (by decide : (0 : Fin 7) < 2)))
  have hc := hb.trans hbc
  have hsa : s < a := hx (by decide)
  have hab : a < b := hx (by decide)
  have hcd : c < d := hx (by decide)
  have hde : d < e := hx (by decide)
  have hbf : b < f := hx (by decide)
  have hS₂' := hS₂
  rw [hG] at hS₂'
  obtain ⟨hEb, hLc⟩ := lastWord_upper_charges_of_jets hx₀ hpx hsa hab hby hyc hcd hde hez hzf
    hub hcv hβ hSy hκ hγ hν hVb hVc hY hSy₂ hS₁ hS₂' h0₁ h1₁ h0₂ h1₂
  have hLog : (lastWordPhysicalOddMultiplier ν V).derivative.eval b /
      (lastWordPhysicalOddMultiplier ν V).eval b = (1 + b * V.derivative.eval b / V.eval b) / b :=
    lastWord_width_log hν hb hVb
  rw [hLog] at hEb
  rw [div_div] at hEb
  have hE' : (y - b) / ((b - a) * (b - s)) + 1 / (f - b) +
      (1 + b * V.derivative.eval b / V.eval b) / (2 * b) < Mb := by
    simpa only [mul_comm b 2] using hEb
  have hMb : 0 < Mb := by
    have hj := (lastWord_odd_width_order hV hVd hb hVb).1
    have h₁ := div_pos (sub_pos.mpr hby) (mul_pos (sub_pos.mpr hab) (sub_pos.mpr (hsa.trans hab)))
    have h₂ := div_pos zero_lt_one (sub_pos.mpr hbf)
    have h₃ : 0 < (1 + b * V.derivative.eval b / V.eval b) / (2 * b) :=
      div_pos (add_pos_of_pos_of_nonneg zero_lt_one hj) (mul_pos (by norm_num) hb)
    linarith only [h₁, h₂, h₃, hE']
  have hChord : lastWordOddWindow u v b * Mb + lastWordOddWindow u v c * Mc < 0 := by
    dsimp only at hchord
    rw [hEval (x 3)] at hchord
    exact hchord
  have hbcv := hbc.trans hcv
  have hUB := lastWord_physical_oddMultiplier_pos hν hb hVb
  have hUC := lastWord_physical_oddMultiplier_pos hν hc hVc
  have hSlopeB := lastWord_early_log_of_actual_jet (hsa.trans hab) hab hbf hub hbcv
    hUB hS₁ h0₁ h1₁
  have hSlopeC := lastWord_late_log_of_actual_jet hcd (hcd.trans hde) (hub.trans hbc) hcv
    hβ (mul_pos hγ hκ) hUC hS₂' h0₂ h1₂
  have hLogC : (lastWordPhysicalOddMultiplier ν V).derivative.eval c /
      (lastWordPhysicalOddMultiplier ν V).eval c = (1 + c * V.derivative.eval c / V.eval c) / c :=
    lastWord_width_log hν hc hVc
  rw [hLog] at hSlopeB
  rw [hLogC, div_div, mul_comm c 2] at hSlopeC
  have hK : 0 < (1 + b * V.derivative.eval b / V.eval b) / b :=
    div_pos (add_pos_of_pos_of_nonneg zero_lt_one (lastWord_odd_width_order hV hVd hb hVb).1) hb
  have hSlopeB' : lastWordOddWindowSlope u v b / (2 * lastWordOddWindow u v b) <
      1 / (b - a) + 1 / (b - s) := by
    rw [hSlopeB]
    linarith only [div_pos zero_lt_one (sub_pos.mpr hbf), hK]
  refine ⟨⟨Mb, Mc, hMb, hChord, hE', hSlopeB', hSlopeC, ?_⟩⟩
  dsimp only at hLc ⊢
  simpa only [← mul_div_assoc] using hLc

end SPR.N7
