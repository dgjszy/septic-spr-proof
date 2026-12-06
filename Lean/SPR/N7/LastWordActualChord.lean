import SPR.N7.LastWordHeightPartialFractions
import SPR.N7.LastWordAtomReadings

/-!
# The seven original heights force the strict physical chord

The reference has three genuine even poles. The two upper rows
retain their original odd width, and their values determine the
same two squared spectra as the lower rows. The positive seven
weights give the strict two-atom chord with no choice of new points.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- At the actual early and late upper square contacts the common
odd width gives a strict negative sum of the two tangent charges. -/
theorem lastWord_actual_chord {F H V G : ℝ[X]} {t : Fin 7 → ℝ} {p : Fin 3 → ℝ}
    {ρ ν γ u v : ℝ} (ht : StrictMono t) (hp : StrictMono p)
    (hp₀ : 0 < p 0) (hps : p 0 < t 0) (hay : t 1 < p 1)
    (hby : t 2 < p 1) (hyc : p 1 < t 3)
    (hcd : t 3 < t 4) (hez : t 5 < p 2) (hzf : p 2 < t 6)
    (hub : u < t 2) (hcv : t 3 < v)
    (hρ : 0 < ρ) (hν : 0 < ν) (hγ : 0 < γ)
    (hF : F = C (-ρ) * nodeProduct p) (hH : H.natDegree ≤ 3) (hH₃ : H.coeff 3 ≤ 0)
    (hh : ∀ i, 0 < -((H.eval (t i) +
      (if i = 2 then V.eval (t 2) else 0) + (if i = 3 then V.eval (t 3) else 0)) /
        F.eval (t i)) / nodeDenominator t i)
    (hG : ∀ z, 0 < G.eval z)
    (hmid :
      let y := p 1
      let P := (y - t 0) * (y - t 1) * (t 6 - y)
      y * ν * lastWordOddWindow u v y * H.eval y = -(γ * P ^ 2))
    (hearly :
      let b := t 2
      let P := (b - t 0) * (b - t 1) * (t 6 - b)
      b * ν * lastWordOddWindow u v b * V.eval b = γ * P ^ 2)
    (hlate :
      let c := t 3
      let D := (t 4 - c) * (t 5 - c)
      c * ν * lastWordOddWindow u v c * V.eval c = D ^ 2 * G.eval c)
    (hspectral :
      let y := p 1
      let P := (y - t 0) * (y - t 1) * (t 6 - y)
      let D := (t 4 - y) * (t 5 - y)
      γ * P ^ 2 = D ^ 2 * G.eval y) :
    let b := t 2
    let y := p 1
    let c := t 3
    let P (z' : ℝ) := (z' - t 0) * (z' - t 1) * (t 6 - z')
    let D (z' : ℝ) := (t 4 - z') * (t 5 - z')
    let Sb := P b / D b
    let Sy := √(G.eval y / γ)
    let Sc := (G.eval c / γ) / (P c / D c)
    let E := lastWordEarlyFactor 0 (p 0) (p 2) b y Sb Sy
    let L := lastWordLateFactor 0 (p 0) (p 2) c y Sc Sy
    lastWordOddWindow u v b * lastWordEarlyCharge u v b y E +
      lastWordOddWindow u v c * lastWordLateCharge u v c y L < 0 := by
  let x := p 0
  let y := p 1
  let z := p 2
  let b := t 2
  let c := t 3
  let P (w : ℝ) := (w - t 0) * (w - t 1) * (t 6 - w)
  let D (w : ℝ) := (t 4 - w) * (t 5 - w)
  let X₀ := lastWordOuterWindow x z
  let q := lastWordOddWindow u v
  let Sb := P b / D b
  let Sy := √(G.eval y / γ)
  let Sc := (G.eval c / γ) / (P c / D c)
  have hxb : x < b := hps.trans (ht (by decide : (0 : Fin 7) < 2))
  have hcz : c < z := (hcd.trans (ht (by decide : (4 : Fin 7) < 5))).trans hez
  have hbc := hby.trans hyc
  have hfy : y < t 6 := hyc.trans (hcz.trans hzf)
  have hb := hp₀.trans hxb
  have hy := hb.trans hby
  have hc := hy.trans hyc
  have hbq : 0 < q b := mul_pos (sub_pos.mpr hub) (sub_pos.mpr (hbc.trans hcv))
  have hyq : 0 < q y := mul_pos (sub_pos.mpr (hub.trans hby)) (sub_pos.mpr (hyc.trans hcv))
  have hcq : 0 < q c := mul_pos (sub_pos.mpr (hub.trans hbc)) (sub_pos.mpr hcv)
  have hbX : 0 < X₀ b := mul_pos (sub_pos.mpr hxb) (sub_pos.mpr (hbc.trans hcz))
  have hyX : 0 < X₀ y := mul_pos (sub_pos.mpr (hxb.trans hby)) (sub_pos.mpr (hyc.trans hcz))
  have hcX : 0 < X₀ c := mul_pos (sub_pos.mpr (hxb.trans hbc)) (sub_pos.mpr hcz)
  have hP {w : ℝ} (hw : t 1 < w) (hwf : w < t 6) : 0 < P w :=
    mul_pos (mul_pos (sub_pos.mpr ((ht (by decide : (0 : Fin 7) < 1)).trans hw))
      (sub_pos.mpr hw)) (sub_pos.mpr hwf)
  have hD {w : ℝ} (hw : w < t 4) : 0 < D w :=
    mul_pos (sub_pos.mpr hw) (sub_pos.mpr (hw.trans (ht (by decide : (4 : Fin 7) < 5))))
  have hPb := hP (ht (by decide : (1 : Fin 7) < 2)) (hby.trans hfy)
  have hPy := hP hay hfy
  have hPc := hP (hay.trans hyc) (hcz.trans hzf)
  have hDb := hD (hbc.trans hcd)
  have hDy := hD (hyc.trans hcd)
  have hDc := hD hcd
  have hSb : 0 < Sb := div_pos hPb hDb
  have hSy : 0 < Sy := Real.sqrt_pos.mpr (div_pos (hG y) hγ)
  have hSc : 0 < Sc := div_pos (div_pos (hG c) hγ) (div_pos hPc hDc)
  have hpne (i : Fin 7) (j : Fin 3) : p j ≠ t i := by
    fin_cases j
    · exact (hps.trans_le (ht.monotone (Fin.zero_le i))).ne
    · by_cases hi : i ≤ 2
      · exact (lt_of_le_of_lt (ht.monotone hi) hby).ne'
      · have hi' : (3 : Fin 7) ≤ i := by omega
        exact (hyc.trans_le (ht.monotone hi')).ne
    · by_cases hi : i ≤ 5
      · exact ((ht.monotone hi).trans_lt hez).ne'
      · have hi' : (6 : Fin 7) ≤ i := by omega
        exact (hzf.trans_le (ht.monotone hi')).ne
  have hFne (i : Fin 7) : F.eval (t i) ≠ 0 := by
    rw [hF, eval_mul, eval_C, eval_nodeProduct]
    exact mul_ne_zero (neg_ne_zero.mpr hρ.ne') (Finset.prod_ne_zero_iff.mpr
      (fun j _ ↦ sub_ne_zero.mpr (hpne i j).symm))
  obtain ⟨hκ, hpf⟩ := lastWord_source_partial_fractions hρ hp.injective hF hH hH₃
  have hweights := lastWord_source_height_weights hFne hpf hh
  let n (i : Fin 3) := -residue F H p i
  let A := -(V.eval b / F.eval b / nodeDenominator t 2)
  let B := -(V.eval c / F.eval c / nodeDenominator t 3)
  let η := n 1 / (nodeProduct t).eval y
  have hρF : F.leadingCoeff = -ρ := by
    rw [hF, leadingCoeff_mul, leadingCoeff_C, (nodeProduct_monic p).leadingCoeff, mul_one]
  have hRef : F = C F.leadingCoeff * nodeProduct p := by rw [hρF]; exact hF
  have hDiff : F.derivative.eval y = ρ * X₀ y := by
    change F.derivative.eval (p 1) = _
    rw [derivative_at_node hRef, hρF, eval_nodeOmit]
    rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide +kernel,
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2)]
    unfold X₀ lastWordOuterWindow x y z
    ring
  have hs : P y = D y * Sy := by
    apply (sq_eq_sq₀ hPy.le (mul_pos hDy hSy).le).mp
    change (P y) ^ 2 = (D y * √(G.eval y / γ)) ^ 2
    conv_rhs => rw [mul_pow, Real.sq_sqrt (div_nonneg (hG y).le hγ.le)]
    change γ * P y ^ 2 = D y ^ 2 * G.eval y at hspectral
    field_simp [hγ.ne']
    linear_combination hspectral
  have hzprod : (nodeProduct t).eval y = P y * D y * (y - b) * (c - y) := by
    rw [eval_nodeProduct]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    change (y - t 0) * ((y - t 1) * ((y - t 2) * ((y - t 3) * ((y - t 4) *
      ((y - t 5) * (y - t 6)))))) = _
    unfold P D b c
    ring
  have hZb : nodeDenominator t 2 = P b * D b * (c - b) := by
    unfold nodeDenominator
    rw [show Finset.univ.erase (2 : Fin 7) = {0, 1, 3, 4, 5, 6} by decide +kernel]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Fin.reduceEq, not_false_eq_true, or_self]
    unfold P D b c
    ring
  have hZc : nodeDenominator t 3 = -(P c * D c * (c - b)) := by
    unfold nodeDenominator
    rw [show Finset.univ.erase (3 : Fin 7) = {0, 1, 2, 4, 5, 6} by decide +kernel]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      Fin.reduceEq, not_false_eq_true, or_self]
    unfold P D b c
    ring
  have hFe (w : ℝ) : F.eval w = ρ * X₀ w * (w - y) := by
    rw [hF, eval_mul, eval_C, eval_nodeProduct, Fin.prod_univ_three]
    unfold X₀ lastWordOuterWindow x y z
    ring
  let A₀ := Sb / (b * q b * X₀ b * (y - b) * (c - b))
  let B₀ := Sc / (c * q c * X₀ c * (c - y) * (c - b))
  let η₀ := Sy / (y * q y * X₀ y * (y - b) * (c - y))
  let r := γ / (ρ * ν)
  have hr : 0 < r := div_pos hγ (mul_pos hρ hν)
  have hA₀ : 0 < A₀ := by dsimp only [A₀]; positivity
  have hB₀ : 0 < B₀ := by dsimp only [B₀]; positivity
  have hA : A = r * A₀ := by
    have he := lastWord_early_atom hν hb hbq hbX (sub_pos.mpr hby) (sub_pos.mpr hbc)
      hPb hDb hearly (B := -(X₀ b * (y - b))) (by ring) hZb
    have hFb : F.eval b = ρ * (-(X₀ b * (y - b))) := by rw [hFe]; ring
    unfold A
    rw [hFb]
    calc
      _ = ρ⁻¹ * (-(V.eval b / (-(X₀ b * (y - b))) / nodeDenominator t 2)) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ = r * A₀ := by rw [he]; unfold r A₀ Sb; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have hB : B = r * B₀ := by
    have hZc' : nodeDenominator t 3 = -P c * D c * (c - b) := by rw [hZc]; ring
    have he := lastWord_late_atom hγ hν hc hcq hcX (sub_pos.mpr hyc) (sub_pos.mpr hbc)
      hPc hDc hlate (B := X₀ c * (c - y)) rfl hZc'
    have hFc : F.eval c = ρ * (X₀ c * (c - y)) := by rw [hFe]; ring
    unfold B
    rw [hFc]
    calc
      _ = ρ⁻¹ * (-(V.eval c / (X₀ c * (c - y)) / nodeDenominator t 3)) := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ = r * B₀ := by rw [he]; unfold r B₀ Sc; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  have hη : η = r * η₀ := by
    have hn : n 1 = γ * P y ^ 2 / (y * (ρ * ν) * q y * X₀ y) := by
      unfold n residue
      change -(H.eval y / F.derivative.eval y) = _
      rw [hDiff]
      change y * ν * q y * H.eval y = -(γ * P y ^ 2) at hmid
      have hn' : -(H.eval y) = γ * P y ^ 2 / (y * ν * q y) := by
        apply (eq_div_iff (mul_pos (mul_pos hy hν) hyq).ne').mpr
        linear_combination -hmid
      rw [← neg_div, hn']
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    unfold η
    exact lastWord_middle_atom (mul_pos hρ hν) hy hyq hyX (sub_pos.mpr hby)
      (sub_pos.mpr hyc) hPy hDy hs hn hzprod
  have hgate (Q : ℝ[X]) (hQ : Q.natDegree ≤ 3) (hx : Q.eval x = 0)
      (hz : Q.eval z = 0) (hy : Q.eval y ≠ 0) :
      η * (Q.eval y) ^ 2 < A * (Q.eval b) ^ 2 + B * (Q.eval c) ^ 2 :=
    lastWord_height_two_atom_gate ht.injective p n hpne hκ hweights hQ hx hz hy
  have hschur := lastWord_two_atom_gate hxb hby hyc hcz
    (hA.symm ▸ mul_pos hr hA₀) (hB.symm ▸ mul_pos hr hB₀) hgate
  dsimp only at hschur
  rw [hη, hA, hB] at hschur
  have hchord := lastWord_schur_chord hp₀ hxb hby hyc hcz hub hcv hSb hSy hSc
    (by simpa only [sub_zero] using lastWord_schur_common_scale hr hA₀ hB₀ hschur)
  exact lastWord_chord_charge_neg hub hby hyc hcv hchord

end SPR.N7
