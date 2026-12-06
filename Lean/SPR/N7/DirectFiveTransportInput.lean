import SPR.N7.DirectFiveCostBounds
import SPR.N7.DirectHermite

/-!
# The original input to the direct five-contact transport

Strict Hurwitz interlacing gives a positive lower residual at the
first actual even root. The original odd reference polynomial is
also the cubic Hermite interpolant determined by the two lower contacts.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

namespace DirectFiveSpectra

variable {K : Box 7} {B : ℝ[X]} (E : DirectFiveSpectra K B)

private theorem head_eq_lower_even (hs : K.Stable) :
    E.upperEvenRoots 0 = (sourceRoots hs (parityCorner_mem K true false)).even 0 := by
  let f := E.upperEvenRoots 0
  let hK := parityCorner_mem K true false
  let R := sourceRoots hs hK
  have hfg : f < E.upperEvenRoots 1 := E.first_even_before_first_pole.trans
    (E.first_pole_before.trans E.second_even_gap.1)
  have hfz : f < E.upperEvenRoots 2 := E.first_even_before_first_pole.trans
    (E.first_pole_before.trans ((E.nodes_order (by decide : (0 : Fin 5) < 2)).trans
      E.third_even_gap.1))
  obtain ⟨hscale, hfactor⟩ := septic_even_axis_eval_scaled hK.1 hK.2.1 (hs _ hK)
  have heval (t : ℝ) : (evenEnd K true).eval t = (parityCorner K true false).coeff 6 *
      ((R.even 0 - t) * (R.even 1 - t) * (R.even 2 - t)) := by
    rw [← evenAxis_parityCorner K true false]
    exact hfactor t
  have hzeroF : (evenEnd K true).eval f = 0 := by rw [E.upper_even]; simp [f]
  have hzeroR : (evenEnd K true).eval (R.even 0) = 0 := by rw [heval]; simp
  change f = R.even 0
  apply le_antisymm
  · by_contra! h
    rw [E.upper_even] at hzeroR
    exact (mul_pos E.upper_even_scale_pos
      (mul_pos (mul_pos (sub_pos.mpr h) (sub_pos.mpr (h.trans hfg)))
        (sub_pos.mpr (h.trans hfz)))).ne' hzeroR
  · by_contra! h
    rw [heval] at hzeroF
    exact (mul_pos hscale
      (mul_pos (mul_pos (sub_pos.mpr h) (sub_pos.mpr (h.trans (R.even_order (by decide)))))
        (sub_pos.mpr (h.trans (R.even_order (by decide)))))).ne' hzeroF

/-- The weak lower residual is strictly positive at the physical head root.
This follows from strict interlacing of the actual lower corner. -/
theorem headResidual_pos (hs : K.Stable) : 0 < E.residual.eval (E.upperEvenRoots 0) := by
  let f := E.upperEvenRoots 0
  let hK := parityCorner_mem K true false
  let R := sourceRoots hs hK
  have hOdd : 0 < (oddEnd K false).eval f := by
    have hroot : f = R.even 0 := E.head_eq_lower_even hs
    rw [← oddAxis_parityCorner K true false, hroot]
    rw [septic_odd_axis_eval hK.1 hK.2.1 (hs _ hK)]
    exact mul_pos (mul_pos (sub_pos.mpr (R.even_before_odd 0 0 (by decide)))
      (sub_pos.mpr (R.even_before_odd 0 1 (by decide))))
      (sub_pos.mpr (R.even_before_odd 0 2 (by decide)))
  have hF : (evenEnd K true).eval f = 0 := by rw [E.upper_even]; simp [f]
  have hT : 0 < f * (oddAxis B).eval f := by
    rw [E.reference_odd]
    have hc := E.first_even_before_first_pole
    obtain ⟨h₁, h₂⟩ := E.poles_ordered
    exact mul_pos E.first_even_pos (mul_pos (mul_pos (sub_pos.mpr hc)
      (sub_pos.mpr (hc.trans h₁))) (sub_pos.mpr (hc.trans (h₁.trans h₂))))
  have hU := E.upper_on_axis f E.first_even_pos.le
  have hD := E.spectrum_difference f E.first_even_pos.le
  rw [hF, mul_zero, zero_add] at hU
  rw [← eval_oddEnd_sub_oddEnd] at hD
  have hL : 0 < (pairingSpectrum 7 (parityCorner K true false) B).eval f := by
    have he : (pairingSpectrum 7 (parityCorner K true false) B).eval f =
        f * (oddAxis B).eval f * (oddEnd K false).eval f := by
      linear_combination hU - hD
    rw [he]
    exact mul_pos hT hOdd
  rw [E.lower_factor, eval_mul, eval_pow] at hL
  exact pos_of_mul_pos_right hL (sq_nonneg _)

/-- The actual odd reference axis is the cubic Hermite interpolant of the
saturated upper spectrum divided by the squared-frequency factor and
the original odd width. -/
theorem reference_eq_directHermite (hs : K.Stable) (hf : ¬ K.HasSPR) :
    let a := E.nodes 2
    let b := E.nodes 3
    let J (t : ℝ) := E.upperSpectrum.eval t / (t * (oddWidth K).eval t)
    oddAxis B = directHermite a b (J a) (J b) (deriv J a) (deriv J b) := by
  dsimp only
  let a := E.nodes 2
  let b := E.nodes 3
  let V := oddWidth K
  let W := X * V
  let P := oddAxis B
  let Q := E.upperSpectrum
  have ha : 0 < a := E.first_pole_pos.trans (E.poles_ordered.1.trans E.early_second_gap)
  have hab : a < b := E.nodes_order (by decide)
  have hdeg : P.natDegree ≤ 3 := by
    have he : P = sourceTriple (E.poles 0) (E.poles 1) (E.poles 2) := by
      apply Polynomial.funext
      intro t
      rw [E.reference_odd, sourceTriple_eval]
    rw [he, sourceTriple_factors, sourceTriple_lc, natDegree_C_mul (by norm_num),
      nodeProduct_degree]
    decide
  let A := (X - C a) * (X - C b)
  have he : Q = A ^ 2 * E.residual + W * P := by
    apply eq_of_infinite_eval_eq
    apply (Set.Ioi_infinite (0 : ℝ)).mono
    intro t ht
    have ht' : 0 < t := ht
    change Q.eval t = (A ^ 2 * E.residual + W * P).eval t
    have h := E.spectrum_difference t ht'.le
    rw [E.lower_factor] at h
    change Q.eval t = (A ^ 2 * E.residual).eval t + t * P.eval t * V.eval t at h
    rw [h, eval_add, show (W * P).eval t = W.eval t * P.eval t from eval_mul,
      show W.eval t = t * V.eval t by simp [W]]
    ring
  have jet {t : ℝ} (ht : 0 < t) (hA : A.eval t = 0) :
      P.eval t = Q.eval t / (t * V.eval t) ∧
        P.derivative.eval t = deriv (fun x : ℝ ↦ Q.eval x / (x * V.eval x)) t := by
    have hV := (parity_widths_pos hs hf ht).2
    have hW : W.eval t ≠ 0 := by
      rw [show W = X * V by rfl, eval_mul, eval_X]
      exact (mul_pos ht hV).ne'
    have hval : Q.eval t = W.eval t * P.eval t := by rw [he]; simp [hA]
    have hd : Q.derivative.eval t =
        W.derivative.eval t * P.eval t + W.eval t * P.derivative.eval t := by
      rw [he]
      simp [derivative_mul, derivative_add, derivative_pow, hA]
    have heval (x : ℝ) : W.eval x = x * V.eval x := by simp [W]
    rw [← heval t, show (fun x : ℝ ↦ Q.eval x / (x * V.eval x)) =
        (fun x : ℝ ↦ Q.eval x / W.eval x) by simp only [heval]]
    constructor
    · rw [hval, mul_div_cancel_left₀ _ hW]
    · have hquot := ((Q.hasDerivAt t).div (W.hasDerivAt t) hW).deriv
      change deriv (fun x : ℝ ↦ Q.eval x / W.eval x) t = _ at hquot
      rw [hquot, hval, hd]
      field_simp [hW]
      ring
  obtain ⟨hpa, hpda⟩ := jet ha (by simp [A])
  obtain ⟨hpb, hpdb⟩ := jet (ha.trans hab) (by simp [A])
  exact (eq_directHermite hab.ne hdeg).trans (by rw [hpa, hpb, hpda, hpdb])

end DirectFiveSpectra
end SPR.N7
