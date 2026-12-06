import SPR.N7.OriginLastSpectra
import SPR.N7.DirectLastSpectra

/-!
# The even signs of both original words at their actual corner polynomials

In each branch the same two even polynomials generate the width.
The original source cells give four fixed signs and a positive
middle window extending from the upper contact to the lower one.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The five required signs and the same ordinary even width. -/
structure LastWordEvenCornerSigns (W : ℝ[X]) (x : Fin 7 → ℝ) where
  upper : ℝ[X]
  lower : ℝ[X]
  upper_degree : upper.natDegree ≤ 3
  width_readout : W = upper - lower
  early_pos : 0 < upper.eval (x 0)
  next_neg : upper.eval (x 1) < 0
  lower_late_neg : lower.eval (x 5) < 0
  final_pos : 0 < upper.eval (x 6)
  middle_pos : ∀ t ∈ Set.Icc (x 3) (x 4), 0 < lower.eval t

private theorem lastWord_even_pos_before {F : ℝ[X]} {g : ℝ} {p : Fin 3 → ℝ} {t : ℝ}
    (hg : 0 < g) (hF : F = C g * sourceTriple (p 0) (p 1) (p 2))
    (hp : StrictMono p) (ht : t < p 0) : 0 < F.eval t := by
  rw [hF, eval_mul, eval_C, sourceTriple_eval]
  exact mul_pos hg (mul_pos (mul_pos (sub_pos.mpr ht) (sub_pos.mpr (ht.trans (hp (by decide)))))
    (sub_pos.mpr (ht.trans (hp (by decide)))))

private theorem lastWord_even_neg_first {F : ℝ[X]} {g : ℝ} {p : Fin 3 → ℝ} {t : ℝ}
    (hg : 0 < g) (hF : F = C g * sourceTriple (p 0) (p 1) (p 2))
    (hp : StrictMono p) (ht : p 0 < t) (ht' : t < p 1) : F.eval t < 0 := by
  rw [hF, eval_mul, eval_C, sourceTriple_eval]
  exact mul_neg_of_pos_of_neg hg (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr ht) (sub_pos.mpr ht'))
    (sub_pos.mpr (ht'.trans (hp (by decide)))))

private theorem lastWord_even_pos_middle {F : ℝ[X]} {g : ℝ} {p : Fin 3 → ℝ} {t : ℝ}
    (hg : 0 < g) (hF : F = C g * sourceTriple (p 0) (p 1) (p 2))
    (hp : StrictMono p) (ht : p 1 < t) (ht' : t < p 2) : 0 < F.eval t := by
  rw [hF, eval_mul, eval_C, sourceTriple_eval]
  exact mul_pos hg (mul_pos (mul_pos_of_neg_of_neg
    (sub_neg.mpr ((hp (by decide)).trans ht)) (sub_neg.mpr ht)) (sub_pos.mpr ht'))

private theorem lastWord_even_neg_final {F : ℝ[X]} {g : ℝ} {p : Fin 3 → ℝ} {t : ℝ}
    (hg : 0 < g) (hF : F = C g * sourceTriple (p 0) (p 1) (p 2))
    (hp : StrictMono p) (ht : p 2 < t) : F.eval t < 0 := by
  rw [hF, eval_mul, eval_C, sourceTriple_eval]
  exact mul_neg_of_pos_of_neg hg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
    (sub_neg.mpr ((hp (by decide)).trans ht)) (sub_neg.mpr ((hp (by decide)).trans ht)))
    (sub_neg.mpr ht))

/-- The true direct even parity corners have the required signs. -/
theorem FiniteContactWitness.direct_last_even_corner_signs {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .infinity)
    (hw : T.phaseWord B = [1, 1, 2, 3, 4, 4, 5]) :
    Nonempty (LastWordEvenCornerSigns (evenWidth K)
      (fun i ↦ T.frequency (directLastRow i) ^ 2)) := by
  obtain ⟨_, _, rows⟩ := T.direct_last_rows hs hf D B hk hw
  let x (i : Fin 7) := T.frequency (directLastRow i) ^ 2
  let base (e : Bool) := parityCorner K e false
  let he (e : Bool) := parityCorner_mem K e false
  let p (e : Bool) := (sourceRoots hs (he e)).even
  have hOrder (e : Bool) : StrictMono (p e) := (sourceRoots hs (he e)).even_order
  have hPos (e : Bool) : 0 < (base e).coeff 6 :=
    (septic_axes_as_triples (he e).1 (he e).2.1 (hs _ (he e))).1
  have hF (e : Bool) : evenEnd K e =
      C ((base e).coeff 6) * sourceTriple (p e 0) (p e 1) (p e 2) := by
    rw [← evenAxis_parityCorner K e false]
    exact (septic_axes_as_triples (he e).1 (he e).2.1 (hs _ (he e))).2.1
  have hP (i : Fin 7) (j : Fin 3) :
      (2 * j.val + 1 ≤ directLastSourceCell i → p (directLastEven i) j < x i) ∧
        (directLastSourceCell i < 2 * j.val + 1 → x i < p (directLastEven i) j) := by
    let hi := parityCorner_mem K (directLastEven i) (directLastOdd i)
    have heq : (sourceRoots hs hi).even = p (directLastEven i) := by
      apply evenRoots_eq_of_evenAxis_eq hs hi
      rw [evenAxis_parityCorner, evenAxis_parityCorner]
    rw [← heq]
    exact septic_even_root_cell hi.1 hi.2.1 (hs _ hi) j (rows i).1 (rows i).2.2.1
  have hwidth : evenWidth K = evenEnd K true - evenEnd K false := by
    apply Polynomial.funext
    intro t
    rw [eval_sub, eval_evenEnd_sub_evenEnd]
  have hc := (hP 3 1).1 (by decide)
  have hd := (hP 4 2).2 (by decide)
  refine ⟨⟨evenEnd K true, evenEnd K false, ?_, hwidth, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← evenAxis_parityCorner K true false]
    exact evenAxis_degree_le (he true).2.1.le
  · exact lastWord_even_pos_before (hPos true) (hF true) (hOrder true) ((hP 0 0).2 (by decide))
  · exact lastWord_even_neg_first (hPos true) (hF true) (hOrder true)
      ((hP 1 0).1 (by decide)) ((hP 1 1).2 (by decide))
  · exact lastWord_even_neg_final (hPos false) (hF false) (hOrder false) ((hP 5 2).1 (by decide))
  · exact lastWord_even_pos_middle (hPos true) (hF true) (hOrder true)
      ((hP 6 1).1 (by decide)) ((hP 6 2).2 (by decide))
  · intro t ht
    exact lastWord_even_pos_middle (hPos false) (hF false) (hOrder false)
      (hc.trans_le ht.1) (ht.2.trans_lt hd)

/-- The same five signs for the true reflected even parity corners. -/
theorem FiniteContactWitness.origin_last_even_corner_signs {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate)
    (T : FiniteContactWitness K (numeratorPoly D.weak)) (B : ReferencePhase (numeratorPoly D.weak))
    (hk : physicalPhaseWordKind (numeratorPoly D.weak) = .origin)
    (hw : T.phaseWord B = [1, 2, 2, 3, 4, 5, 5]) :
    Nonempty (LastWordEvenCornerSigns (reciprocalEvenWidth K)
      (fun i ↦ ((T.frequency (originLastRow i)) ^ 2)⁻¹)) := by
  obtain ⟨_, rows⟩ := T.origin_last_rows hs hf D B hk hw
  let x (i : Fin 7) := ((T.frequency (originLastRow i)) ^ 2)⁻¹
  let base (e : Bool) := parityCorner K true (!e)
  let he (e : Bool) := parityCorner_mem K true (!e)
  let r (e : Bool) := sourceRoots hs (he e)
  let p (e : Bool) := (septicReflectedAxisRoots (he e).1 (he e).2.1 (hs _ (he e))).even
  let g (e : Bool) := (r e).odd 0 * (r e).odd 1 * (r e).odd 2
  let F (e : Bool) := evenAxis ((base e).reflect 7)
  have hOrder (e : Bool) : StrictMono (p e) :=
    (septicReflectedAxisRoots (he e).1 (he e).2.1 (hs _ (he e))).even_order
  have hPos (e : Bool) : 0 < g e :=
    (septic_reflected_axes_as_triples (he e).1 (he e).2.1 (hs _ (he e))).1
  have hF (e : Bool) : F e = C (g e) * sourceTriple (p e 0) (p e 1) (p e 2) :=
    (septic_reflected_axes_as_triples (he e).1 (he e).2.1 (hs _ (he e))).2.2.1
  have hP (i : Fin 7) (j : Fin 3) :
      (2 * j.val + 1 ≤ directLastSourceCell i → p (directLastEven i) j < x i) ∧
        (directLastSourceCell i < 2 * j.val + 1 → x i < p (directLastEven i) j) := by
    let hi := parityCorner_mem K (!directLastOdd i) (!directLastEven i)
    have hSame : (sourceRoots hs hi).odd = (r (directLastEven i)).odd := by
      apply oddRoots_eq_of_oddAxis_eq hs hi
      rw [oddAxis_parityCorner, oddAxis_parityCorner]
    have heq : (septicReflectedAxisRoots hi.1 hi.2.1 (hs _ hi)).even j = p (directLastEven i) j := by
      change ((sourceRoots hs hi).odd j.rev)⁻¹ = ((r (directLastEven i)).odd j.rev)⁻¹
      rw [hSame]
    have hi₁ : originLastSourceCell i ≤ 6 := by fin_cases i <;> decide
    have hi₂ : 6 - originLastSourceCell i = directLastSourceCell i := by fin_cases i <;> decide
    rw [← heq]
    simpa only [hi₂] using
      (septic_reflected_cell_roots hi.1 hi.2.1 (hs _ hi) hi₁ (rows i).1 (rows i).2.2.1 j).1
  have hwidth : reciprocalEvenWidth K = F true - F false := by
    have h := (reciprocal_corner_even_gap K true).2
    change F true - F false = reciprocalEvenWidth K at h
    exact h.symm
  have hc := (hP 3 1).1 (by decide)
  have hd := (hP 4 2).2 (by decide)
  refine ⟨⟨F true, F false, ?_, hwidth, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact evenAxis_degree_le (natDegree_reflect_le.trans (max_le le_rfl (he true).2.1.le))
  · exact lastWord_even_pos_before (hPos true) (hF true) (hOrder true) ((hP 0 0).2 (by decide))
  · exact lastWord_even_neg_first (hPos true) (hF true) (hOrder true)
      ((hP 1 0).1 (by decide)) ((hP 1 1).2 (by decide))
  · exact lastWord_even_neg_final (hPos false) (hF false) (hOrder false) ((hP 5 2).1 (by decide))
  · exact lastWord_even_pos_middle (hPos true) (hF true) (hOrder true)
      ((hP 6 1).1 (by decide)) ((hP 6 2).2 (by decide))
  · intro t ht
    exact lastWord_even_pos_middle (hPos false) (hF false) (hOrder false)
      (hc.trans_le ht.1) (ht.2.trans_lt hd)

end SPR.N7
