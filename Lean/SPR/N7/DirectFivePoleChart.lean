import SPR.N7.DirectFiveSpectra
import SPR.N7.DirectFivePolePrices
import SPR.N7.TwoExchangeSpectra

/-!
# The rational chart of the original direct five contacts

The pole weights of the scaled even reference axis match the original
upper spectrum at the four poles. The signs at the two interior
contacts let the two eliminations retain the actual first even root.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

namespace DirectFiveSpectra

noncomputable section

variable {K : Box 7} {B : ℝ[X]} (E : DirectFiveSpectra K B)

/-- The origin and the three reference odd roots, in increasing order. -/
def poleNodes : Fin 4 → ℝ := ![0, E.poles 0, E.poles 1, E.poles 2]

/-- The odd reference axis multiplied by the squared frequency. -/
def polePolynomial : ℝ[X] := referenceQuartic (E.poles 0) (E.poles 1) (E.poles 2)

/-- The original high odd, high even spectrum. -/
abbrev upperSpectrum (_ : DirectFiveSpectra K B) : ℝ[X] :=
  pairingSpectrum 7 (parityCorner K true true) B

/-- The C06 price, with the two contacts `a` and `v` in its residue denominators. -/
def polePrice (x : ℝ) : ℝ := poleSum E.poleNodes (fun i ↦
  residue E.polePolynomial E.upperSpectrum E.poleNodes i /
    ((E.nodes 2 - E.poleNodes i) * (E.nodes 1 - E.poleNodes i))) x

/-- Evaluation of the pole polynomial in physical squared frequency. -/
theorem polePolynomial_eval (t : ℝ) :
    E.polePolynomial.eval t = t * (E.poles 0 - t) * (E.poles 1 - t) * (E.poles 2 - t) :=
  referenceQuartic_eval _ _ _ _

/-- The pole polynomial is the negative of the monic pole product. -/
theorem polePolynomial_factors :
    E.polePolynomial = C E.polePolynomial.leadingCoeff * nodeProduct E.poleNodes :=
  referenceQuartic_factors _ _ _

/-- The leading sign of the pole polynomial in the direct chart. -/
theorem polePolynomial_lc : E.polePolynomial.leadingCoeff = -1 :=
  referenceQuartic_lc _ _ _

theorem polePolynomial_ne_zero : E.polePolynomial ≠ 0 :=
  leadingCoeff_ne_zero.mp (by rw [E.polePolynomial_lc]; norm_num)

theorem poles_ordered : E.poles 0 < E.poles 1 ∧ E.poles 1 < E.poles 2 := by
  exact ⟨E.first_pole_before.trans ((E.nodes_order (by decide : (0 : Fin 5) < 1)).trans
    E.late_first_gap), E.early_second_gap.trans ((E.nodes_order (by decide : (2 : Fin 5) < 3)).trans
    E.late_second_gap)⟩

/-- The origin and all reference odd poles are distinct. -/
theorem poleNodes_injective : Function.Injective E.poleNodes := by
  apply StrictMono.injective
  intro i j hij
  obtain ⟨hc₁₂, hc₂₃⟩ := E.poles_ordered
  have hc₁ := E.first_pole_pos
  fin_cases i <;> fin_cases j <;> simp [poleNodes] at hij ⊢ <;> linarith

theorem poleNodes_nonneg (i : Fin 4) : 0 ≤ E.poleNodes i := by
  obtain ⟨hc₁₂, hc₂₃⟩ := E.poles_ordered
  have hc₁ := E.first_pole_pos
  fin_cases i <;> simp [poleNodes] <;> linarith

theorem polePolynomial_eval_ne_zero {x : ℝ} (hx : ∀ i, x ≠ E.poleNodes i) :
    E.polePolynomial.eval x ≠ 0 := by
  rw [E.polePolynomial_factors, eval_mul, eval_C, eval_nodeProduct]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr E.polePolynomial_ne_zero)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hx i))

/-- The raw spectra agree at each pole, where the odd contribution vanishes. -/
theorem upperSpectrum_at_pole (i : Fin 4) :
    E.upperSpectrum.eval (E.poleNodes i) =
      (evenAxis B).eval (E.poleNodes i) * (evenEnd K true).eval (E.poleNodes i) := by
  have ht := E.poleNodes_nonneg i
  have h := E.upper_on_axis _ ht
  have hzero : E.poleNodes i * (oddAxis B).eval (E.poleNodes i) = 0 := by
    rw [E.reference_odd]
    fin_cases i <;> simp [poleNodes]
  rw [hzero, zero_mul, add_zero] at h
  exact h

/-- The first actual source even root lies strictly before the first reference odd pole. -/
theorem first_even_before_first_pole : E.upperEvenRoots 0 < E.poles 0 := by
  have hc := E.first_pole_before
  have hc₁ := E.first_pole_pos
  have hβ := E.beta_pos
  have hgn := E.second_even_gap.1
  have hzn := E.third_even_gap.1
  have huv : E.nodes 0 < E.nodes 1 := E.nodes_order (by decide)
  have hua : E.nodes 0 < E.nodes 2 := E.nodes_order (by decide)
  have huw : E.nodes 0 < E.nodes 4 := E.nodes_order (by decide)
  have hQ : 0 < E.upperSpectrum.eval (E.poles 0) := by
    rw [E.upper_factor]
    exact mul_pos (mul_pos (mul_pos (add_pos hc₁ hβ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hc.ne)))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (hc.trans huv).ne)))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr (hc.trans huw).ne))
  have h₆ := E.reference_even_scale_pos
  obtain ⟨hr₁, hr₂, hr₂', hr₃, _⟩ := E.reference_interlace
  have hB : (evenAxis B).eval (E.poles 0) < 0 := by
    rw [E.reference_even]
    exact mul_neg_of_pos_of_neg h₆
      (mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (sub_neg.mpr hr₁) (sub_pos.mpr hr₂))
        (sub_pos.mpr (hr₂.trans (hr₂'.trans hr₃))))
  have he := E.upperSpectrum_at_pole (1 : Fin 4)
  change E.upperSpectrum.eval (E.poles 0) =
    (evenAxis B).eval (E.poles 0) * (evenEnd K true).eval (E.poles 0) at he
  rw [he, E.upper_even] at hQ
  by_contra! hf
  have hF := mul_nonneg E.upper_even_scale_pos.le
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr (hc.trans hgn).le))
      (sub_nonneg.mpr (hc.trans (hua.trans hzn)).le))
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hB.le hF)) hQ

theorem node_ne_pole (i : Fin 4) :
    let p := E.poleNodes i
    E.nodes 0 ≠ p ∧ E.nodes 1 ≠ p ∧ E.nodes 2 ≠ p ∧ E.nodes 3 ≠ p := by
  have hc₁ := E.first_pole_pos
  have hcu := E.first_pole_before
  have hvc := E.late_first_gap
  have hca := E.early_second_gap
  have hbc := E.late_second_gap
  have huv : E.nodes 0 < E.nodes 1 := E.nodes_order (by decide)
  have hab : E.nodes 2 < E.nodes 3 := E.nodes_order (by decide)
  fin_cases i
  · exact ⟨(hc₁.trans hcu).ne', (hc₁.trans (hcu.trans huv)).ne',
      (hc₁.trans (hcu.trans (huv.trans (hvc.trans hca)))).ne',
      (hc₁.trans (hcu.trans (huv.trans (hvc.trans (hca.trans hab))))).ne'⟩
  · exact ⟨hcu.ne', (hcu.trans huv).ne',
      (hcu.trans (huv.trans (hvc.trans hca))).ne',
      (hcu.trans (huv.trans (hvc.trans (hca.trans hab)))).ne'⟩
  · exact ⟨(huv.trans hvc).ne, hvc.ne, hca.ne', (hca.trans hab).ne'⟩
  · exact ⟨(huv.trans (hvc.trans (hca.trans (hab.trans hbc)))).ne,
      (hvc.trans (hca.trans (hab.trans hbc))).ne, (hab.trans hbc).ne, hbc.ne⟩

theorem head_ne_pole (i : Fin 4) : E.upperEvenRoots 0 ≠ E.poleNodes i := by
  have hfc := E.first_even_before_first_pole
  obtain ⟨hc₁₂, hc₂₃⟩ := E.poles_ordered
  fin_cases i
  · exact E.first_even_pos.ne'
  · exact hfc.ne
  · exact (hfc.trans hc₁₂).ne
  · exact (hfc.trans (hc₁₂.trans hc₂₃)).ne

/-- The strict C06 price ordering at the head root of the original source. -/
theorem polePrice_order :
    E.polePrice (E.nodes 0) < E.polePrice (E.upperEvenRoots 0) ∧
      E.polePrice (E.upperEvenRoots 0) < E.polePrice (E.nodes 3) := by
  let p := E.poleNodes
  let T := E.polePolynomial
  let κ := (parityCorner K true true).coeff 6
  let R := C κ * evenAxis B
  let n := residue T R p
  let f := E.upperEvenRoots 0
  let g := E.upperEvenRoots 1
  let z := E.upperEvenRoots 2
  let u := E.nodes 0
  let v := E.nodes 1
  let a := E.nodes 2
  let b := E.nodes 3
  obtain ⟨hr₁, hr₂, hr₂', hr₃, hr₃'⟩ := E.reference_interlace
  obtain ⟨hug, hgv⟩ := E.second_even_gap
  obtain ⟨haz, hzb⟩ := E.third_even_gap
  have hκ : 0 < κ := E.upper_even_scale_pos
  have hfc : f < E.poles 0 := E.first_even_before_first_pole
  have hpol : R = C (κ * B.coeff 6) *
      sourceTriple (E.referenceEvenRoots 0) (E.referenceEvenRoots 1) (E.referenceEvenRoots 2) := by
    apply Polynomial.funext
    intro t
    dsimp only [R]
    rw [eval_mul, eval_C, E.reference_even, eval_mul, eval_C, sourceTriple_eval]
    ring
  have hn : ∀ i, 0 < n i := by
    intro i
    dsimp only [n, T, p, poleNodes, polePolynomial]
    rw [hpol]
    exact reference_pole_residues_pos E.reference_even_pos hr₁ hr₂ hr₂' hr₃ hr₃'
      (mul_pos hκ E.reference_even_scale_pos) i
  have hRdeg : R.natDegree < Fintype.card (Fin 4) := by
    have hd : (sourceTriple (E.referenceEvenRoots 0) (E.referenceEvenRoots 1)
        (E.referenceEvenRoots 2)).natDegree = 3 := by
      rw [sourceTriple_factors, sourceTriple_lc, natDegree_C_mul (by norm_num), nodeProduct_degree]
      rfl
    rw [hpol, natDegree_C_mul (mul_pos hκ E.reference_even_scale_pos).ne', hd]
    decide
  have hv := fun i ↦ (E.node_ne_pole i).2.1
  have ha := fun i ↦ (E.node_ne_pole i).2.2.1
  have hc₁v : E.poles 0 < v := E.first_pole_before.trans (E.nodes_order (by decide : (0 : Fin 5) < 1))
  have hvc₂ : v < E.poles 1 := E.late_first_gap
  have hc₂a : E.poles 1 < a := E.early_second_gap
  have hac₃ : a < E.poles 2 :=
    (E.nodes_order (by decide : (2 : Fin 5) < 3)).trans E.late_second_gap
  have hv₀ : 0 < v := E.first_pole_pos.trans hc₁v
  have ha₀ : 0 < a := hv₀.trans (hvc₂.trans hc₂a)
  have hTv : T.eval v < 0 := by
    rw [E.polePolynomial_eval]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hv₀ (sub_neg.mpr hc₁v)) (sub_pos.mpr hvc₂))
      (sub_pos.mpr (hvc₂.trans E.poles_ordered.2))
  have hTa : 0 < T.eval a := by
    rw [E.polePolynomial_eval]
    exact mul_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ha₀
      (sub_neg.mpr ((hc₁v.trans hvc₂).trans hc₂a))) (sub_neg.mpr hc₂a)) (sub_pos.mpr hac₃)
  have hRv : R.eval v < 0 := by
    rw [hpol, eval_mul, eval_C, sourceTriple_eval]
    exact mul_neg_of_pos_of_neg (mul_pos hκ E.reference_even_scale_pos)
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (sub_neg.mpr (hr₁.trans hc₁v)) (sub_pos.mpr E.reference_even_v))
        (sub_pos.mpr (hvc₂.trans hr₃)))
  have hRa : R.eval a < 0 := by
    rw [hpol, eval_mul, eval_C, sourceTriple_eval]
    exact mul_neg_of_pos_of_neg (mul_pos hκ E.reference_even_scale_pos)
      (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
        (sub_neg.mpr (hr₁.trans ((hc₁v.trans hvc₂).trans hc₂a)))
        (sub_neg.mpr (hr₂'.trans hc₂a))) (sub_neg.mpr E.reference_even_a))
  have hNv : 0 < poleSum p n v := by
    rw [← eval_div_eq_poleSum E.poleNodes_injective E.polePolynomial_ne_zero
      E.polePolynomial_factors hRdeg hTv.ne]
    exact div_pos_of_neg_of_neg hRv hTv
  have hNa : poleSum p n a < 0 := by
    rw [← eval_div_eq_poleSum E.poleNodes_injective E.polePolynomial_ne_zero
      E.polePolynomial_factors hRdeg hTa.ne']
    exact div_neg_of_neg_of_pos hRa hTa
  have horder := direct_five_pole_price_order E.first_pole_pos E.first_even_pos hfc
    E.first_pole_before hug hgv hvc₂ hc₂a haz hzb E.late_second_gap hn hNv hNa
  let L i := n i * (z - p i) / (a - p i) * (g - p i) / (v - p i) * (f - p i)
  change poleSum p L u < poleSum p L f ∧ poleSum p L f < poleSum p L b at horder
  have hw : L =
      (fun i ↦ residue T E.upperSpectrum p i / ((a - p i) * (v - p i))) := by
    funext i
    have hQ := E.upperSpectrum_at_pole i
    rw [E.upper_even] at hQ
    change E.upperSpectrum.eval (p i) =
      (evenAxis B).eval (p i) * (κ * ((f - p i) * (g - p i) * (z - p i))) at hQ
    have hT' : T.derivative.eval (p i) ≠ 0 := by
      rw [derivative_at_node E.polePolynomial_factors]
      exact mul_ne_zero (leadingCoeff_ne_zero.mpr E.polePolynomial_ne_zero)
        (nodeOmit_eval_ne_zero E.poleNodes_injective i)
    dsimp only [L, n, residue]
    rw [hQ, show R.eval (p i) = κ * (evenAxis B).eval (p i) by simp [R]]
    field_simp [hT', sub_ne_zero.mpr (ha i), sub_ne_zero.mpr (hv i)]
  rw [hw] at horder
  exact horder

end
end DirectFiveSpectra
end SPR.N7
