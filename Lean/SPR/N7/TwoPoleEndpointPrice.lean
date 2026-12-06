import SPR.N7.CubicWidthHermite
import SPR.N7.TwoExchangePrice

/-!
# The exchange price for the one-end contact diagram

A degree-six reference contributes the physical origin and two positive
odd poles. The quotient has a constant part. After the two exchanges
its change is the positive leading amplitude of the upper odd source.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

noncomputable section

/-- The reference denominator of the pole sums on the one-end diagram. -/
def twoPoleReference (c₁ c₂ : ℝ) : ℝ[X] := X * (C c₁ - X) * (C c₂ - X)

theorem twoPoleReference_eval (c₁ c₂ t : ℝ) :
    (twoPoleReference c₁ c₂).eval t = t * (c₁ - t) * (c₂ - t) := by
  simp [twoPoleReference]

private theorem twoPoleReference_eq (c₁ c₂ : ℝ) :
    twoPoleReference c₁ c₂ = nodeProduct (![0, c₁, c₂] : Fin 3 → ℝ) := by
  rw [nodeProduct, Fin.prod_univ_three]
  change twoPoleReference c₁ c₂ = (X - C 0) * (X - C c₁) * (X - C c₂)
  simp only [twoPoleReference, map_zero, sub_zero]
  ring

private theorem twoPoleReference_monic (c₁ c₂ : ℝ) : (twoPoleReference c₁ c₂).Monic :=
  twoPoleReference_eq c₁ c₂ ▸ nodeProduct_monic _

private theorem twoPoleReference_degree (c₁ c₂ : ℝ) :
    (twoPoleReference c₁ c₂).natDegree = 3 := by
  rw [twoPoleReference_eq, nodeProduct_degree, Fintype.card_fin]

/-- Even when the sum drops in degree, its sixth coefficient is the
difference of the even product and odd product amplitudes. -/
theorem twoPole_spectrum_degree_and_coeff {B F S : ℝ[X]} {c₁ c₂ k m : ℝ}
    (hB : B.natDegree = 3) (hF : F.natDegree = 3) (hS : S.natDegree = 3)
    (hBk : B.leadingCoeff = -k) (hFl : F.leadingCoeff = -1) (hSm : S.leadingCoeff = -m) :
    let Q := B * F + twoPoleReference c₁ c₂ * S
    Q.natDegree ≤ 6 ∧ Q.coeff 6 = k - m := by
  change (B * F + twoPoleReference c₁ c₂ * S).natDegree ≤ 6 ∧
    (B * F + twoPoleReference c₁ c₂ * S).coeff 6 = k - m
  have hA := twoPoleReference_degree c₁ c₂
  constructor
  · refine natDegree_add_le_of_degree_le ?_ ?_
    · exact (natDegree_mul_le).trans (by rw [hB, hF])
    · exact (natDegree_mul_le).trans (by rw [hA, hS])
  · have hBF := coeff_mul_add_eq_of_natDegree_le hB.le hF.le
    have hAS := coeff_mul_add_eq_of_natDegree_le hA.le hS.le
    change (B * F).coeff 6 = B.coeff 3 * F.coeff 3 at hBF
    change (twoPoleReference c₁ c₂ * S).coeff 6 =
      (twoPoleReference c₁ c₂).coeff 3 * S.coeff 3 at hAS
    rw [coeff_add, hBF, hAS,
      show B.coeff 3 = -k by rw [← hB, coeff_natDegree, hBk],
      show F.coeff 3 = -1 by rw [← hF, coeff_natDegree, hFl],
      show S.coeff 3 = -m by rw [← hS, coeff_natDegree, hSm],
      show (twoPoleReference c₁ c₂).coeff 3 = 1 by
        rw [← hA, coeff_natDegree, (twoPoleReference_monic c₁ c₂).leadingCoeff]]
    ring

private theorem twoPole_residues_pos {c₁ c₂ r₁ r₂ r₃ k : ℝ}
    (hr₁ : 0 < r₁) (hrc₁ : r₁ < c₁) (hcr₂ : c₁ < r₂) (hrc₂ : r₂ < c₂)
    (hcr₃ : c₂ < r₃) (hk : 0 < k) :
    ∀ i : Fin 3, 0 < residue (twoPoleReference c₁ c₂)
      (C k * sourceTriple r₁ r₂ r₃) (![0, c₁, c₂] : Fin 3 → ℝ) i := by
  intro i
  unfold residue
  rw [eval_mul, eval_C, sourceTriple_eval]
  fin_cases i
  · change 0 < k * ((r₁ - 0) * (r₂ - 0) * (r₃ - 0)) /
      (twoPoleReference c₁ c₂).derivative.eval 0
    have hd : (twoPoleReference c₁ c₂).derivative.eval 0 = c₁ * c₂ := by
      simp [twoPoleReference, derivative_mul]
    rw [hd]
    exact div_pos (mul_pos hk (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)))
      (mul_pos (by linarith) (by linarith))
  · change 0 < k * ((r₁ - c₁) * (r₂ - c₁) * (r₃ - c₁)) /
      (twoPoleReference c₁ c₂).derivative.eval c₁
    have hd : (twoPoleReference c₁ c₂).derivative.eval c₁ = -c₁ * (c₂ - c₁) := by
      simp [twoPoleReference, derivative_mul, derivative_sub]
    rw [hd]
    exact div_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg hk (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (by linarith) (by linarith)) (by linarith))) (mul_neg_of_neg_of_pos (by linarith) (by linarith))
  · change 0 < k * ((r₁ - c₂) * (r₂ - c₂) * (r₃ - c₂)) /
      (twoPoleReference c₁ c₂).derivative.eval c₂
    have hd : (twoPoleReference c₁ c₂).derivative.eval c₂ = c₂ * (c₂ - c₁) := by
      simp [twoPoleReference, derivative_mul, derivative_sub]
      ring
    rw [hd]
    exact div_pos (mul_pos hk (mul_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      (by linarith))) (mul_pos (by linarith) (by linarith))

/-- The strict exchange-price inequality for the one-end spectrum. Its sixth
coefficient supplies the difference of the two leading amplitudes, including
when the spectrum has degree below six. -/
theorem twoPole_price_of_corner_roots {Q : ℝ[X]}
    {r₁ r₂ r₃ c₁ c₂ b u v f₁ f₂ z k m W : ℝ}
    (hr₁ : 0 < r₁) (hrb : r₁ < b) (hf₁ : 0 < f₁) (hf₁b : f₁ < b) (hbc : b < c₁)
    (hcu : c₁ < u) (huf₂ : u < f₂) (hf₂v : f₂ < v) (hvr₂ : v < r₂) (hrc₂ : r₂ < c₂)
    (hcz : c₂ < z) (hcr₃ : c₂ < r₃) (hk : 0 < k)
    (hQd : Q.natDegree ≤ 6) (hQlead : Q.coeff 6 = k - m)
    (hQu : Q.eval u = 0) (hQv : Q.eval v = 0)
    (hQb : Q.eval b = (twoPoleReference c₁ c₂).eval b * W)
    (hBQ : ∀ i : Fin 3, let p := (![0, c₁, c₂] : Fin 3 → ℝ) i
      Q.eval p = (C k * sourceTriple r₁ r₂ r₃).eval p * (sourceTriple f₁ f₂ z).eval p) :
    m * (z - b) + (Q.eval z / (twoPoleReference c₁ c₂).eval z) / ((z - u) * (z - v)) <
      W / ((u - b) * (v - b)) := by
  let p : Fin 3 → ℝ := ![0, c₁, c₂]
  let A := twoPoleReference c₁ c₂
  let B := C k * sourceTriple r₁ r₂ r₃
  have hb := hr₁.trans hrb
  have huv := huf₂.trans hf₂v
  have hc₁r₂ := hcu.trans (huv.trans hvr₂)
  have hvC := hvr₂.trans hrc₂
  have hc₁₂ := hc₁r₂.trans hrc₂
  have hp : Function.Injective p := by
    apply (show StrictMono p from ?_).injective
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [p] at h ⊢ <;> linarith
  have hslot₁ {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxc : x < c₁) (hyc : y < c₁)
      (i : Fin 3) : 0 < (x - p i) * (y - p i) := by
    fin_cases i <;> simp [p] <;>
      first | (apply mul_pos <;> linarith) | (apply mul_pos_of_neg_of_neg <;> linarith)
  have hslot₂ {x y : ℝ} (hx : c₁ < x) (hy : c₁ < y) (hxc : x < c₂) (hyc : y < c₂)
      (i : Fin 3) : 0 < (x - p i) * (y - p i) := by
    fin_cases i <;> simp [p] <;>
      first | (apply mul_pos <;> linarith) | (apply mul_pos_of_neg_of_neg <;> linarith)
  have hf₂₀ (i : Fin 3) : f₂ ≠ p i := by
    fin_cases i <;> simp [p] <;> intro h <;> linarith
  have hz₀ (i : Fin 3) : z ≠ p i := by
    fin_cases i <;> simp [p] <;> intro h <;> linarith
  have hAeq : A = nodeProduct p := twoPoleReference_eq c₁ c₂
  have hAm : A.Monic := twoPoleReference_monic c₁ c₂
  have hA : A = C A.leadingCoeff * nodeProduct p := by
    simpa only [hAm.leadingCoeff, map_one, one_mul] using hAeq
  have hBd : B.natDegree = 3 := by
    have htr := congrArg natDegree (sourceTriple_factors r₁ r₂ r₃)
    rw [natDegree_C_mul (by rw [sourceTriple_lc]; norm_num), nodeProduct_degree] at htr
    rw [show B = C k * sourceTriple r₁ r₂ r₃ from rfl, natDegree_C_mul hk.ne', htr]
    rfl
  have hBlead : B.coeff 3 = -k := by
    rw [← hBd, coeff_natDegree]
    change (C k * sourceTriple r₁ r₂ r₃).leadingCoeff = -k
    rw [leadingCoeff_mul, leadingCoeff_C, sourceTriple_lc, mul_neg_one]
  have hB₁ : B.eval r₁ = 0 := by simp [B, sourceTriple_eval]
  have hB₂ : B.eval r₂ = 0 := by simp [B, sourceTriple_eval]
  have hprice := twoExchange_price_of_reference_zeros_with_constant hp hAm.ne_zero hA
    (by simpa only [Fintype.card_fin] using hBd.le) (by simpa using hQd)
    hrb hf₁b (hbc.trans hc₁r₂) huf₂ (hbc.trans hcu) huv hvr₂ (hvC.trans hcz) hB₁ hB₂
    (hslot₁ hr₁ hb (hrb.trans hbc) hbc) (hslot₁ hf₁ hb (hf₁b.trans hbc) hbc)
    (hslot₂ (hcu.trans huv) hc₁r₂ hvC hrc₂) (hslot₂ hcu (hcu.trans huv) (huv.trans hvC) hvC)
    hf₂₀ hz₀ hBQ (twoPole_residues_pos hr₁ (hrb.trans hbc) hc₁r₂ hrc₂ hcr₃ hk)
    hQb hQu hQv
  norm_num only [Fintype.card_fin, hAm.leadingCoeff, sourceTriple_lc, one_mul, div_neg,
    div_one, hQlead, hBlead, sub_neg_eq_add, neg_sub, sub_add_cancel] at hprice
  exact hprice

/-- The one-end exchange bound forces a strict upper bound on the second
Hermite difference of the same ordinary width at its early contacts. -/
theorem twoPole_width_hermite_lt_early_price {V L Q : ℝ[X]}
    {a b u v z c₁ c₂ m : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbu : b < u)
    (huv : u < v) (hvz : v < z) (hm : 0 < m)
    (hd : V.natDegree ≤ 3) (hV : ∀ i, 0 ≤ V.coeff i)
    (hA : 0 < (twoPoleReference c₁ c₂).eval z) (hL : 0 ≤ L.eval z)
    (hQ : Q.eval z = L.eval z + (twoPoleReference c₁ c₂).eval z * V.eval z)
    (hprice : m * (z - b) + (Q.eval z / (twoPoleReference c₁ c₂).eval z) /
      ((z - u) * (z - v)) < V.eval b / ((u - b) * (v - b))) :
    (V.eval b - V.eval a - (b - a) * V.derivative.eval a) / (b - a) ^ 2 <
      V.eval b / ((u - b) * (v - b)) := by
  have huz := huv.trans hvz
  have hlate := cubicWidth_hermite_le_late_price hd hV ha hab hbu (hbu.trans huv) huz hvz
  have hspectrum : V.eval z ≤ Q.eval z / (twoPoleReference c₁ c₂).eval z := by
    rw [le_div_iff₀ hA, hQ, mul_comm (V.eval z)]
    exact le_add_of_nonneg_left hL
  have hle := div_le_div_of_nonneg_right hspectrum
    (mul_nonneg (sub_nonneg.mpr huz.le) (sub_nonneg.mpr hvz.le))
  have hgap : 0 < m * (z - b) := mul_pos hm (sub_pos.mpr (hbu.trans huz))
  linarith only [hlate, hle, hgap, hprice]

end

end SPR.N7
