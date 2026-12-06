import SPR.General.WideBoxes.Pairing
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Multiplicity of positive contacts

The cleared pairing spectrum has bounded degree in squared frequency.
For a nonzero proper numerator against a strictly Hurwitz denominator
it is nonzero. Every positive zero of a nonnegative spectrum consumes
at least two degrees.
-/

namespace SPR.General

open Polynomial Set Filter
open scoped Topology

noncomputable section

/-- Polynomial in squared frequency for the cleared pairing. -/
def pairingSpectrum (n : ℕ) (a b : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (n+1), C (WideBoxes.pairingCoeff a b k)*X^k

theorem pairingSpectrum_degree_le (n : ℕ) (a b : ℝ[X]) :
    (pairingSpectrum n a b).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

theorem pairingSpectrum_eval_frequency {n : ℕ} {a b : ℝ[X]} (ha : a.natDegree ≤ n)
    (hb : b.natDegree ≤ n) (w : ℝ) :
    (pairingSpectrum n a b).eval (w^2) = Segment.pairing a b w := by
  rw [WideBoxes.pairing_sum ha hb]
  simp [pairingSpectrum, eval_finsetSum]

private theorem ratioRe_neg_numerator (a b : ℝ[X]) (w : ℝ) :
    ratioRe a (-b) w = -ratioRe a b w := by
  simp [ratioRe, neg_div]

/-- The cleared spectrum cannot vanish identically for a nonzero proper numerator. -/
theorem pairingSpectrum_ne_zero {n : ℕ} {a b : ℝ[X]} (ha : a.Monic)
    (hd : a.natDegree = n) (hs : IsHurwitz a) (hb : b.natDegree ≤ n) (hb₀ : b ≠ 0) :
    pairingSpectrum n a b ≠ 0 := by
  intro hzero
  have hw (w : ℝ) : ratioRe a b w = 0 := by
    change (Segment.value b (Complex.I*(w:ℂ)) / Segment.value a (Complex.I*(w:ℂ))).re = 0
    rw [Segment.real_ratio, ← pairingSpectrum_eval_frequency hd.le hb, hzero, eval_zero, zero_div]
  have hpos := weak_ratio_interior ha hd hs hb hb₀
    (fun w ↦ (hw w).ge) (s := 1) (by simp)
  have hneg := weak_ratio_interior ha hd hs (b := -b) (by rwa [natDegree_neg])
    (neg_ne_zero.mpr hb₀)
    (fun w ↦ by rw [ratioRe_neg_numerator, hw, neg_zero]) (s := 1) (by simp)
  have he : Segment.value (-b) 1 = -Segment.value b 1 := by simp [Segment.value]
  rw [he,neg_div,Complex.neg_re] at hneg
  exact (neg_nonpos.mpr hpos.le).not_gt hneg

/-- A positive zero of a nonnegative polynomial has multiplicity at least two. -/
theorem sq_dvd_of_nonnegative_contact {p : ℝ[X]} {t : ℝ} (ht : 0 < t)
    (hn : ∀ x : ℝ, 0 ≤ x → 0 ≤ p.eval x) (he : p.eval t = 0) :
    (X - C t)^2 ∣ p := by
  have hmin : IsLocalMin (fun x ↦ p.eval x) t := by
    filter_upwards [Ioi_mem_nhds ht] with x hx
    rw [he]
    exact hn x hx.le
  have hd : p.derivative.eval t = 0 := hmin.hasDerivAt_eq_zero (p.hasDerivAt t)
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr he
  have hqt : q.eval t = 0 := by
    simpa [hq,derivative_mul] using hd
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr hqt
  exact ⟨r,by rw [hq,hr,pow_two,mul_assoc]⟩

/-- Distinct positive contacts of a nonzero nonnegative spectrum of degree
at most `n` number at most `n / 2`. -/
theorem card_nonnegative_contacts_le {p : ℝ[X]} (hp : p ≠ 0) {n : ℕ}
    (hd : p.natDegree ≤ n) (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ p.eval t)
    (S : Finset ℝ) (hS : ∀ t ∈ S, 0 < t ∧ p.eval t = 0) :
    S.card ≤ n/2 := by
  classical
  let f (t : ℝ) : ℝ[X] := (X-C t)^2
  have hdiv : (∏ t ∈ S, f t) ∣ p := by
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ hxy
      have h := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hxy).isUnit
      exact h.pow
    · intro t ht
      exact sq_dvd_of_nonnegative_contact (hS t ht).1 hn (hS t ht).2
  have hmonic (t : ℝ) : (f t).Monic := (monic_X_sub_C t).pow _
  have hdeg : (∏ t ∈ S, f t).natDegree = 2*S.card := by
    rw [natDegree_prod_of_monic (s := S) (f := f) (fun t _ ↦ hmonic t)]
    simp [f,natDegree_pow,mul_comm]
  have h := (natDegree_le_of_dvd hdiv hp).trans hd
  rw [hdeg] at h
  omega

/-- An actual stable source and its proper weak numerator have at most
`n / 2` distinct positive squared-frequency contacts. -/
theorem card_pairing_contacts_le {n : ℕ} {a b : ℝ[X]} (ha : a.Monic)
    (hd : a.natDegree = n) (hs : IsHurwitz a) (hb : b.natDegree ≤ n) (hb₀ : b ≠ 0)
    (hw : ∀ w : ℝ, 0 ≤ ratioRe a b w) (S : Finset ℝ)
    (hS : ∀ x ∈ S, 0 < x ∧ Segment.pairing a b (Real.sqrt x) = 0) :
    S.card ≤ n/2 := by
  have hcalc (x : ℝ) (hx : 0 ≤ x) :
      (pairingSpectrum n a b).eval x = Segment.pairing a b (Real.sqrt x) := by
    have hh := pairingSpectrum_eval_frequency hd.le hb (Real.sqrt x)
    rwa [Real.sq_sqrt hx] at hh
  have hn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ (pairingSpectrum n a b).eval x := by
    rw [hcalc x hx]
    have hh := hw (Real.sqrt x)
    let z := Complex.I * ((Real.sqrt x) : ℂ)
    change 0 ≤ (Segment.value b z / Segment.value a z).re at hh
    rw [Segment.real_ratio] at hh
    have hnorm := Complex.normSq_pos.mpr (Segment.value_ne_zero hs (z := z) (by simp [z]))
    simpa using (le_div_iff₀ hnorm).mp hh
  exact card_nonnegative_contacts_le (pairingSpectrum_ne_zero ha hd hs hb hb₀)
    (pairingSpectrum_degree_le n a b) hn S (fun x hx ↦
      ⟨(hS x hx).1, (hcalc x (hS x hx).1.le).trans (hS x hx).2⟩)

end

end SPR.General
