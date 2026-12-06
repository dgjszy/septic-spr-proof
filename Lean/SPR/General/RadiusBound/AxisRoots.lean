import SPR.General.RadiusBound.Axes
import SPR.General.RadiusBound.Phase
import SPR.General.Interlacing

/-!
# General-order Hermite–Biehler root data

The exact phase levels that are positive and strictly below the phase
limit produce the ordered squared-frequency roots. The parity degree
bounds show that these roots exhaust both axis polynomials.
-/
namespace SPR.General.RadiusBound

open Polynomial Filter Set

noncomputable section

open scoped Topology

private theorem exists_phase_level {a : ℝ[X]} (hs : IsHurwitz a)
    {k : ℕ} (hk : 0 < k) (hn : k < a.natDegree) :
    ∃ w : ℝ, 0 < w ∧ rootPhase a w = (k : ℝ)*Real.pi/2 := by
  let y : ℝ := (k : ℝ)*Real.pi/2
  have hy : 0 < y := div_pos (mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos) (by norm_num)
  have hlt : y < (a.natDegree : ℝ)*Real.pi/2 := by
    unfold y
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hn)
      Real.pi_pos) (by norm_num)
  have hh := (rootPhase_tendsto hs).eventually (lt_mem_nhds hlt)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hh
  let z := max R 1
  have hz : 0 ≤ z := zero_le_one.trans (le_max_right _ _)
  have hyz : y ≤ rootPhase a z := (hR z (le_max_left _ _)).le
  have h0 : rootPhase a 0 ≤ y := by rw [rootPhase_zero]; exact hy.le
  obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc hz (rootPhase_continuous hs).continuousOn
    (show y ∈ Icc (rootPhase a 0) (rootPhase a z) from ⟨h0, hyz⟩)
  have hw0 : 0 < w := by
    rcases eq_or_lt_of_le hw.1 with h | h
    · rw [← h, rootPhase_zero] at hwe
      linarith only [hwe, hy]
    · exact h
  exact ⟨w, hw0, hwe⟩

private def phaseFrequency (a : ℝ[X]) (hs : IsHurwitz a)
    (k : ℕ) (hk : 0 < k) (hn : k < a.natDegree) : ℝ :=
  (exists_phase_level hs hk hn).choose

private theorem phaseFrequency_pos (a : ℝ[X]) (hs : IsHurwitz a)
    (k : ℕ) (hk : 0 < k) (hn : k < a.natDegree) :
    0 < phaseFrequency a hs k hk hn := (exists_phase_level hs hk hn).choose_spec.1

private theorem phaseFrequency_level (a : ℝ[X]) (hs : IsHurwitz a)
    (k : ℕ) (hk : 0 < k) (hn : k < a.natDegree) :
    rootPhase a (phaseFrequency a hs k hk hn) = (k : ℝ)*Real.pi/2 :=
  (exists_phase_level hs hk hn).choose_spec.2

private theorem phaseFrequency_lt (a : ℝ[X]) (hs : IsHurwitz a)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (hk' : k < a.natDegree) (hl' : l < a.natDegree)
    (hkl : k < l) :
    phaseFrequency a hs k hk hk' < phaseFrequency a hs l hl hl' := by
  apply (rootPhase_strictMono hs (by omega)).lt_iff_lt.mp
  rw [phaseFrequency_level, phaseFrequency_level]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hkl)
    Real.pi_pos) (by norm_num)

/-- The complete strictly interlaced parity roots of a fixed Hurwitz center. -/
structure AxisRoots (n : ℕ) (a : ℝ[X]) where
  even : Fin (n/2) → ℝ
  odd : Fin ((n-1)/2) → ℝ
  even_pos : ∀ i, 0 < even i
  odd_pos : ∀ i, 0 < odd i
  even_order : StrictMono even
  odd_order : StrictMono odd
  even_before_odd : ∀ (i : Fin (n/2)) (j : Fin ((n-1)/2)), (i : ℕ) ≤ (j : ℕ) → even i < odd j
  odd_before_even : ∀ (j : Fin ((n-1)/2)) (i : Fin (n/2)), (j : ℕ) < (i : ℕ) → odd j < even i
  even_factor : evenAxis a =
    C (evenAxis a).leadingCoeff * ∏ i, (X-C (even i))
  odd_factor : oddAxis a =
    C (oddAxis a).leadingCoeff * ∏ j, (X-C (odd j))

/-- Strict Hurwitz stability provides exact Hermite–Biehler data at every positive order. -/
def axisRoots {n : ℕ} (hn : 1 ≤ n) {a : ℝ[X]} (ha : a.Monic)
    (hd : a.natDegree = n) (hs : IsHurwitz a) : AxisRoots n a := by
  let e (i : Fin (n/2)) := phaseFrequency a hs (2*(i : ℕ)+1) (by omega)
    (by have := i.isLt; omega)
  let o (i : Fin ((n-1)/2)) := phaseFrequency a hs (2*(i : ℕ)+2) (by omega)
    (by have := i.isLt; omega)
  have hepos (i : Fin (n/2)) : 0 < e i := phaseFrequency_pos .. 
  have hopos (i : Fin ((n-1)/2)) : 0 < o i := phaseFrequency_pos ..
  have hp (j : ℕ) (hj : j ≤ n) : 0 < a.coeff j :=
    Hurwitz.hurwitz_coeff_pos hs (by rw [ha.leadingCoeff]; exact zero_lt_one) j (hd ▸ hj)
  have hE : evenAxis a ≠ 0 := by
    intro h
    have h0 := hp 0 (by omega)
    have hh := coeff_evenAxis a 0
    simp [h] at hh
    linarith
  have hO : oddAxis a ≠ 0 := by
    intro h
    have h0 := hp 1 (by omega)
    have hh := coeff_oddAxis a 0
    simp [h] at hh
    linarith
  have heOrder : StrictMono (fun i ↦ e i^2) := by
    intro i j hij
    apply pow_lt_pow_left₀ _ (hepos i).le (by decide : (2 : ℕ) ≠ 0)
    exact phaseFrequency_lt a hs _ _ _ _ (by change (i : ℕ) < (j : ℕ) at hij; omega)
  have hoOrder : StrictMono (fun i ↦ o i^2) := by
    intro i j hij
    apply pow_lt_pow_left₀ _ (hopos i).le (by decide : (2 : ℕ) ≠ 0)
    exact phaseFrequency_lt a hs _ _ _ _ (by change (i : ℕ) < (j : ℕ) at hij; omega)
  refine ⟨fun i ↦ e i^2, fun i ↦ o i^2, fun i ↦ sq_pos_of_pos (hepos i),
    fun i ↦ sq_pos_of_pos (hopos i), heOrder, hoOrder, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply pow_lt_pow_left₀ _ (hepos i).le (by decide : (2 : ℕ) ≠ 0)
    exact phaseFrequency_lt a hs _ _ _ _ (by omega)
  · intro j i hij
    apply pow_lt_pow_left₀ _ (hopos j).le (by decide : (2 : ℕ) ≠ 0)
    exact phaseFrequency_lt a hs _ _ _ _ (by omega)
  · apply factor_of_distinct_roots hE (evenAxis_degree_le hd.le) _ heOrder.injective
    intro i
    rw [← value_evenAxis, re_value_phase hs ha]
    have hl : rootPhase a (e i) = ((i : ℕ) : ℝ)*Real.pi + Real.pi/2 := by
      unfold e
      rw [phaseFrequency_level]
      push_cast
      ring
    rw [hl, Real.cos_add, Real.cos_pi_div_two, Real.sin_nat_mul_pi, mul_zero, zero_mul,
      sub_zero, mul_zero]
  · apply factor_of_distinct_roots hO (oddAxis_degree_le hd.le) _ hoOrder.injective
    intro j
    have hh := value_oddAxis a (o j)
    rw [im_value_phase hs ha] at hh
    have hl : rootPhase a (o j) = (((j : ℕ)+1 : ℕ) : ℝ)*Real.pi := by
      unfold o
      rw [phaseFrequency_level]
      push_cast
      ring
    rw [hl, Real.sin_nat_mul_pi, mul_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (hopos j).ne'

/-- The squared frequency at a positive integer phase level below the
limiting phase of a strictly Hurwitz polynomial. -/
def phaseLevelSquare {a : ℝ[X]} (hs : IsHurwitz a) (k : ℕ)
    (hk : 0 < k) (hn : k < a.natDegree) : ℝ :=
  (phaseFrequency a hs k hk hn) ^ 2

theorem phaseLevelSquare_pos {a : ℝ[X]} (hs : IsHurwitz a) (k : ℕ)
    (hk : 0 < k) (hn : k < a.natDegree) : 0 < phaseLevelSquare hs k hk hn :=
  sq_pos_of_pos (phaseFrequency_pos a hs k hk hn)

/-- Taking the positive square root of the event recovers its exact phase. -/
theorem phaseLevelSquare_phase {a : ℝ[X]} (hs : IsHurwitz a) (k : ℕ)
    (hk : 0 < k) (hn : k < a.natDegree) :
    rootPhase a (Real.sqrt (phaseLevelSquare hs k hk hn)) = (k : ℝ) * (Real.pi / 2) := by
  rw [phaseLevelSquare, Real.sqrt_sq (phaseFrequency_pos a hs k hk hn).le,
    phaseFrequency_level]
  ring

/-- The even coordinate is the odd-numbered phase level. -/
theorem axisRoots_even_phase {n : ℕ} (hn : 1 ≤ n) {a : ℝ[X]} (ha : a.Monic)
    (hd : a.natDegree = n) (hs : IsHurwitz a) (i : Fin (n / 2)) :
    rootPhase a (Real.sqrt ((axisRoots hn ha hd hs).even i)) =
      ((2 * (i : ℕ) + 1 : ℕ) : ℝ) * (Real.pi / 2) :=
  phaseLevelSquare_phase hs _ _ _

/-- The odd coordinate is the even-numbered positive phase level. -/
theorem axisRoots_odd_phase {n : ℕ} (hn : 1 ≤ n) {a : ℝ[X]} (ha : a.Monic)
    (hd : a.natDegree = n) (hs : IsHurwitz a) (i : Fin ((n - 1) / 2)) :
    rootPhase a (Real.sqrt ((axisRoots hn ha hd hs).odd i)) =
      ((2 * (i : ℕ) + 2 : ℕ) : ℝ) * (Real.pi / 2) :=
  phaseLevelSquare_phase hs _ _ _

end
end SPR.General.RadiusBound
