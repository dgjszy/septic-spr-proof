import SPR.N7.PhaseCells
import SPR.N7.PhysicalRootBands

/-!
# Reference-root events and their allowed coincidences

The true positive reference roots are indexed by phase levels of its
Hurwitz core. An origin factor shifts every level by one. At a
reference root the other reference axis has the same strict sign as
both corresponding source ends. In particular, an opposite-parity
source root cannot share that event.
-/

namespace SPR.N7

open Polynomial Complex Set SPR.General SPR.General.RadiusBound

noncomputable section

local notation "quarter" => (Real.pi / 2)

/-- Number of positive reference axis crossings, excluding the physical origin. -/
def ReferencePhase.rootCount {b : ℝ[X]} (B : ReferencePhase b) : ℕ :=
  B.core.natDegree - 1

/-- The integer phase level of a positive reference crossing. -/
def ReferencePhase.rootLevel {b : ℝ[X]} (B : ReferencePhase b) (i : Fin B.rootCount) : ℕ :=
  (i : ℕ) + 1 + (if B.origin then 1 else 0)

/-- The squared frequency of a true positive reference crossing. -/
def ReferencePhase.rootEvent {b : ℝ[X]} (B : ReferencePhase b) (i : Fin B.rootCount) : ℝ :=
  phaseLevelSquare B.hurwitz ((i : ℕ) + 1) (by omega) (by
    have hi := i.isLt
    unfold ReferencePhase.rootCount at hi
    omega)

theorem ReferencePhase.rootEvent_pos {b : ℝ[X]} (B : ReferencePhase b) (i : Fin B.rootCount) :
    0 < B.rootEvent i := phaseLevelSquare_pos B.hurwitz _ _ _

theorem ReferencePhase.rootEvent_angle {b : ℝ[X]} (B : ReferencePhase b) (i : Fin B.rootCount) :
    B.angle (Real.sqrt (B.rootEvent i)) = (B.rootLevel i : ℝ) * quarter := by
  unfold ReferencePhase.angle ReferencePhase.rootEvent ReferencePhase.rootLevel
  rw [phaseLevelSquare_phase]
  cases h : B.origin <;>
    simp only [h, Bool.false_eq_true, if_true, if_false, add_zero, Nat.cast_add, Nat.cast_one] <;>
    ring

theorem ReferencePhase.angle_strictMono {b : ℝ[X]} (B : ReferencePhase b)
    (hn : 0 < B.core.natDegree) : StrictMono B.angle := by
  intro x y hxy
  unfold ReferencePhase.angle
  linarith only [rootPhase_strictMono B.hurwitz hn hxy]

/-- The positive reference roots occur in their exact increasing phase order. -/
theorem ReferencePhase.rootEvent_strictMono {b : ℝ[X]} (B : ReferencePhase b) :
    StrictMono B.rootEvent := by
  intro i j hj
  have hi := i.isLt
  unfold ReferencePhase.rootCount at hi
  have hn : 0 < B.core.natDegree := by omega
  have hphase : B.angle (Real.sqrt (B.rootEvent i)) < B.angle (Real.sqrt (B.rootEvent j)) := by
    rw [B.rootEvent_angle, B.rootEvent_angle]
    apply mul_lt_mul_of_pos_right _ Real.pi_div_two_pos
    exact_mod_cast (show B.rootLevel i < B.rootLevel j from
      (Nat.add_lt_add_right (Nat.add_lt_add_right hj 1) _))
  have h := (B.angle_strictMono hn).lt_iff_lt.mp hphase
  exact (Real.sqrt_lt_sqrt_iff (B.rootEvent_pos i).le).mp h

private theorem level_before_cell {m r : ℕ} {θ : ℝ} (h : InPhaseCell r θ) :
    (m : ℝ) * quarter < θ ↔ m ≤ r := by
  constructor
  · exact fun hlt ↦ h.index_le hlt.le
  · intro hm
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) Real.pi_div_two_pos.le).trans_lt h.1

private theorem cell_before_level {m r : ℕ} {θ : ℝ} (h : InPhaseCell r θ) :
    θ < (m : ℝ) * quarter ↔ r < m := by
  constructor
  · exact fun hlt ↦ h.index_lt hlt.le
  · intro hm
    have hcmp : (r : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hm
    exact h.2.trans_le (mul_le_mul_of_nonneg_right hcmp Real.pi_div_two_pos.le)

/-- A cell counts exactly the reference crossings behind it and excludes
all later ones. In particular no positive contact shares a reference root. -/
theorem ReferencePhase.rootEvent_compare {b : ℝ[X]} (B : ReferencePhase b)
    (i : Fin B.rootCount) {r : ℕ} {w : ℝ} (hw : 0 < w) (h : InPhaseCell r (B.angle w)) :
    (B.rootEvent i < w ^ 2 ↔ B.rootLevel i ≤ r) ∧
      (w ^ 2 < B.rootEvent i ↔ r < B.rootLevel i) := by
  have hi := i.isLt
  unfold ReferencePhase.rootCount at hi
  have hn : 0 < B.core.natDegree := by omega
  have hmono := B.angle_strictMono hn
  have hsqrt : Real.sqrt (w ^ 2) = w := Real.sqrt_sq hw.le
  have ha : (B.rootEvent i < w ^ 2 ↔
      B.angle (Real.sqrt (B.rootEvent i)) < B.angle w) := by
    rw [hmono.lt_iff_lt]
    have hh : Real.sqrt (B.rootEvent i) < Real.sqrt (w ^ 2) ↔ B.rootEvent i < w ^ 2 :=
      Real.sqrt_lt_sqrt_iff (B.rootEvent_pos i).le
    rw [hsqrt] at hh
    exact hh.symm
  have hb : (w ^ 2 < B.rootEvent i ↔
      B.angle w < B.angle (Real.sqrt (B.rootEvent i))) := by
    rw [hmono.lt_iff_lt]
    have hh : Real.sqrt (w ^ 2) < Real.sqrt (B.rootEvent i) ↔ w ^ 2 < B.rootEvent i :=
      Real.sqrt_lt_sqrt_iff (sq_nonneg w)
    rw [hsqrt] at hh
    exact hh.symm
  rw [B.rootEvent_angle] at ha hb
  exact ⟨ha.trans (level_before_cell h), hb.trans (cell_before_level h)⟩

private theorem parity_boundary_even {n : ℕ} (hn : n % 2 = 1) :
    Real.cos ((n : ℝ) * quarter) = 0 := by
  have h : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : n = 2 * (n / 2) + 1)
  rw [h, show (2 * ((n / 2 : ℕ) : ℝ) + 1) * quarter =
    ((n / 2 : ℕ) : ℝ) * Real.pi + quarter by ring]
  rw [Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

private theorem parity_boundary_odd {n : ℕ} (hn : n % 2 = 0) :
    Real.sin ((n : ℝ) * quarter) = 0 := by
  have h : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n = 2 * (n / 2))
  rw [h, show 2 * ((n / 2 : ℕ) : ℝ) * quarter = ((n / 2 : ℕ) : ℝ) * Real.pi by ring]
  exact Real.sin_nat_mul_pi _

theorem ReferencePhase.even_axis_root {b : ℝ[X]} (B : ReferencePhase b) (i : Fin B.rootCount)
    (hi : B.rootLevel i % 2 = 1) : (evenAxis b).eval (B.rootEvent i) = 0 := by
  have h := congrArg Complex.re (B.value (Real.sqrt (B.rootEvent i)))
  simp only [axis, value_evenAxis, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h
  rw [Real.sq_sqrt (B.rootEvent_pos i).le, B.rootEvent_angle, parity_boundary_even hi, mul_zero] at h
  exact h

theorem ReferencePhase.odd_axis_root {b : ℝ[X]} (B : ReferencePhase b) (i : Fin B.rootCount)
    (hi : B.rootLevel i % 2 = 0) : (oddAxis b).eval (B.rootEvent i) = 0 := by
  have h := congrArg Complex.im (B.value (Real.sqrt (B.rootEvent i)))
  simp only [axis, value_oddAxis, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h
  rw [Real.sq_sqrt (B.rootEvent_pos i).le, B.rootEvent_angle, parity_boundary_odd hi, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (Real.sqrt_pos.mpr (B.rootEvent_pos i)).ne'

/-- Lower and upper ends of the source on the other parity must have the
strict sign of the other reference axis at a positive reference root. -/
theorem reference_root_strict_pairing {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) {x : ℝ} (hx : 0 < x) :
    let b := numeratorPoly D.weak
    ((evenAxis b).eval x = 0 → ∀ o : Bool, 0 < (oddAxis b).eval x * (oddEnd K o).eval x) ∧
      ((oddAxis b).eval x = 0 → ∀ e : Bool, 0 < (evenAxis b).eval x * (evenEnd K e).eval x) := by
  let b := numeratorPoly D.weak
  obtain ⟨hb, hd, _, hw, _⟩ := weakReference_properties hs D
  obtain ⟨⟨i, hi, hiw⟩, ⟨j, hj, hjw⟩⟩ := active_parity_widths_of_failure hs hf
  have hd' : 2 ≤ b.natDegree := by
    change b.natDegree = 6 ∨ b.natDegree = 7 at hd
    omega
  have hpos (a : ℝ[X]) (ha : K.Contains a)
      (hz : (evenAxis b).eval x = 0 ∨ (oddAxis b).eval x = 0) :
      0 < Segment.pairing a b (Real.sqrt x) :=
    weak_pairing_pos_at_axis_root hs ha hb hd' (natDegree_numeratorPoly_le _) hw
      ⟨i, hi, sub_pos.mp hiw⟩ ⟨j, hj, sub_pos.mp hjw⟩
      (Real.sqrt_pos.mpr hx).ne' (by rwa [Real.sq_sqrt hx.le])
  constructor
  · intro he o
    have h := hpos _ (parityCorner_mem K false o) (Or.inl he)
    rw [pairing_axes, Real.sq_sqrt hx.le, he, zero_mul, zero_add, oddAxis_parityCorner] at h
    exact pos_of_mul_pos_right (by simpa only [mul_assoc] using h) hx.le
  · intro ho e
    have h := hpos _ (parityCorner_mem K e false) (Or.inr ho)
    rwa [pairing_axes, Real.sq_sqrt hx.le, ho, mul_zero, zero_mul, add_zero,
      evenAxis_parityCorner] at h

end

end SPR.N7
