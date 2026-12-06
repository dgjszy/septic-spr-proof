import SPR.N7.PhaseWordSieve
import Mathlib.Data.Real.Basic

/-!
# Real semantics of the finite event signs

An axis readout has an exact sign, possibly zero. A comparison readout
can also be unknown, so its zero entry places no restriction on the
value of the polynomial.
-/

namespace SPR.N7.EventSign

instance : LawfulBEq EventSign where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | contradiction
  rfl {a} := by cases a <;> decide

noncomputable section

/-- The exact sign of a real axis value. -/
def ofReal (x : ℝ) : EventSign :=
  if x < 0 then .neg else if 0 < x then .pos else .zero

@[simp] theorem ofReal_eq_neg {x : ℝ} : ofReal x = .neg ↔ x < 0 := by
  unfold ofReal
  split_ifs <;> simp_all

@[simp] theorem ofReal_eq_pos {x : ℝ} : ofReal x = .pos ↔ 0 < x := by
  unfold ofReal
  split_ifs with hn hp
  · simp [not_lt.mpr hn.le]
  · simp [hp]
  · simp [hp]

@[simp] theorem ofReal_eq_zero {x : ℝ} : ofReal x = .zero ↔ x = 0 := by
  unfold ofReal
  split_ifs <;> (constructor <;> intro h <;> first | contradiction | linarith | rfl)

theorem ofReal_mul (x y : ℝ) : ofReal (x * y) = mul (ofReal x) (ofReal y) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ofReal_eq_neg.mpr hx]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [ofReal_eq_neg.mpr hy]
      exact ofReal_eq_pos.mpr (mul_pos_of_neg_of_neg hx hy)
    · rw [mul_zero, ofReal_eq_zero.mpr rfl]
      rfl
    · rw [ofReal_eq_pos.mpr hy]
      exact ofReal_eq_neg.mpr (mul_neg_of_neg_of_pos hx hy)
  · rw [zero_mul, ofReal_eq_zero.mpr rfl]
    rfl
  · rw [ofReal_eq_pos.mpr hx]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [ofReal_eq_neg.mpr hy]
      exact ofReal_eq_neg.mpr (mul_neg_of_pos_of_neg hx hy)
    · rw [mul_zero, ofReal_eq_zero.mpr rfl]
      rfl
    · rw [ofReal_eq_pos.mpr hy]
      exact ofReal_eq_pos.mpr (mul_pos hx hy)

theorem ofReal_neg (x : ℝ) : ofReal (-x) = (ofReal x).reverse := by
  rw [← neg_one_mul, ofReal_mul, ofReal_eq_neg.mpr (by norm_num : (-1 : ℝ) < 0)]
  cases ofReal x <;> rfl

theorem ofReal_mul_pos {c x : ℝ} (hc : 0 < c) : ofReal (c * x) = ofReal x := by
  rw [ofReal_mul, ofReal_eq_pos.mpr hc]
  cases ofReal x <;> rfl

theorem ofReal_eq_of_mul_pos {x y : ℝ} (h : 0 < x * y) :
    ofReal x = ofReal y := by
  rcases mul_pos_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [ofReal_eq_pos.mpr hx, ofReal_eq_pos.mpr hy]
  · rw [ofReal_eq_neg.mpr hx, ofReal_eq_neg.mpr hy]

theorem ofReal_eq_reverse_of_mul_neg {x y : ℝ} (h : x * y < 0) :
    ofReal y = (ofReal x).reverse := by
  rcases mul_neg_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [ofReal_eq_pos.mpr hx, ofReal_eq_neg.mpr hy]
    rfl
  · rw [ofReal_eq_neg.mpr hx, ofReal_eq_pos.mpr hy]
    rfl

theorem mul_neg_of_sign_reverse {x y : ℝ} (hx : x ≠ 0)
    (h : ofReal y = (ofReal x).reverse) : x * y < 0 := by
  rcases lt_or_gt_of_ne hx with hx' | hx'
  · rw [ofReal_eq_neg.mpr hx'] at h
    exact mul_neg_of_neg_of_pos hx' (ofReal_eq_pos.mp h)
  · rw [ofReal_eq_pos.mpr hx'] at h
    exact mul_neg_of_pos_of_neg hx' (ofReal_eq_neg.mp h)

theorem ofReal_of_nonzero {x : ℝ} (hx : x ≠ 0) :
    ofReal x = if decide (x < 0) then .neg else .pos := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [ofReal_eq_neg.mpr h]
    simp [h]
  · rw [ofReal_eq_pos.mpr h]
    simp [h.not_gt]

/-- A strict comparison readout certifies its stated sign. An unknown
readout is represented by `zero`. -/
def Reads (s : EventSign) (x : ℝ) : Prop :=
  s = .zero ∨ ofReal x = s

theorem Reads.mul_pos {s : EventSign} {x c : ℝ} (h : s.Reads x) (hc : 0 < c) :
    s.Reads (c * x) := by
  simpa only [Reads, ofReal_mul_pos hc] using h

theorem agrees_add (x y : ℝ) : (agree (ofReal x) (ofReal y)).Reads (x + y) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ofReal_eq_neg.mpr hx]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [ofReal_eq_neg.mpr hy]
      exact Or.inr (ofReal_eq_neg.mpr (add_neg hx hy))
    · rw [ofReal_eq_zero.mpr rfl, add_zero]
      exact Or.inr (ofReal_eq_neg.mpr hx)
    · rw [ofReal_eq_pos.mpr hy]
      exact Or.inl rfl
  · rw [ofReal_eq_zero.mpr rfl, zero_add]
    exact Or.inr rfl
  · rw [ofReal_eq_pos.mpr hx]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [ofReal_eq_neg.mpr hy]
      exact Or.inl rfl
    · rw [ofReal_eq_zero.mpr rfl, add_zero]
      exact Or.inr (ofReal_eq_pos.mpr hx)
    · rw [ofReal_eq_pos.mpr hy]
      exact Or.inr (ofReal_eq_pos.mpr (add_pos hx hy))

end

end SPR.N7.EventSign
