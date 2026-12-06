import SPR.General.StableBoxes
import SPR.General.WideBoxes.Pairing

/-!
# Compactified imaginary-axis rows

Use the squared-frequency coordinate `u = w² / (1 + w²)`.
Homogenizing the cleared pairing makes each row continuous through
both physical endpoints, jointly with all ordinary box coefficients.
-/

namespace SPR.General

open Polynomial Set
open WideBoxes (pairingCoeff pairingCoeff_distance pairing_sum)

noncomputable section

/-- Coefficient vectors for numerators of degree at most the box order. -/
abbrev RowSpace (n : ℕ) := Fin (n + 1) → ℝ

/-- A single coefficient vector represents an actual real numerator. -/
abbrev numeratorPoly {n : ℕ} (b : RowSpace n) : ℝ[X] :=
  WideBoxes.polynomial b

@[simp] theorem coeff_numeratorPoly {n : ℕ} (b : RowSpace n) (j : Fin (n+1)) :
    (numeratorPoly b).coeff j = b j :=
  WideBoxes.polynomial_coeff b j

theorem natDegree_numeratorPoly_le {n : ℕ} (b : RowSpace n) :
    (numeratorPoly b).natDegree ≤ n :=
  WideBoxes.polynomial_degree_le b

theorem numeratorPoly_eq_of_degree {n : ℕ} {b : ℝ[X]} (hb : b.natDegree ≤ n) :
    numeratorPoly (fun j : Fin (n+1) ↦ b.coeff j) = b := by
  unfold numeratorPoly WideBoxes.polynomial
  rw [Finset.sum_fin_eq_sum_range]
  conv_rhs => rw [b.as_sum_range_C_mul_X_pow' (n := n+1) (Nat.lt_succ_of_le hb)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [dif_pos (Finset.mem_range.mp hi)]

/-- The finite dot product of a row and numerator coefficients. -/
def rowDot {n : ℕ} (r b : RowSpace n) : ℝ := ∑ j, r j * b j

/-- The coefficients of the compactified pairing at `u ∈ [0,1]`.
The definition is a polynomial in `u` and is linear in the numerator. -/
def compactRow {n : ℕ} (a : ℝ[X]) (u : ℝ) : RowSpace n :=
  fun j ↦ ∑ k ∈ Finset.range (n+1),
    pairingCoeff a (X ^ (j : ℕ)) k * u^k * (1-u)^(n-k)

theorem pairingCoeff_numeratorPoly {n : ℕ} (a : ℝ[X]) (b : RowSpace n) (k : ℕ) :
    pairingCoeff a (numeratorPoly b) k =
      ∑ j : Fin (n+1), pairingCoeff a (X ^ (j : ℕ)) k * b j := by
  unfold pairingCoeff numeratorPoly WideBoxes.polynomial
  simp only [Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Dotting the row against a coefficient vector gives the full homogenized pairing. -/
theorem rowDot_compactRow {n : ℕ} (a : ℝ[X]) (b : RowSpace n) (u : ℝ) :
    rowDot (compactRow a u) b =
      ∑ k ∈ Finset.range (n+1),
        pairingCoeff a (numeratorPoly b) k * u^k * (1-u)^(n-k) := by
  unfold rowDot compactRow
  simp only [Finset.sum_mul, pairingCoeff_numeratorPoly]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (n+1))]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- At finite real frequency the dot product is the original cleared pairing
divided by the strictly positive compactification factor. -/
theorem rowDot_at_frequency {n : ℕ} {a : ℝ[X]} (ha : a.natDegree ≤ n)
    (b : RowSpace n) (w : ℝ) :
    rowDot (compactRow a (w^2/(1+w^2))) b =
      Segment.pairing a (numeratorPoly b) w / (1+w^2)^n := by
  rw [rowDot_compactRow, pairing_sum ha (natDegree_numeratorPoly_le b), Finset.sum_div]
  have h : (1+w^2 : ℝ) ≠ 0 := by positivity
  have hsub : 1-w^2/(1+w^2) = 1/(1+w^2) := by field_simp; ring
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Finset.mem_range.mp hk
  rw [hsub, div_pow, div_pow, one_pow, mul_assoc, div_mul_div_comm, mul_one, mul_div_assoc,
    ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ hkn)]

private theorem pairingCoeff_top {n : ℕ} {a b : ℝ[X]}
    (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n) :
    pairingCoeff a b n = b.coeff n * a.coeff n := by
  rw [pairingCoeff_distance]
  suffices ∑ h ∈ Finset.range n, (-1 : ℝ) ^ (h + 1) *
      (b.coeff (n-(h+1))*a.coeff (n+h+1)+a.coeff (n-(h+1))*b.coeff (n+h+1)) = 0 by
    rw [this, add_zero]
  apply Finset.sum_eq_zero
  intro h _
  rw [coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < n+h+1),
    coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < n+h+1)]
  simp

/-- The zero-frequency row pairs the two constant coefficients. -/
@[simp] theorem rowDot_compactRow_zero {n : ℕ} (a : ℝ[X]) (b : RowSpace n) :
    rowDot (compactRow a 0) b = b 0 * a.coeff 0 := by
  rw [rowDot_compactRow, Finset.sum_range_succ']
  have hc : (numeratorPoly b).coeff 0 = b 0 := coeff_numeratorPoly b 0
  simp [pairingCoeff, WideBoxes.coeff_reflect_argument, hc]

/-- The infinite-frequency row pairs the two leading degree-`n` coefficients. -/
@[simp] theorem rowDot_compactRow_one {n : ℕ} {a : ℝ[X]} (ha : a.natDegree ≤ n)
    (b : RowSpace n) :
    rowDot (compactRow a 1) b = b (Fin.last n) * a.coeff n := by
  rw [rowDot_compactRow, Finset.sum_range_succ]
  have hzero : ∑ k ∈ Finset.range n,
      pairingCoeff a (numeratorPoly b) k * (1:ℝ)^k * (1-1)^(n-k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [sub_self, zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hk)), mul_zero]
  rw [hzero, zero_add, Nat.sub_self, pow_zero, one_pow, mul_one, mul_one,
    pairingCoeff_top ha (natDegree_numeratorPoly_le b)]
  exact congrArg (· * a.coeff n) (coeff_numeratorPoly b (Fin.last n))

private theorem continuous_monic_coeff {n : ℕ} (i : ℕ) :
    Continuous (fun a : Fin n → ℝ ↦ (monicPoly a).coeff i) := by
  by_cases hi : i < n
  · have he (a : Fin n → ℝ) : (monicPoly a).coeff i = a ⟨i, hi⟩ := coeff_monicPoly a ⟨i, hi⟩
    simp only [he]
    exact continuous_apply _
  · have he (a : Fin n → ℝ) : (monicPoly a).coeff i = if i=n then 1 else 0 := by
      split_ifs with h
      · rw [h]
        exact (congrArg (monicPoly a).coeff (monicPoly_degree a).2.symm).trans
          (monicPoly_degree a).1.leadingCoeff
      · exact coeff_eq_zero_of_natDegree_lt (by have := (monicPoly_degree a).2; omega)
    simp only [he]
    exact continuous_const

/-- Joint continuity on coefficient vectors and the compactified axis. -/
theorem continuous_compactRow (n : ℕ) :
    Continuous (fun x : (Fin n → ℝ) × ℝ ↦ compactRow (n := n) (monicPoly x.1) x.2) := by
  apply continuous_pi
  intro j
  simp only [compactRow, WideBoxes.pairingCoeff_sum]
  refine continuous_finsetSum _ fun k _ ↦ ?_
  have h : Continuous (fun x : (Fin n → ℝ) × ℝ ↦
      ∑ i ∈ Finset.range (2*k+1), (-1 : ℝ)^(k+i) *
        (X ^ (j : ℕ) : ℝ[X]).coeff (2*k-i) * (monicPoly x.1).coeff i) := by
    refine continuous_finsetSum _ fun i _ ↦ ?_
    exact continuous_const.mul ((continuous_monic_coeff i).comp continuous_fst)
  exact (h.mul (continuous_snd.pow _)).mul ((continuous_const.sub continuous_snd).pow _)

/-- All physical compactified rows from the actual ordinary box. -/
def Box.compactRows {n : ℕ} (K : Box n) : Set (RowSpace n) :=
  (fun x : (Fin n → ℝ) × ℝ ↦ compactRow (n := n) (monicPoly x.1) x.2) ''
    (K.coefficients ×ˢ Icc 0 1)

theorem Box.compactRow_mem {n : ℕ} {K : Box n} {a : ℝ[X]} (ha : K.Contains a)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : compactRow a u ∈ K.compactRows := by
  refine ⟨((fun j : Fin n ↦ a.coeff j), u), ⟨⟨fun j ↦ (ha.2.2 j).1,
    fun j ↦ (ha.2.2 j).2⟩, hu⟩, ?_⟩
  change compactRow (monicPoly (fun j : Fin n ↦ a.coeff j)) u = compactRow a u
  rw [← eq_monicPoly_of_monic ha.1 ha.2.1]

theorem Box.isCompact_compactRows {n : ℕ} (K : Box n) : IsCompact K.compactRows :=
  (K.isCompact_coefficients.prod isCompact_Icc).image (continuous_compactRow n)

end

end SPR.General
