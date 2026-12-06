import SPR.N7.TwoExchangePrice
import SPR.N7.EndFourHeightShape

/-!
# The quadratic numerator on the single-pole growth chart

In the normalized chart the width has value one at the surviving
outer contact. The reference normalization removes the quartic
coefficient of the price numerator and makes it divisible by
the linear factor at that contact.
-/

namespace SPR.N7

open Polynomial

/-- The remaining double-contact pair in the single-pole chart. -/
noncomputable def singlePoleContactPair (l m : ℝ) : ℝ[X] := (X - C l) * (X - C m)

/-- The three reference poles, including the physical origin. -/
noncomputable def singlePoleReference (u v : ℝ) : ℝ[X] := X * (X - C u) * (X - C v)

/-- The common outer normalization and the top residual coefficient
define this affine factor. -/
noncomputable def singlePoleAffine (z : ℝ) : ℝ[X] := C (1 - z) + C z * X

/-- The actual degree-two price numerator exists by exact division
after the top coefficient cancels. -/
theorem singlePole_price_numerator {u l m v : ℝ} {H I U : ℝ[X]}
    (hI : I.natDegree ≤ 2) (hU : U.eval 1 = 1)
    (hS : (1 - X) ^ 2 * H + singlePoleReference u v * U =
      singlePoleContactPair l m ^ 2 * I) :
    let G := singlePoleContactPair l m
    let T := singlePoleReference u v
    let a := G.eval 1
    let z := a * I.coeff 2
    ∃ N : ℝ[X], N.natDegree ≤ 2 ∧
      C a * (G * I) - T * singlePoleAffine z = (1 - X) * N := by
  let G := singlePoleContactPair l m
  let T := singlePoleReference u v
  let a := G.eval 1
  let z := a * I.coeff 2
  let Z := singlePoleAffine z
  let P := C a * (G * I) - T * Z
  have hGm : G.Monic := (monic_X_sub_C l).mul (monic_X_sub_C m)
  have hTm : T.Monic := (monic_X.mul (monic_X_sub_C u)).mul (monic_X_sub_C v)
  have hGd : G.natDegree = 2 := by
    unfold G singlePoleContactPair
    rw [(monic_X_sub_C l).natDegree_mul (monic_X_sub_C m)]
    simp
  have hTd : T.natDegree = 3 := by
    unfold T singlePoleReference
    rw [(monic_X.mul (monic_X_sub_C u)).natDegree_mul (monic_X_sub_C v),
      monic_X.natDegree_mul (monic_X_sub_C u)]
    simp
  have hZd : Z.natDegree ≤ 1 := by unfold Z singlePoleAffine; compute_degree
  have hZ₁ : Z.coeff 1 = z := by
    simp only [Z, singlePoleAffine, coeff_add, coeff_C_mul, coeff_X, coeff_C]
    norm_num
  have hG₂ : G.coeff 2 = 1 := hGd ▸ hGm.coeff_natDegree
  have hT₃ : T.coeff 3 = 1 := hTd ▸ hTm.coeff_natDegree
  have hP₄ : P.coeff 4 = 0 := by
    change (C a * (G * I) - T * Z).coeff 4 = 0
    rw [coeff_sub, coeff_C_mul,
      show 4 = 2 + 2 by decide, coeff_mul_add_eq_of_natDegree_le hGd.le hI,
      show 2 + 2 = 3 + 1 by decide, coeff_mul_add_eq_of_natDegree_le hTd.le hZd,
      hG₂, hT₃, hZ₁, one_mul, one_mul]
    exact sub_self _
  have hPdeg₄ : P.natDegree ≤ 4 := by
    unfold P
    apply natDegree_sub_le_of_le (m := 4) (n := 4)
    · exact (natDegree_C_mul_le _ _).trans
        (natDegree_mul_le.trans (add_le_add hGd.le hI))
    · exact natDegree_mul_le.trans (add_le_add hTd.le hZd)
  have hPdeg : P.natDegree ≤ 3 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro n hn
    rcases (show n = 4 ∨ 4 < n by omega) with rfl | h
    · exact hP₄
    · exact coeff_eq_zero_of_natDegree_lt (hPdeg₄.trans_lt h)
  have hZeval : Z.eval 1 = 1 := by
    simp only [Z, singlePoleAffine, eval_add, eval_mul, eval_C, eval_X, mul_one]
    ring
  have hT1 : T.eval 1 = a ^ 2 * I.eval 1 := by
    have h := congrArg (eval 1) hS
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_one, eval_X, sub_self,
      zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, hU, mul_one] at h
    exact h
  have hPzero : P.eval 1 = 0 := by
    simp only [P, eval_sub, eval_mul, eval_C, hZeval, mul_one, hT1]
    change a * (a * I.eval 1) - a ^ 2 * I.eval 1 = 0
    ring
  obtain ⟨S, hPS⟩ := (dvd_iff_isRoot.mpr hPzero : X - C 1 ∣ P)
  let N := -S
  have hN : N.natDegree ≤ 2 := by
    by_cases hs : S = 0
    · simp [N, hs]
    · have hSd : (X - C (1 : ℝ)).natDegree + S.natDegree = P.natDegree := by
        rw [hPS, (monic_X_sub_C (1 : ℝ)).natDegree_mul' hs]
      rw [natDegree_X_sub_C] at hSd
      simpa only [N, natDegree_neg] using (show S.natDegree ≤ 2 by omega)
  refine ⟨N, hN, ?_⟩
  change P = (1 - X) * N
  rw [hPS, map_one]
  unfold N
  ring

end SPR.N7

/-!
# The two early roots of a strict quadratic price

A negative reading between two positive readings forces two
distinct real roots and fixes the actual quadratic scale.
-/

namespace SPR.N7

open Polynomial Set

/-- A quadratic price that is positive at zero and at the first
reference pole and negative at the chosen comparison point has
two ordered simple roots in those two open intervals. -/
theorem singlePole_price_two_roots {N : ℝ[X]} {u x : ℝ}
    (hN : N.natDegree ≤ 2) (hx : 0 < x) (hxu : x < u)
    (h₀ : 0 < N.eval 0) (hu : 0 < N.eval u) (hn : N.eval x < 0) :
    ∃ f g q : ℝ, f ∈ Ioo 0 x ∧ g ∈ Ioo x u ∧ 0 < q ∧
      N = C q * ((X - C f) * (X - C g)) := by
  obtain ⟨f, hf, hf0⟩ := intermediate_value_Icc' hx.le N.continuous.continuousOn
    (show 0 ∈ Icc (N.eval x) (N.eval 0) from ⟨hn.le, h₀.le⟩)
  obtain ⟨g, hg, hg0⟩ := intermediate_value_Icc hxu.le N.continuous.continuousOn
    (show 0 ∈ Icc (N.eval x) (N.eval u) from ⟨hn.le, hu.le⟩)
  have hf' : f ∈ Ioo 0 x := by
    refine ⟨lt_of_le_of_ne hf.1 ?_, lt_of_le_of_ne hf.2 ?_⟩
    · rintro rfl
      exact h₀.ne' hf0
    · rintro rfl
      exact hn.ne hf0
  have hg' : g ∈ Ioo x u := by
    refine ⟨lt_of_le_of_ne hg.1 ?_, lt_of_le_of_ne hg.2 ?_⟩
    · rintro rfl
      exact hn.ne hg0
    · rintro rfl
      exact hu.ne' hg0
  let G : ℝ[X] := (X - C f) * (X - C g)
  have hGm : G.Monic := (monic_X_sub_C f).mul (monic_X_sub_C g)
  have hGd : G.natDegree = 2 := by
    unfold G
    rw [(monic_X_sub_C f).natDegree_mul (monic_X_sub_C g)]
    simp
  have hfg := hf'.2.trans hg'.1
  have hdiv : G ∣ N :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hfg.ne).isUnit).mul_dvd
      (dvd_iff_isRoot.mpr hf0) (dvd_iff_isRoot.mpr hg0)
  obtain ⟨P, hP⟩ := hdiv
  have hPn : P ≠ 0 := by
    intro he
    simp [hP, he] at h₀
  have hPd : P.natDegree ≤ 0 := by
    rw [hP, hGm.natDegree_mul' hPn, hGd] at hN
    omega
  have hPform := eq_C_of_natDegree_le_zero hPd
  have hfact : N = C (P.coeff 0) * G :=
    hP.trans ((mul_comm G P).trans (congrArg (fun Q ↦ Q * G) hPform))
  have hp : 0 < P.coeff 0 := by
    rw [hfact, eval_mul, eval_C] at h₀
    have hG0 : 0 < G.eval 0 := by
      simp only [G, eval_mul, eval_sub, eval_X, eval_C, zero_sub]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos hf'.1) (neg_neg_of_pos (hx.trans hg'.1))
    exact pos_of_mul_pos_left h₀ hG0.le
  exact ⟨f, g, P.coeff 0, hf', hg', hp, hfact⟩

end SPR.N7
