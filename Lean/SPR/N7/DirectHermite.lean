import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-!
# Two-node Hermite interpolation in the direct terminal chart

This module constructs the cubic from the actual values and derivatives at
the two lower contacts. The last-root identity gives the polynomial numerator
of the first variation used in the transport toward the terminal faces.
-/

namespace SPR.N7

open Polynomial

private noncomputable def hermiteTerm (a b y d : ℝ) : ℝ[X] :=
  (C ((a - b)⁻¹) * (X - C b)) ^ 2 *
    (C y + C (d - 2 * y / (a - b)) * (X - C a))

/-- The cubic with the specified values and first derivatives at two distinct nodes. -/
noncomputable def directHermite (a b yₐ yᵦ dₐ dᵦ : ℝ) : ℝ[X] :=
  hermiteTerm a b yₐ dₐ + hermiteTerm b a yᵦ dᵦ

private theorem hermiteTerm_degree (a b y d : ℝ) : (hermiteTerm a b y d).natDegree ≤ 3 := by
  have hlin (s r : ℝ) : (C s * (X - C r)).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le r)
  have hquad : ((C ((a - b)⁻¹) * (X - C b)) ^ 2).natDegree ≤ 2 := by
    rw [natDegree_pow]
    exact Nat.mul_le_mul_left 2 (hlin _ _)
  have htail : (C y + C (d - 2 * y / (a - b)) * (X - C a)).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) (hlin _ _)
  exact (natDegree_mul_le.trans (Nat.add_le_add hquad htail))

/-- The interpolation polynomial has degree at most three, including
when its cubic coefficient vanishes. -/
theorem directHermite_degree (a b yₐ yᵦ dₐ dᵦ : ℝ) :
    (directHermite a b yₐ yᵦ dₐ dᵦ).natDegree ≤ 3 :=
  natDegree_add_le_of_degree_le (hermiteTerm_degree _ _ _ _) (hermiteTerm_degree _ _ _ _)

private theorem hermiteTerm_value_left {a b : ℝ} (hab : a ≠ b) (y d : ℝ) :
    (hermiteTerm a b y d).eval a = y := by
  simp [hermiteTerm, inv_mul_cancel₀ (sub_ne_zero.mpr hab)]

private theorem hermiteTerm_derivative_left {a b : ℝ} (hab : a ≠ b) (y d : ℝ) :
    (hermiteTerm a b y d).derivative.eval a = d := by
  simp [hermiteTerm, derivative_mul, derivative_pow, derivative_add, derivative_sub,
    inv_mul_cancel₀ (sub_ne_zero.mpr hab)]
  field_simp [sub_ne_zero.mpr hab]
  ring

private theorem hermiteTerm_zero_right (a b y d : ℝ) :
    (hermiteTerm a b y d).eval b = 0 ∧ (hermiteTerm a b y d).derivative.eval b = 0 := by
  simp [hermiteTerm, derivative_add, derivative_sub, derivative_mul, derivative_pow]

/-- The four exact interpolation conditions, with derivatives in the
original squared-frequency variable. -/
theorem directHermite_jets {a b : ℝ} (hab : a ≠ b) (yₐ yᵦ dₐ dᵦ : ℝ) :
    let P := directHermite a b yₐ yᵦ dₐ dᵦ
    P.eval a = yₐ ∧ P.derivative.eval a = dₐ ∧
      P.eval b = yᵦ ∧ P.derivative.eval b = dᵦ := by
  dsimp [directHermite]
  simp only [eval_add, derivative_add, hermiteTerm_value_left hab,
    hermiteTerm_value_left hab.symm, hermiteTerm_derivative_left hab,
    hermiteTerm_derivative_left hab.symm, (hermiteTerm_zero_right b a yᵦ dᵦ).1,
    (hermiteTerm_zero_right b a yᵦ dᵦ).2, (hermiteTerm_zero_right a b yₐ dₐ).1,
    (hermiteTerm_zero_right a b yₐ dₐ).2, add_zero, zero_add, and_self]

private theorem square_dvd_of_zero_jets {P : ℝ[X]} {a : ℝ}
    (ha : P.eval a = 0) (hda : P.derivative.eval a = 0) : (X - C a) ^ 2 ∣ P := by
  obtain ⟨R, rfl⟩ := dvd_iff_isRoot.mpr ha
  have hR : R.eval a = 0 := by
    simpa [derivative_mul, derivative_sub] using hda
  simpa only [pow_two] using mul_dvd_mul_left (X - C a) (dvd_iff_isRoot.mpr hR)

private theorem doublePair_dvd {P : ℝ[X]} {a b : ℝ} (hab : a ≠ b)
    (ha : P.eval a = 0) (hda : P.derivative.eval a = 0)
    (hb : P.eval b = 0) (hdb : P.derivative.eval b = 0) :
    ((X - C a) * (X - C b)) ^ 2 ∣ P := by
  have hcop := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
  rw [mul_pow]
  exact hcop.pow.mul_dvd (square_dvd_of_zero_jets ha hda) (square_dvd_of_zero_jets hb hdb)

/-- A polynomial of degree at most three is determined by its two values
and two slopes at distinct physical contacts. -/
theorem eq_directHermite {P : ℝ[X]} {a b : ℝ} (hab : a ≠ b) (hdeg : P.natDegree ≤ 3) :
    P = directHermite a b (P.eval a) (P.eval b) (P.derivative.eval a) (P.derivative.eval b) := by
  let H := directHermite a b (P.eval a) (P.eval b) (P.derivative.eval a) (P.derivative.eval b)
  obtain ⟨ha, hda, hb, hdb⟩ :=
    directHermite_jets hab (P.eval a) (P.eval b) (P.derivative.eval a) (P.derivative.eval b)
  have hdvd : ((X - C a) * (X - C b)) ^ 2 ∣ P - H := by
    apply doublePair_dvd hab <;> simp [H, derivative_sub, ha, hda, hb, hdb]
  apply sub_eq_zero.mp
  apply eq_zero_of_dvd_of_natDegree_lt hdvd
  rw [natDegree_pow, (monic_X_sub_C a).natDegree_mul (monic_X_sub_C b)]
  exact (natDegree_sub_le _ _).trans_lt
    (lt_of_le_of_lt (max_le hdeg (directHermite_degree _ _ _ _ _ _)) (by simp))

private theorem hermiteTerm_linear_image (L : ℝ[X] →ₗ[ℝ] ℝ) (a b y d : ℝ) :
    let F := (C ((a - b)⁻¹) * (X - C b)) ^ 2
    L (hermiteTerm a b y d) =
      y * L (F * (1 - C (2 / (a - b)) * (X - C a))) + d * L (F * (X - C a)) := by
  dsimp only
  let F := (C ((a - b)⁻¹) * (X - C b)) ^ 2
  have h : hermiteTerm a b y d =
      y • (F * (1 - C (2 / (a - b)) * (X - C a))) + d • (F * (X - C a)) := by
    rw [hermiteTerm, smul_eq_C_mul, smul_eq_C_mul,
      show 2 * y / (a - b) = (2 / (a - b)) * y by ring, map_sub, C_mul]
    change F * (C y + (C d - C (2 / (a - b)) * C y) * (X - C a)) = _
    ring
  simp only [h, map_add, map_smul, smul_eq_mul]
  rfl

/-- A linear readout preserves componentwise addition and scaling of the
four interpolation conditions. -/
theorem directHermite_image_add_smul (L : ℝ[X] →ₗ[ℝ] ℝ)
    (a b q yₐ yᵦ dₐ dᵦ zₐ zᵦ eₐ eᵦ : ℝ) :
    L (directHermite a b (yₐ + q * zₐ) (yᵦ + q * zᵦ) (dₐ + q * eₐ) (dᵦ + q * eᵦ)) =
      L (directHermite a b yₐ yᵦ dₐ dᵦ) + q * L (directHermite a b zₐ zᵦ eₐ eᵦ) := by
  simp only [directHermite, map_add, hermiteTerm_linear_image]
  ring

/-- Every linear readout is continuous in four continuously varying
Hermite data at fixed contacts. -/
theorem continuous_directHermite_readout {α : Type*} [TopologicalSpace α]
    (L : ℝ[X] →ₗ[ℝ] ℝ) (a b : ℝ) {ya yb da db : α → ℝ}
    (hya : Continuous ya) (hyb : Continuous yb) (hda : Continuous da) (hdb : Continuous db) :
    Continuous (fun z ↦ L (directHermite a b (ya z) (yb z) (da z) (db z))) := by
  simp only [directHermite, map_add, hermiteTerm_linear_image]
  fun_prop

/-- Evaluating the interpolant is jointly continuous in the four data
and the evaluation coordinate. -/
theorem continuous_directHermite_eval {α : Type*} [TopologicalSpace α]
    (a b : ℝ) {ya yb da db x : α → ℝ} (hya : Continuous ya) (hyb : Continuous yb)
    (hda : Continuous da) (hdb : Continuous db) (hx : Continuous x) :
    Continuous (fun z ↦ (directHermite a b (ya z) (yb z) (da z) (db z)).eval (x z)) := by
  simp only [directHermite, hermiteTerm, eval_add, eval_mul, eval_pow, eval_sub, eval_C, eval_X]
  fun_prop

/-- Interpolation commutes with the parameter derivative after any linear
polynomial readout. In particular this applies to evaluation and to the
cubic coefficient that defines the transport gain. -/
theorem hasDerivAt_directHermite_image (L : ℝ[X] →ₗ[ℝ] ℝ) (a b : ℝ)
    {ya yb da db : ℝ → ℝ} {w yₐ' yᵦ' dₐ' dᵦ' : ℝ}
    (hya : HasDerivAt ya yₐ' w) (hyb : HasDerivAt yb yᵦ' w)
    (hda : HasDerivAt da dₐ' w) (hdb : HasDerivAt db dᵦ' w) :
    HasDerivAt (fun t ↦ L (directHermite a b (ya t) (yb t) (da t) (db t)))
      (L (directHermite a b yₐ' yᵦ' dₐ' dᵦ')) w := by
  simp only [directHermite, map_add, hermiteTerm_linear_image]
  exact ((hya.mul_const _).add (hda.mul_const _)).add
    ((hyb.mul_const _).add (hdb.mul_const _))

/-- Differentiating the moving last-root interpolation replaces its
quadratically varying jets by the stated linear jets. -/
theorem hasDerivAt_directHermite_last_root (L : ℝ[X] →ₗ[ℝ] ℝ) (a b w Jₐ Jᵦ dJₐ dJᵦ : ℝ) :
    HasDerivAt
      (fun s ↦ L (directHermite a b ((s - a)^2 * Jₐ) ((s - b)^2 * Jᵦ)
        ((s - a)^2 * dJₐ - 2 * (s - a) * Jₐ) ((s - b)^2 * dJᵦ - 2 * (s - b) * Jᵦ)))
      (L (directHermite a b (2 * (w - a) * Jₐ) (2 * (w - b) * Jᵦ)
        (2 * (w - a) * dJₐ - 2 * Jₐ) (2 * (w - b) * dJᵦ - 2 * Jᵦ))) w := by
  have hvalue (x j : ℝ) :
      HasDerivAt (fun s : ℝ ↦ (s - x)^2 * j) (2 * (w - x) * j) w := by
    convert (((hasDerivAt_id w).sub_const x).pow 2).mul_const j using 1
    simp
  have hslope (x j dj : ℝ) :
      HasDerivAt (fun s : ℝ ↦ (s - x)^2 * dj - 2 * (s - x) * j)
        (2 * (w - x) * dj - 2 * j) w := by
    convert (hvalue x dj).sub ((((hasDerivAt_id w).sub_const x).const_mul 2).mul_const j) using 1
    simp
  exact hasDerivAt_directHermite_image L a b (hvalue a Jₐ) (hvalue b Jᵦ)
    (hslope a Jₐ dJₐ) (hslope b Jᵦ dJᵦ)

private theorem eq_coeff_four_mul_doublePair {P : ℝ[X]} {a b : ℝ} (hab : a ≠ b)
    (hdeg : P.natDegree ≤ 4) (ha : P.eval a = 0) (hda : P.derivative.eval a = 0)
    (hb : P.eval b = 0) (hdb : P.derivative.eval b = 0) :
    P = C (P.coeff 4) * ((X - C a) * (X - C b)) ^ 2 := by
  let F := ((X - C a) * (X - C b)) ^ 2
  have hFm : F.Monic := ((monic_X_sub_C a).mul (monic_X_sub_C b)).pow 2
  have hFd : F.natDegree = 4 := by
    dsimp only [F]
    rw [natDegree_pow, (monic_X_sub_C a).natDegree_mul (monic_X_sub_C b)]
    simp
  obtain ⟨S, hS⟩ := doublePair_dvd hab ha hda hb hdb
  change P = F * S at hS
  have hSd : S.natDegree ≤ 0 := by
    by_cases hs : S = 0
    · simp [hs]
    rw [hS, natDegree_mul hFm.ne_zero hs, hFd] at hdeg
    omega
  have hs := eq_C_of_natDegree_le_zero hSd
  have hcoef : P.coeff 4 = S.coeff 0 := by
    rw [hS, hs, coeff_mul_C, ← hFd, hFm.coeff_natDegree, one_mul]
    simp
  rw [hcoef, hS]
  conv_lhs => rw [hs]
  exact mul_comm _ _

/-- The interpolation part of the last-root derivative identity.
Here the jets of `P` come from `(w-t)^2 J(t)` and the jets of `R`
come from `2(w-t)J(t)` at the two fixed nodes. -/
theorem directHermite_last_root_identity {a b : ℝ} (hab : a ≠ b)
    (w Jₐ Jᵦ dJₐ dJᵦ : ℝ) :
    let P := directHermite a b ((w - a)^2 * Jₐ) ((w - b)^2 * Jᵦ)
      ((w - a)^2 * dJₐ - 2 * (w - a) * Jₐ) ((w - b)^2 * dJᵦ - 2 * (w - b) * Jᵦ)
    let R := directHermite a b (2 * (w - a) * Jₐ) (2 * (w - b) * Jᵦ)
      (2 * (w - a) * dJₐ - 2 * Jₐ) (2 * (w - b) * dJᵦ - 2 * Jᵦ)
    (C w - X) * R - C 2 * P = C (-R.coeff 3) * ((X - C a) * (X - C b))^2 := by
  dsimp only
  let P := directHermite a b ((w - a)^2 * Jₐ) ((w - b)^2 * Jᵦ)
    ((w - a)^2 * dJₐ - 2 * (w - a) * Jₐ) ((w - b)^2 * dJᵦ - 2 * (w - b) * Jᵦ)
  let R := directHermite a b (2 * (w - a) * Jₐ) (2 * (w - b) * Jᵦ)
    (2 * (w - a) * dJₐ - 2 * Jₐ) (2 * (w - b) * dJᵦ - 2 * Jᵦ)
  let Q := (C w - X) * R - C 2 * P
  change Q = C (-R.coeff 3) * ((X - C a) * (X - C b))^2
  have hp : P.natDegree ≤ 3 := directHermite_degree _ _ _ _ _ _
  have hr : R.natDegree ≤ 3 := directHermite_degree _ _ _ _ _ _
  have hlin : (C w - X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hq : Q.natDegree ≤ 4 :=
    (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add hlin hr))
      ((natDegree_C_mul_le _ _).trans (hp.trans (by decide))))
  obtain ⟨hpa, hpda, hpb, hpdb⟩ := directHermite_jets hab
    ((w - a)^2 * Jₐ) ((w - b)^2 * Jᵦ)
    ((w - a)^2 * dJₐ - 2 * (w - a) * Jₐ) ((w - b)^2 * dJᵦ - 2 * (w - b) * Jᵦ)
  obtain ⟨hra, hrda, hrb, hrdb⟩ := directHermite_jets hab
    (2 * (w - a) * Jₐ) (2 * (w - b) * Jᵦ)
    (2 * (w - a) * dJₐ - 2 * Jₐ) (2 * (w - b) * dJᵦ - 2 * Jᵦ)
  change P.eval a = _ at hpa
  change P.eval b = _ at hpb
  change P.derivative.eval a = _ at hpda
  change P.derivative.eval b = _ at hpdb
  change R.eval a = _ at hra
  change R.eval b = _ at hrb
  change R.derivative.eval a = _ at hrda
  change R.derivative.eval b = _ at hrdb
  have hqa : Q.eval a = 0 := by
    change ((C w - X) * R - C 2 * P).eval a = _
    simp [hpa, hra]
    ring
  have hqda : Q.derivative.eval a = 0 := by
    change ((C w - X) * R - C 2 * P).derivative.eval a = _
    simp [derivative_sub, derivative_mul, hpda, hra, hrda]
    ring
  have hqb : Q.eval b = 0 := by
    change ((C w - X) * R - C 2 * P).eval b = _
    simp [hpb, hrb]
    ring
  have hqdb : Q.derivative.eval b = 0 := by
    change ((C w - X) * R - C 2 * P).derivative.eval b = _
    simp [derivative_sub, derivative_mul, hpdb, hrb, hrdb]
    ring
  have hcoef : Q.coeff 4 = -R.coeff 3 := by
    dsimp only [Q]
    rw [sub_mul, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (hr.trans_lt (by decide)),
      coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by decide))]
    ring
  rw [eq_coeff_four_mul_doublePair hab hq hqa hqda hqb hqdb, hcoef]

/-- The second parameter replaces the jets of `(t + β) J(t)` by the
jets of `J(t)`, keeping the two lower contacts fixed. -/
theorem hasDerivAt_directHermite_shift (L : ℝ[X] →ₗ[ℝ] ℝ) (a b β Jₐ Jᵦ dJₐ dJᵦ : ℝ) :
    HasDerivAt
      (fun s ↦ L (directHermite a b ((a + s) * Jₐ) ((b + s) * Jᵦ)
        ((a + s) * dJₐ + Jₐ) ((b + s) * dJᵦ + Jᵦ)))
      (L (directHermite a b Jₐ Jᵦ dJₐ dJᵦ)) β := by
  have hvalue (x j : ℝ) : HasDerivAt (fun s : ℝ ↦ (x + s) * j) j β := by
    simpa using (((hasDerivAt_id β).const_add x).mul_const j)
  exact hasDerivAt_directHermite_image L a b (hvalue a Jₐ) (hvalue b Jᵦ)
    ((hvalue a dJₐ).add_const Jₐ) ((hvalue b dJᵦ).add_const Jᵦ)

/-- Multiplying the shift derivative by the shifted linear factor changes
the interpolant by a multiple of the two fixed double-root factors. -/
theorem directHermite_shift_identity {a b : ℝ} (hab : a ≠ b)
    (β Jₐ Jᵦ dJₐ dJᵦ : ℝ) :
    let P := directHermite a b ((a + β) * Jₐ) ((b + β) * Jᵦ)
      ((a + β) * dJₐ + Jₐ) ((b + β) * dJᵦ + Jᵦ)
    let R := directHermite a b Jₐ Jᵦ dJₐ dJᵦ
    (X + C β) * R - P = C (R.coeff 3) * ((X - C a) * (X - C b)) ^ 2 := by
  dsimp only
  let P := directHermite a b ((a + β) * Jₐ) ((b + β) * Jᵦ)
    ((a + β) * dJₐ + Jₐ) ((b + β) * dJᵦ + Jᵦ)
  let R := directHermite a b Jₐ Jᵦ dJₐ dJᵦ
  let Q := (X + C β) * R - P
  change Q = C (R.coeff 3) * ((X - C a) * (X - C b)) ^ 2
  have hp : P.natDegree ≤ 3 := directHermite_degree _ _ _ _ _ _
  have hr : R.natDegree ≤ 3 := directHermite_degree _ _ _ _ _ _
  have hl : (X + C β).natDegree ≤ 1 := (natDegree_X_add_C β).le
  have hq : Q.natDegree ≤ 4 := (natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le.trans (Nat.add_le_add hl hr)) (hp.trans (by decide)))
  obtain ⟨hpa, hpda, hpb, hpdb⟩ := directHermite_jets hab ((a + β) * Jₐ) ((b + β) * Jᵦ)
    ((a + β) * dJₐ + Jₐ) ((b + β) * dJᵦ + Jᵦ)
  obtain ⟨hra, hrda, hrb, hrdb⟩ := directHermite_jets hab Jₐ Jᵦ dJₐ dJᵦ
  have hqa : Q.eval a = 0 := by
    simp [Q, P, R, hpa, hra]
  have hqda : Q.derivative.eval a = 0 := by
    simp [Q, P, R, derivative_add, derivative_sub, derivative_mul, hpda, hra, hrda]
    ring
  have hqb : Q.eval b = 0 := by
    simp [Q, P, R, hpb, hrb]
  have hqdb : Q.derivative.eval b = 0 := by
    simp [Q, P, R, derivative_add, derivative_sub, derivative_mul, hpdb, hrb, hrdb]
    ring
  have hcoef : Q.coeff 4 = R.coeff 3 := by
    dsimp only [Q]
    rw [add_mul, coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (hr.trans_lt (by decide : 3 < 4)),
      coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by decide : 3 < 4)), mul_zero, add_zero, sub_zero]
  rw [eq_coeff_four_mul_doublePair hab hq hqa hqda hqb hqdb, hcoef]

/-- Evaluating the last-root identity at the moving root gives the exact
partial derivative of the gain, with no sign assumption on the jets. -/
theorem directHermite_last_root_gain {a b w : ℝ} (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b)
    (Jₐ Jᵦ dJₐ dJᵦ : ℝ) :
    let P := directHermite a b ((w - a)^2 * Jₐ) ((w - b)^2 * Jᵦ)
      ((w - a)^2 * dJₐ - 2 * (w - a) * Jₐ) ((w - b)^2 * dJᵦ - 2 * (w - b) * Jᵦ)
    let R := directHermite a b (2 * (w - a) * Jₐ) (2 * (w - b) * Jᵦ)
      (2 * (w - a) * dJₐ - 2 * Jₐ) (2 * (w - b) * dJᵦ - 2 * Jᵦ)
    (-R.coeff 3) = -(2 * P.eval w) / ((w - a) * (w - b)) ^ 2 := by
  dsimp only
  apply (eq_div_iff (pow_ne_zero _ (mul_ne_zero (sub_ne_zero.mpr hwa)
    (sub_ne_zero.mpr hwb)))).mpr
  have h := congrArg (eval w) (directHermite_last_root_identity hab w Jₐ Jᵦ dJₐ dJᵦ)
  simpa only [eval_sub, eval_mul, eval_C, eval_X, eval_pow, sub_self, zero_mul, zero_sub]
    using h.symm

/-- The negative outer root gives the other exact partial derivative
of the gain. -/
theorem directHermite_shift_gain {a b β : ℝ} (hab : a ≠ b) (hβa : -β ≠ a) (hβb : -β ≠ b)
    (Jₐ Jᵦ dJₐ dJᵦ : ℝ) :
    let P := directHermite a b ((a + β) * Jₐ) ((b + β) * Jᵦ)
      ((a + β) * dJₐ + Jₐ) ((b + β) * dJᵦ + Jᵦ)
    let R := directHermite a b Jₐ Jᵦ dJₐ dJᵦ
    (-R.coeff 3) = P.eval (-β) / ((-β - a) * (-β - b)) ^ 2 := by
  dsimp only
  apply (eq_div_iff (pow_ne_zero _ (mul_ne_zero (sub_ne_zero.mpr hβa)
    (sub_ne_zero.mpr hβb)))).mpr
  have h := congrArg (eval (-β)) (directHermite_shift_identity hab β Jₐ Jᵦ dJₐ dJᵦ)
  simp only [eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow, neg_add_cancel,
    zero_mul, zero_sub] at h
  linear_combination h

end SPR.N7
