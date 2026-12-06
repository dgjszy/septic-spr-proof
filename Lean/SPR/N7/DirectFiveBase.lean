import SPR.N7.DirectFiveCollision
import SPR.N7.DirectFiveVariation
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The physical interpolation family

The base uses the original two upper contacts and the same ordinary odd
width. The interpolant and the last-root collision are obtained
from this one family.
-/

namespace SPR.N7

open Polynomial

/-- The base ratio independent of the two moving outer roots. -/
noncomputable def fiveBase (V : ℝ[X]) (u v t : ℝ) : ℝ :=
  (t - u) ^ 2 * (t - v) ^ 2 / (t * V.eval t)

/-- The jets of the base at the two lower contacts. -/
noncomputable def directFiveBaseJets (V : ℝ[X]) (u v a b : ℝ) : DirectFiveJets where
  a := a
  b := b
  ja := fiveBase V u v a
  jb := fiveBase V u v b
  da := deriv (fiveBase V u v) a
  db := deriv (fiveBase V u v) b

private theorem hasDerivAt_fiveBase {V : ℝ[X]} {u v t : ℝ} (ht : t * V.eval t ≠ 0) :
    HasDerivAt (fiveBase V u v) (deriv (fiveBase V u v) t) t := by
  let N := (X - C u) ^ 2 * (X - C v) ^ 2
  let D := X * V
  have hD : D.eval t ≠ 0 := by simpa [D] using ht
  have he : fiveBase V u v = fun s ↦ N.eval s / D.eval s := by
    funext s
    simp [fiveBase, N, D]
  rw [he]
  exact ((N.hasDerivAt t).div (D.hasDerivAt t) hD).differentiableAt.hasDerivAt

private theorem deriv_shift_mul_fiveBase {V : ℝ[X]} {u v t : ℝ}
    (ht : t * V.eval t ≠ 0) (β : ℝ) :
    deriv (fun s ↦ (s + β) * fiveBase V u v s) t =
      (t + β) * deriv (fiveBase V u v) t + fiveBase V u v t := by
  have h := ((hasDerivAt_id t).add_const β).mul (hasDerivAt_fiveBase (u := u) (v := v) ht)
  change HasDerivAt (fun s ↦ (s + β) * fiveBase V u v s) _ t at h
  rw [h.deriv]
  simp [add_comm]

private theorem deriv_outer_mul_fiveBase {V : ℝ[X]} {u v t : ℝ}
    (ht : t * V.eval t ≠ 0) (w β : ℝ) :
    deriv (fun s ↦ (w - s) ^ 2 * ((s + β) * fiveBase V u v s)) t =
      (w - t) ^ 2 * ((t + β) * deriv (fiveBase V u v) t + fiveBase V u v t) -
        2 * (w - t) * ((t + β) * fiveBase V u v t) := by
  have hW := (((hasDerivAt_id t).const_sub w).pow 2)
  have hB := ((hasDerivAt_id t).add_const β).mul (hasDerivAt_fiveBase (u := u) (v := v) ht)
  have h := hW.mul hB
  change HasDerivAt (fun s ↦ (w - s) ^ 2 * ((s + β) * fiveBase V u v s)) _ t at h
  rw [h.deriv]
  norm_num only [Pi.mul_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- The family interpolates the quotient after putting in the last root
and negative outer root. -/
theorem directFiveBaseJets_curve_eq {V : ℝ[X]} {u v a b : ℝ}
    (ha : a * V.eval a ≠ 0) (hb : b * V.eval b ≠ 0) (w β : ℝ) :
    let F (t : ℝ) := (w - t) ^ 2 * ((t + β) * fiveBase V u v t)
    (directFiveBaseJets V u v a b).curve w β = directHermite a b (F a) (F b)
      (deriv F a) (deriv F b) := by
  dsimp only
  rw [deriv_outer_mul_fiveBase ha, deriv_outer_mul_fiveBase hb]
  rfl

/-- For this physical base the collision has strictly negative gain. -/
theorem directFiveBaseJets_collision {V : ℝ[X]} (hd : V.natDegree ≤ 3)
    (hV : ∀ i, 0 ≤ V.coeff i) {u v a b β : ℝ} (hu : 0 < u) (huv : u < v)
    (hva : v < a) (hab : a < b) (hβ : 0 ≤ β) (hVa : 0 < V.eval a) :
    (directFiveBaseJets V u v a b).gain b β < 0 := by
  have ha := hu.trans (huv.trans hva)
  let F (t : ℝ) := (t + β) * (t - u) ^ 2 * (t - v) ^ 2 / (t * V.eval t)
  have hF : F = fun s ↦ (s + β) * fiveBase V u v s := by
    funext s
    simp only [F, fiveBase, mul_div_assoc]
    ring
  have h := direct_five_collision_gain_neg hd hV hu huv hva hab hβ hVa
  change (-(directHermite a b ((b - a) ^ 2 * F a) 0
    ((b - a) ^ 2 * deriv F a - 2 * (b - a) * F a) 0).coeff 3) < 0 at h
  rw [hF, deriv_shift_mul_fiveBase (mul_pos ha hVa).ne'] at h
  simpa only [DirectFiveJets.gain, DirectFiveJets.curve, directFiveBaseJets,
    sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, zero_sub, neg_zero] using h

end SPR.N7
