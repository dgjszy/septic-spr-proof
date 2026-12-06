import SPR.N7.SinglePoleMidpointFeasible
import SPR.N7.SinglePoleStrictResidual

/-!
# An actual strict midpoint chart starts the compact minimization

Its coefficient vector and squared residuals are read at the
original contact ratio. Both relative constraints are exact at
this initial point.
-/

namespace SPR.N7

open Polynomial Finset

/-- The actual midpoint, including both strict ratios, belongs to
its own closed compact family. -/
theorem SinglePoleMotionExit.exists_midpoint_fiber (E : SinglePoleMotionExit)
    (he : E.u = 1 / 2) (h₂ : 0 < E.H.coeff 2)
    (hdisc : E.H.coeff 1 ^ 2 < 4 * E.H.coeff 2 * E.H.coeff 0) :
    ∃ F : MidpointFiber, F.feasible.Nonempty := by
  have hp (t : ℝ) := motionQuadratic_pos E.H_degree h₂ hdisc t
  let B := E.toBaseline (hp 0) (hp E.u)
  obtain ⟨_, hk₀, hk₁⟩ := B.contact_ratio_order
  have hu₀ : 0 < E.u := E.x_pos.trans E.x_u
  obtain ⟨hτ₀, hτ, hx, hg⟩ :=
    singlePole_conjugate_fiber hu₀ E.u_l E.l_m E.m_v E.v_one hk₀ hk₁
  let τ := singlePoleConjugate E.l E.m E.v
  let q := singlePoleContactRatio E.l E.m E.v
  let q₀ := (E.v - 1 / 2) * (1 / 2 - τ) / (1 - 1 / 2)
  let c := E.N.eval E.x / E.H.eval E.v
  let a := E.U.coeff 3 / E.H.eval E.v
  let t := (E.l + E.m) / 2
  have hlt : E.l < t := by unfold t; linarith only [E.l_m]
  have htm : t < E.m := by unfold t; linarith only [E.l_m]
  have htn : singlePoleContactFamily τ E.v q t < 0 := by
    rw [hg t]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (sub_neg.mpr htm)
  let F : MidpointFiber :=
    { τ := τ, v := E.v, x := E.x, xmin := q₀, xmax := q, charge := c, top := a
      x_pos := E.x_pos
      x_half := he ▸ E.x_u
      v_one := E.v_one
      τ_half := he ▸ hτ
      contact_interior := ⟨t, he ▸ E.u_l.trans hlt, htm.trans E.m_v, htn⟩
      lower_endpoint := rfl
      charge_neg := div_neg_of_neg_of_pos E.negative (hp E.v)
      top_pos := div_pos E.U_top_pos (hp E.v) }
  let w (j : Fin 4) := E.U.coeff j.val
  have hw : w ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun j ↦ E.U_nonneg j.val, ?_⟩
    rw [Fin.sum_univ_four]
    exact B.motionParameters.sum_width
  have hgeom (t : ℝ) : singlePoleContactFamily F.τ F.v q t = (t - E.l) * (t - E.m) :=
    hg t
  have hcomp : F.compatibility q w = 0 := by
    apply (F.toMidpointMotionContext.balance_iff_compatibility (hu₀.trans E.u_l) E.l_m
      (E.m_v.trans E.v_one) hgeom hw).mpr
    have hB := B.motion_balance
    change B.motionParameters.balance E.u E.v = 0 at hB
    rw [he] at hB
    exact hB
  have hspec := E.spectrum
  have hprice := E.price
  rw [he] at hspec
  simp only [he] at hprice
  have hx₁ : E.x < 1 :=
    E.x_u.trans (E.u_l.trans (E.l_m.trans (E.m_v.trans E.v_one)))
  obtain ⟨_, hH, hN⟩ := F.toMidpointMotionContext.actual_readings E.l_m E.m_v E.v_one
    hx₁ hgeom (fun _ ↦ rfl) E.H_degree E.I_degree E.U_degree E.U_at_one hspec hprice
  refine ⟨F, (q, w), ⟨⟨⟨⟨⟨?_, hw⟩, hcomp⟩, ?_⟩, ?_⟩, ?_⟩⟩
  · change q₀ ≤ q ∧ q ≤ q
    exact ⟨by simpa only [he] using hx.le, le_rfl⟩
  · intro t
    rw [hH t]
    exact E.H_nonneg t
  · change F.testRead q w ≤ c * F.lateRead q w E.v
    rw [hN, hH]
    unfold c
    rw [div_mul_cancel₀ _ (hp E.v).ne']
  · change a * F.lateRead q w E.v ≤ E.U.coeff 3
    rw [hH]
    unfold a
    rw [div_mul_cancel₀ _ (hp E.v).ne']

end SPR.N7
