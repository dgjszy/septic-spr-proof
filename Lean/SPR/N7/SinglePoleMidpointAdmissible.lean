import SPR.N7.SinglePoleMidpointFeasible
import SPR.N7.SinglePoleStrictResidual

/-!
# Reading a definite midpoint chart back into the compact family

The ordinary coefficients of an actual definite chart form
a simplex point. Its exact spectrum recovers compatibility
and both relative margins on the same fiber.
-/

namespace SPR.N7

open Polynomial

/-- A definite chart in the prescribed contact window and with the
two prescribed relative margins gives a feasible coefficient vector. -/
theorem MidpointFiber.mem_coeffs_of_definite_exit (F : MidpointFiber) (E : SinglePoleMotionExit)
    {z : ℝ} (hz : z ∈ Set.Icc F.xmin F.xmax)
    (hx : E.x = F.x) (hu : E.u = 1 / 2) (hv : E.v = F.v)
    (hg : ∀ t, singlePoleContactFamily F.τ F.v z t = (t - E.l) * (t - E.m))
    (h₂ : 0 < E.H.coeff 2) (hd : E.H.coeff 1 ^ 2 < 4 * E.H.coeff 2 * E.H.coeff 0)
    (hn : E.N.eval E.x ≤ F.charge * E.H.eval E.v)
    (htop : F.top * E.H.eval E.v ≤ E.U.coeff 3) :
    (z, fun j : Fin 4 ↦ E.U.coeff j.val) ∈ F.feasible := by
  let w (j : Fin 4) := E.U.coeff j.val
  let B := E.toBaseline (motionQuadratic_pos E.H_degree h₂ hd 0)
    (motionQuadratic_pos E.H_degree h₂ hd E.u)
  have hw : w ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun j ↦ E.U_nonneg j.val, ?_⟩
    rw [Fin.sum_univ_four]
    exact B.motionParameters.sum_width
  have hl := E.x_pos.trans (E.x_u.trans E.u_l)
  have hc : F.compatibility z w = 0 := by
    apply (F.toMidpointMotionContext.balance_iff_compatibility hl E.l_m
      (E.m_v.trans E.v_one) hg hw).mpr
    have h := B.motion_balance
    change B.motionParameters.balance E.u E.v = 0 at h
    rwa [← hu, ← hv]
  have hs := E.spectrum
  have hp := E.price
  rw [hu, hv] at hs
  simp only [hu, hv] at hp
  have hf₁ : F.x < 1 := by
    rw [← hx]
    exact E.x_u.trans (E.u_l.trans (E.l_m.trans (E.m_v.trans E.v_one)))
  obtain ⟨_, hfH, hfN⟩ := F.toMidpointMotionContext.actual_readings E.l_m
    (hv ▸ E.m_v) F.v_one hf₁ hg (fun j ↦ rfl) E.H_degree E.I_degree E.U_degree E.U_at_one hs hp
  refine ⟨⟨⟨⟨⟨hz, hw⟩, hc⟩, ?_⟩, ?_⟩, ?_⟩
  · intro t
    rw [hfH t]
    exact E.H_nonneg t
  · change F.testRead z w ≤ F.charge * F.lateRead z w F.v
    rw [hfN, hfH, ← hx, ← hv]
    exact hn
  · change F.top * F.lateRead z w F.v ≤ w 3
    rw [hfH, ← hv]
    exact htop

end SPR.N7
