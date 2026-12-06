import SPR.N7.SinglePoleSquareWidthMotion

/-!
# The real-square path starts at the actual terminal spectrum

The amplitude inverse gives the original real root. After
normalizing the last value, the matching pole values uniquely
identify the same early residual and the same ordinary width.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

/-- At fixed geometry and late residual the early quadratic
and the associated width are unique. -/
theorem SinglePoleMotionExit.spectrum_unique (E : SinglePoleMotionExit)
    {H I I' U U' : ℝ[X]} (hi : I.natDegree ≤ 2) (hi' : I'.natDegree ≤ 2)
    (hs : (1 - X) ^ 2 * H + singlePoleReference E.u E.v * U =
      singlePoleContactPair E.l E.m ^ 2 * I)
    (hs' : (1 - X) ^ 2 * H + singlePoleReference E.u E.v * U' =
      singlePoleContactPair E.l E.m ^ 2 * I') :
    I = I' ∧ U = U' := by
  let G := singlePoleContactPair E.l E.m
  let T := nodeProduct E.poles
  rw [← E.poles_product] at hs hs'
  have he (i : Fin 3) : I.eval (E.poles i) = I'.eval (E.poles i) := by
    have hdiff : T * (U - U') = G ^ 2 * (I - I') := by
      change T * (U - U') = G ^ 2 * (I - I')
      linear_combination hs - hs'
    have h := congrArg (eval (E.poles i)) hdiff
    have hzero : T.eval (E.poles i) = 0 := by
      unfold T
      rw [eval_nodeProduct]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    simp only [eval_mul, eval_pow, eval_sub, hzero, zero_mul] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
      (pow_ne_zero _ (E.pole_contact_pos i).ne'))
  have hidvd : T ∣ I - I' := nodeProduct_dvd E.poles_strictMono.injective fun i ↦ by
    rw [eval_sub, he i, sub_self]
  have hid : (I - I').natDegree < T.natDegree := by
    unfold T
    rw [nodeProduct_degree]
    exact ((natDegree_sub_le I I').trans (max_le hi hi')).trans_lt
      (by decide : 2 < Fintype.card (Fin 3))
  have hI : I = I' := sub_eq_zero.mp (eq_zero_of_dvd_of_natDegree_lt hidvd hid)
  refine ⟨hI, ?_⟩
  apply mul_left_cancel₀ (nodeProduct_monic E.poles).ne_zero
  change T * U = T * U'
  rw [hI] at hs
  linear_combination hs - hs'

/-- There is an initial amplitude strictly inside the unit interval
whose exact spectrum is just the original one divided by its
positive lower value at the late pole. -/
theorem SinglePoleMotionExit.square_start (E : SinglePoleMotionExit) {r : ℝ}
    (hr : r ∈ Set.Ioo 0 E.u) (h₂ : 0 < E.H.coeff 2)
    (hSquare : ∀ t, E.H.eval t = E.H.coeff 2 * (t - r) ^ 2) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∃ k : ℝ, 0 < k ∧
      E.squareLower x = C k * E.H ∧ E.squareEarly x = C k * E.I ∧
        E.squareWidth x = C k * E.U := by
  have hu := E.x_pos.trans E.x_u
  have huv := E.u_l.trans (E.l_m.trans E.m_v)
  let x := (E.v - E.u) * r / (E.u * (E.v - r))
  obtain ⟨hx₀, hx₁, hroot⟩ := singlePoleSquareRoot_inverse hu huv hr.1 hr.2
  change 0 < x at hx₀
  change x < 1 at hx₁
  change singlePoleSquareRoot E.u E.v x = r at hroot
  let k := (E.H.coeff 2 * (E.v - r) ^ 2)⁻¹
  have hv : 0 < E.v - r := sub_pos.mpr (hr.2.trans huv)
  have hk : 0 < k := inv_pos.mpr (mul_pos h₂ (sq_pos_of_pos hv))
  have hH : E.squareLower x = C k * E.H := by
    apply Polynomial.funext
    intro t
    rw [E.squareLower_eval, hroot, eval_mul, eval_C, hSquare]
    unfold k
    field_simp [h₂.ne', hv.ne']
  have hI' : (C k * E.I).natDegree ≤ 2 := (natDegree_C_mul_le _ _).trans E.I_degree
  have hs' : (1 - X) ^ 2 * (C k * E.H) +
      singlePoleReference E.u E.v * (C k * E.U) = singlePoleContactPair E.l E.m ^ 2 * (C k * E.I) := by
    linear_combination C k * E.spectrum
  obtain ⟨_, hI, _, hs⟩ := E.square_spectrum x
  rw [hH] at hs
  obtain ⟨hi, hw⟩ := E.spectrum_unique hI hI' hs hs'
  exact ⟨x, ⟨hx₀, hx₁⟩, k, hk, hH, hi, hw⟩

end SPR.N7
