import SPR.N7.LastWordEvenMotionTransport

/-!
# The common pole distance product survives the actual reciprocal change

The signed cubic and quadratic pole values scale by the same three
reciprocal gap factors. This gives one positive common leading
constant at all three poles of the original lower spectrum.
-/

namespace SPR.N7

/-- Transport both real factors in the signed pole equation with the
same positivity of the conjugate distance and the same last contact. -/
theorem lastWord_physical_pole_product {m T h s a d e f q κ : ℝ}
    (hm : 0 < m) (hh : 0 < h) (hκ : 0 < κ)
    (hs : s < T) (ha : a < T) (hd : d < T) (he : e < T) (hf : f < T) (hq : q < T) :
    let P := lastWordLatePhysical m T
    let α := lastWordLatePhysicalCenter m T h
    let β := lastWordLatePhysicalRadius m T h
    let r := √κ * ((T - s) * (T - a) * (T - f)) /
      (√(T ^ 2 + 4 * h) * (T - d) * (T - e))
    (P q - P s) * (P q - P a) * (P f - P q) =
        (P q - P d) * (P q - P e) * √(κ * lastWordLateDistanceSq α β (P q)) →
    0 < r ∧ (q - s) * (q - a) * (f - q) = r * (q - d) * (q - e) * √(q ^ 2 + 4 * h) := by
  let P := lastWordLatePhysical m T
  let α := lastWordLatePhysicalCenter m T h
  let β := lastWordLatePhysicalRadius m T h
  let r := √κ * ((T - s) * (T - a) * (T - f)) /
    (√(T ^ 2 + 4 * h) * (T - d) * (T - e))
  change (P q - P s) * (P q - P a) * (P f - P q) =
      (P q - P d) * (P q - P e) * √(κ * lastWordLateDistanceSq α β (P q)) →
    0 < r ∧ (q - s) * (q - a) * (f - q) = r * (q - d) * (q - e) * √(q ^ 2 + 4 * h)
  intro hRead
  have hs' := sub_pos.mpr hs
  have ha' := sub_pos.mpr ha
  have hd' := sub_pos.mpr hd
  have he' := sub_pos.mpr he
  have hf' := sub_pos.mpr hf
  have hq' := sub_pos.mpr hq
  have hT : 0 < √(T ^ 2 + 4 * h) := Real.sqrt_pos.mpr (by positivity)
  have hR : 0 < r := by unfold r; positivity
  refine ⟨hR, ?_⟩
  have hSq : √(κ * lastWordLateDistanceSq α β (P q)) =
      √κ * ((m / √(T ^ 2 + 4 * h)) * √(q ^ 2 + 4 * h) / (T - q)) := by
    rw [Real.sqrt_mul hκ.le, lastWordLatePhysical_amplitude hm hh hq]
  have hsub {u v : ℝ} (hu : u < T) (hv : v < T) :
      P v - P u = m * (v - u) / ((T - v) * (T - u)) := lastWordLatePhysical_sub hu hv
  rw [hsub hs hq, hsub ha hq, hsub hq hf, hsub hd hq, hsub he hq, hSq] at hRead
  unfold r
  field_simp [hT.ne', hm.ne', hs'.ne', ha'.ne', hd'.ne', he'.ne', hf'.ne', hq'.ne'] at hRead ⊢
  linear_combination hRead

end SPR.N7
