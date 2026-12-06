import SPR.General.ParityCoprime
import SPR.N7.WeakReference

/-!
# Seventh-order scalar contact polynomial

The determinant of the two numerator axes sends the full space of
degree-at-most-seven numerators onto polynomials of degree at most six.
Its constant and degree-six coefficients represent the two physical
end rows whenever those endpoints are contacts.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- The scalar polynomial that pairs every test numerator with the
contact height of the same weak reference. -/
def contactDeterminant (b f : ℝ[X]) : ℝ[X] :=
  evenAxis b * oddAxis f - oddAxis b * evenAxis f

/-- The determinant on the complete numerator coefficient space has degree at most six. -/
theorem contactDeterminant_degree_le {b f : ℝ[X]} (hb : b.natDegree ≤ 7)
    (hf : f.natDegree ≤ 7) : (contactDeterminant b f).natDegree ≤ 6 := by
  apply (natDegree_sub_le _ _).trans
  exact max_le
    ((natDegree_mul_le ..).trans (add_le_add (evenAxis_degree_le hb) (oddAxis_degree_le hf)))
    ((natDegree_mul_le ..).trans (add_le_add (oddAxis_degree_le hb) (evenAxis_degree_le hf)))

/-- The constant coordinate represents a zero-frequency contact. -/
theorem contactDeterminant_coeff_zero (b f : ℝ[X]) :
    (contactDeterminant b f).coeff 0 = b.coeff 0 * f.coeff 1 - b.coeff 1 * f.coeff 0 := by
  simp [contactDeterminant, coeff_evenAxis, coeff_oddAxis]

/-- The highest coordinate represents an infinite-frequency contact. -/
theorem contactDeterminant_coeff_six {b f : ℝ[X]} (hb : b.natDegree ≤ 7)
    (hf : f.natDegree ≤ 7) :
    (contactDeterminant b f).coeff 6 = b.coeff 6 * f.coeff 7 - b.coeff 7 * f.coeff 6 := by
  rw [contactDeterminant, coeff_sub, show 6 = 3 + 3 by decide,
    coeff_mul_add_eq_of_natDegree_le (evenAxis_degree_le hb) (oddAxis_degree_le hf),
    coeff_mul_add_eq_of_natDegree_le (oddAxis_degree_le hb) (evenAxis_degree_le hf)]
  norm_num [coeff_evenAxis, coeff_oddAxis]

private theorem evenAxis_assemble (F G : ℝ[X]) : evenAxis (assemble F G) = F := by
  ext j
  rw [coeff_evenAxis, coeff_assemble_even, ← mul_assoc, ← mul_pow]
  norm_num

private theorem oddAxis_assemble (F G : ℝ[X]) : oddAxis (assemble F G) = G := by
  ext j
  rw [coeff_oddAxis, coeff_assemble_odd, ← mul_assoc, ← mul_pow]
  norm_num

private theorem assemble_degree_le {F G : ℝ[X]} (hF : F.natDegree ≤ 3)
    (hG : G.natDegree ≤ 3) : (assemble F G).natDegree ≤ 7 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  by_cases he : n % 2 = 0
  · have h : n = 2 * (n / 2) := by omega
    conv_lhs => rw [h]
    rw [coeff_assemble_even, coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < n / 2),
      mul_zero]
  · have h : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [h]
    rw [coeff_assemble_odd, coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < n / 2),
      mul_zero]

private theorem exists_bounded_determinant_solution {F G H : ℝ[X]}
    (hc : IsCoprime F G) (hF : F.natDegree = 3) (hG : G.natDegree ≤ 3)
    (hH : H.natDegree ≤ 6) :
    ∃ E O : ℝ[X], E.natDegree ≤ 3 ∧ O.natDegree ≤ 3 ∧ F * O - G * E = H := by
  obtain ⟨v, u, hbez⟩ := hc
  let r := -(u * H)
  let E := r % F
  let Q := r / F
  let O := v * H - G * Q
  have hr : E + F * Q = -(u * H) := EuclideanDomain.mod_add_div r F
  have hE : E.natDegree < 3 := by
    have hn := natDegree_mod_lt r (show F.natDegree ≠ 0 by omega)
    rwa [hF] at hn
  have heq : F * O = H + G * E := by
    calc
      F * O = (v * F + u * G) * H - G * (E + F * Q + u * H) + G * E := by
        dsimp [O]
        ring
      _ = H + G * E := by rw [hbez, hr, neg_add_cancel, mul_zero, sub_zero, one_mul]
  have hf₀ : F ≠ 0 := by
    intro hf
    rw [hf, natDegree_zero] at hF
    omega
  have hO : O.natDegree ≤ 3 := by
    by_cases ho : O = 0
    · simp [ho]
    · have hle : (H + G * E).natDegree ≤ 6 := by
        apply (natDegree_add_le _ _).trans
        exact max_le hH ((natDegree_mul_le ..).trans (by omega))
      rw [← heq, natDegree_mul hf₀ ho, hF] at hle
      omega
  exact ⟨E, O, hE.le, hO, sub_eq_iff_eq_add.mpr heq⟩

/-- The parity determinant realizes every scalar polynomial of degree at most
six by a numerator of degree at most seven. -/
theorem exists_contactDeterminant_eq {b H : ℝ[X]}
    (hc : IsCoprime (evenAxis b) (oddAxis b)) (hb : b.natDegree ≤ 7)
    (hb₆ : b.coeff 6 ≠ 0) (hH : H.natDegree ≤ 6) :
    ∃ f : ℝ[X], f.natDegree ≤ 7 ∧ contactDeterminant b f = H := by
  have hF : (evenAxis b).natDegree = 3 := by
    apply (evenAxis_degree_le hb).antisymm
    apply le_natDegree_of_ne_zero
    rw [coeff_evenAxis]
    norm_num [hb₆]
  obtain ⟨E, O, hE, hO, heq⟩ :=
    exists_bounded_determinant_solution hc hF (oddAxis_degree_le hb) hH
  exact ⟨assemble E O, assemble_degree_le hE hO, by
    rwa [contactDeterminant, evenAxis_assemble, oddAxis_assemble]⟩

private theorem weak_factor_six_one_pos {b d : ℝ[X]} {e : ℕ}
    (he : e ≤ 1) (hb : b = X ^ e * d) (hd : IsHurwitz d)
    (h₆ : 6 ≤ b.natDegree) (hpos : 0 < b.leadingCoeff) :
    0 < b.coeff 6 ∧ 0 < b.coeff 1 := by
  have hd₀ : d ≠ 0 := by
    intro h
    simp [hb, h] at hpos
  have hddeg : b.natDegree = e + d.natDegree := by
    rw [hb, natDegree_mul (pow_ne_zero _ X_ne_zero) hd₀, natDegree_X_pow]
  have hdpos : 0 < d.leadingCoeff := by
    simpa [hb, leadingCoeff_mul, leadingCoeff_pow] using hpos
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · rw [pow_zero, one_mul] at hb
    exact ⟨hb ▸ Hurwitz.hurwitz_coeff_pos hd hdpos 6 (hb ▸ h₆),
      hb ▸ Hurwitz.hurwitz_coeff_pos hd hdpos 1 (by omega)⟩
  · rw [hb, pow_one]
    change 0 < (X * d).coeff (5 + 1) ∧ 0 < (X * d).coeff (0 + 1)
    rw [coeff_X_mul, coeff_X_mul]
    exact ⟨Hurwitz.hurwitz_coeff_pos hd hdpos 5 (by omega),
      Hurwitz.hurwitz_coeff_pos hd hdpos 0 (Nat.zero_le _)⟩

/-- The actual weak reference has positive degree-six and degree-one coefficients. -/
theorem weakReference_coeff_six_one_pos {K : Box 7} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) :
    let b := numeratorPoly D.weak
    0 < b.coeff 6 ∧ 0 < b.coeff 1 := by
  obtain ⟨_, hdeg, hpos, _, _⟩ := weakReference_properties hs D
  obtain ⟨e, d, he, hb, hd⟩ := weakReference_factor hs hf D
  exact weak_factor_six_one_pos he hb hd (by omega) hpos

/-- For a failed stable box, the actual weak reference permits all
scalar contact tests of degree at most six. -/
theorem exists_weakReference_contactDeterminant_eq {K : Box 7} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate) {H : ℝ[X]} (hH : H.natDegree ≤ 6) :
    ∃ f : ℝ[X], f.natDegree ≤ 7 ∧ contactDeterminant (numeratorPoly D.weak) f = H := by
  obtain ⟨e, d, he, hb, hd⟩ := weakReference_factor hs hf D
  exact exists_contactDeterminant_eq (isCoprime_axes_of_hurwitz_factor he hb hd)
    (natDegree_numeratorPoly_le _) (weakReference_coeff_six_one_pos hs hf D).1.ne' hH

end

end SPR.N7
