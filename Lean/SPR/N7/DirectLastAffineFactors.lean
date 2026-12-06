import SPR.N7.DirectUnitWidthRecovery
import SPR.N7.DirectLastCayleyReadouts

/-!
# Exact affine-width factorization in the actual direct word

The missing cubic and quadratic coefficients leave two zero roots
in the Cayley lift. The last real factor lies between zero and the
physical origin parameter, including the constant-width case.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- The actual affine-width branch keeps all three reference factors
and a single residual root strictly before the physical starting point. -/
theorem DirectLastNormalizedChart.affine_factors {K : Box 7} {b : ℝ[X]}
    {Q : DirectLastSpectra K b} (N : DirectLastNormalizedChart Q) (hw₃ : N.width.coeff 3 = 0) :
    let A := N.center
    let x (i : Fin 7) := Q.x i / N.scale
    let u (i : Fin 3) := lastWordCayleyCoordinate A (Q.p i / N.scale)
    let h := lastWordCayleyCoordinate A 0
    N.amp = 1 ∧ ∃ r ∈ Set.Ico 0 h,
      lastWordCayleySextic A (x 0) (x 1) (x 4) (x 5) (x 6) 1 =
        C (-2) * ((X - C (u 0)) * (X - C (u 1)) * (X - C (u 2))) *
          (X ^ 2 * (X - C r)) := by
  let A := N.center
  let x (i : Fin 7) := Q.x i / N.scale
  let p (i : Fin 3) := Q.p i / N.scale
  let u (i : Fin 3) := lastWordCayleyCoordinate A (p i)
  let h := lastWordCayleyCoordinate A 0
  have hamp : N.amp = 1 := by
    apply (sq_eq_sq₀ N.amp_pos.le zero_le_one).mp
    simpa only [hw₃, add_zero, one_pow] using N.amp_eq
  have hh : 0 < h := lastWordCayleyCoordinate_pos _ _
  have hU (i : Fin 3) : 0 < u i := lastWordCayleyCoordinate_pos _ _
  let F := lastWordCayleySextic A (x 0) (x 1) (x 4) (x 5) (x 6) 1
  have hx : StrictMono x := fun _ _ hij ↦ div_lt_div_of_pos_right (Q.x_order hij) N.scale_pos
  have hp : StrictMono p := fun _ _ hij ↦ div_lt_div_of_pos_right (Q.p_order hij) N.scale_pos
  have hu : StrictMono u := (lastWordCayleyCoordinate_strictMono A).comp hp
  have hps : p 0 < x 0 := div_lt_div_of_pos_right Q.p_first N.scale_pos
  have hap : x 1 < p 1 := div_lt_div_of_pos_right Q.first_p N.scale_pos
  have hpd : p 1 < x 4 := div_lt_div_of_pos_right Q.p_second N.scale_pos
  have hep : x 5 < p 2 := div_lt_div_of_pos_right Q.second_p N.scale_pos
  have hpf : p 2 < x 6 := div_lt_div_of_pos_right Q.p_last N.scale_pos
  have has : x 0 < x 1 := hx (by decide)
  have hde : x 4 < x 5 := hx (by decide)
  have hS (t : ℝ) :
      ((t - x 0) * (t - x 1) * (t - x 6)) ^ 2 -
          ((t - x 4) * (t - x 5)) ^ 2 * ((t - A) ^ 2 + 4) =
        (p 0 - t) * (p 1 - t) * (p 2 - t) * N.width.eval t := by
    simpa only [hamp, one_pow, one_mul] using N.spectrum t
  have hzero (t : ℝ)
      (hP : 0 < -(t - x 0) * (t - x 1) * (t - x 6))
      (hD : 0 < (t - x 4) * (t - x 5))
      (hW : (p 0 - t) * (p 1 - t) * (p 2 - t) * N.width.eval t = 0) :
      F.eval (lastWordCayleyCoordinate A t) = 0 := by
    have he := hS t
    rw [hW] at he
    exact (lastWordCayleySextic_contact (k := 1) zero_lt_one hP hD
      (by simpa only [one_pow, one_mul] using sub_eq_zero.mp he)).1
  have hroot (i : Fin 3) : F.eval (u i) = 0 := by
    fin_cases i
    · change F.eval (u 0) = 0
      apply hzero (p 0)
      · exact mul_pos_of_neg_of_neg
          (mul_neg_of_pos_of_neg (neg_pos.mpr (sub_neg.mpr hps))
            (sub_neg.mpr (hps.trans has)))
          (sub_neg.mpr (hps.trans (hx (by decide : (0 : Fin 7) < 6))))
      · exact mul_pos_of_neg_of_neg
          (sub_neg.mpr (hps.trans (hx (by decide : (0 : Fin 7) < 4))))
          (sub_neg.mpr (hps.trans (hx (by decide : (0 : Fin 7) < 5))))
      · rw [sub_self, zero_mul, zero_mul, zero_mul]
    · change F.eval (u 1) = 0
      apply hzero (p 1)
      · exact mul_pos_of_neg_of_neg
          (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr (has.trans hap))) (sub_pos.mpr hap))
          (sub_neg.mpr (hpd.trans (hx (by decide : (4 : Fin 7) < 6))))
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr hpd) (sub_neg.mpr (hpd.trans hde))
      · rw [sub_self, mul_zero, zero_mul, zero_mul]
    · change F.eval (u 2) = 0
      apply hzero (p 2)
      · have h₁ := hap.trans (hp (by decide : (1 : Fin 3) < 2))
        exact mul_pos_of_neg_of_neg
          (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr (has.trans h₁))) (sub_pos.mpr h₁))
          (sub_neg.mpr hpf)
      · exact mul_pos (sub_pos.mpr (hde.trans hep)) (sub_pos.mpr hep)
      · rw [sub_self, mul_zero, zero_mul]
  obtain ⟨R, hRm, hRd, hF⟩ := lastWordCayleySextic_factor zero_lt_one hu.injective hroot
  have hF₀ : F.eval 0 = 0 := by
    norm_num [F, lastWordCayleySextic, lastWordCayleyFactor]
  change F = C (-(1 + 1 : ℝ)) * nodeProduct u * R at hF
  rw [hF, eval_mul, eval_mul, eval_C] at hF₀
  have hnom : (nodeProduct u).eval 0 ≠ 0 := by
    simp only [nodeProduct, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (hU i).ne
  have hR₀ : R.eval 0 = 0 :=
    (mul_eq_zero.mp hF₀).resolve_left (mul_ne_zero (by norm_num) hnom)
  obtain ⟨S, D, hR⟩ := lastWordCayley_cubic_deflate hRm hRd hR₀
  rw [hR, map_zero, sub_zero, nodeProduct, Fin.prod_univ_three] at hF
  have hF' : F = C (-2) * ((X - C (u 0)) * (X - C (u 1)) * (X - C (u 2))) *
      (X * lastWordCayleyQuadratic S D) := by
    norm_num only [Nat.cast_ofNat, one_add_one_eq_two] at hF ⊢
    exact hF
  have hcoord (i : Fin 3) : lastWordCayleyFrequency A (u i) = p i :=
    lastWordCayleyFrequency_coordinate _ _
  have hW := directUnit_recover_width (W := N.width) (hU 0) (hU 1) (hU 2) hF'
    (by
      intro t
      rw [hcoord 0, hcoord 1, hcoord 2]
      exact hS t)
  let M := 4 * u 0 * u 1 * u 2
  have hM : 0 < M := mul_pos (mul_pos (mul_pos (by norm_num) (hU 0)) (hU 1)) (hU 2)
  change N.width = C M * directUnitWidthShape A D S at hW
  have he := N.width_quadratic
  rw [hW, coeff_C_mul, (directUnitWidthShape_coeff A D S).1] at he
  have hD := (mul_eq_zero.mp he).resolve_left hM.ne'
  subst D
  have hS' := N.width_nonneg 1
  rw [hW, coeff_C_mul, (directUnitWidthShape_coeff A 0 S).2] at hS'
  have hs := nonneg_of_mul_nonneg_right hS' hM
  let r := -S
  have hr : 0 ≤ r := by unfold r; linarith only [hs]
  have h₀ := N.width_constant
  rw [hW, coeff_C_mul, coeff_zero_eq_eval_zero] at h₀
  have hpos := pos_of_mul_pos_right h₀ hM.le
  simp only [directUnitWidthShape, eval_add, eval_mul, eval_C, eval_X, eval_sub,
    eval_pow, zero_mul, zero_add] at hpos
  have hA : A = h⁻¹ - h := by
    have hf : lastWordCayleyFrequency A h = 0 := lastWordCayleyFrequency_coordinate _ _
    unfold lastWordCayleyFrequency at hf
    linarith only [hf]
  have hrh : r < h := by
    have he : (h - r) * (h⁻¹ + r) = 1 - r ^ 2 - r * A := by
      rw [hA]
      field_simp [hh.ne']
      ring
    have h : 0 < 1 - r ^ 2 - r * A := by unfold r; nlinarith only [hpos]
    rw [← he] at h
    exact sub_pos.mp (pos_of_mul_pos_left h (by positivity))
  refine ⟨hamp, r, ⟨hr, hrh⟩, ?_⟩
  change F = _
  rw [hF']
  simp only [lastWordCayleyQuadratic, map_zero, add_zero, r, map_neg, sub_neg_eq_add]
  ring

end SPR.N7
