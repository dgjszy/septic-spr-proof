import SPR.N6.Preliminaries.HurwitzPhase
import SPR.Segment.Definitions

/-!
# Phase of a monic strictly Hurwitz polynomial at arbitrary order

The phase counts each complex root with its multiplicity. It starts
at zero, is strictly increasing, and has the exact limit (n\pi/2).
-/
namespace SPR.General.RadiusBound

noncomputable section

open Polynomial Filter Set
open scoped Topology

/-- Complex roots of the original real polynomial, counted with multiplicity. -/
def complexRoots (a : ℝ[X]) : Multiset ℂ :=
  (a.map (algebraMap ℝ ℂ)).roots

theorem complexRoots_card (a : ℝ[X]) : (complexRoots a).card = a.natDegree := by
  rw [complexRoots, ← (IsAlgClosed.splits _).natDegree_eq_card_roots]
  simp

theorem complexRoots_re_neg {a : ℝ[X]} (ha : IsHurwitz a)
    (z : complexRoots a) : (z : ℂ).re < 0 := by
  have hne : a.map (algebraMap ℝ ℂ) ≠ 0 := by
    intro h
    exact (ha 0 (by simp [h])).false
  exact ha z ((mem_roots hne).mp (Multiset.coe_mem (x := z)))

theorem complexRoots_conj (a : ℝ[X]) :
    (complexRoots a).map (starRingEnd ℂ) = complexRoots a := by
  have hmap : (a.map (algebraMap ℝ ℂ)).map (starRingEnd ℂ) =
      a.map (algebraMap ℝ ℂ) := by
    ext n
    simp
  unfold complexRoots
  rw [roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm, hmap]

/-- The continuous phase obtained by adding the arguments of the stable factors. -/
def rootPhase (a : ℝ[X]) (ω : ℝ) : ℝ := by
  classical
  exact ∑ z : complexRoots a, Real.arctan ((ω - (z : ℂ).im) / (-(z : ℂ).re))

/-- The corresponding positive magnitude. -/
def rootAmplitude (a : ℝ[X]) (ω : ℝ) : ℝ := by
  classical
  exact ∏ z : complexRoots a,
    (-(z : ℂ).re) / Real.cos (Real.arctan ((ω - (z : ℂ).im) / (-(z : ℂ).re)))

theorem rootPhase_zero (a : ℝ[X]) : rootPhase a 0 = 0 := by
  classical
  let f : ℂ → ℝ := fun z => Real.arctan ((0 - z.im) / (-z.re))
  have hc := congrArg (fun m : Multiset ℂ => (m.map f).sum) (complexRoots_conj a)
  have hf (z : ℂ) : f (starRingEnd ℂ z) = - f z := by
    simp [f, Real.arctan_neg, neg_div, div_neg]
  simp only [Multiset.map_map, Function.comp_apply, hf, Multiset.sum_map_neg] at hc
  have hp : rootPhase a 0 = ((complexRoots a).map f).sum := by
    rw [N6.sum_map_eq_sum_occurrences]
    rfl
  rw [hp]
  linarith

theorem rootPhase_continuous {a : ℝ[X]} (ha : IsHurwitz a) :
    Continuous (rootPhase a) := by
  classical
  unfold rootPhase
  apply continuous_finsetSum
  intro z _
  exact Real.continuous_arctan.comp
    ((continuous_id.sub continuous_const).div_const _)

theorem rootPhase_strictMono {a : ℝ[X]} (ha : IsHurwitz a)
    (hd : 0 < a.natDegree) : StrictMono (rootPhase a) := by
  classical
  intro x y hxy
  unfold rootPhase
  apply Finset.sum_lt_sum
  · intro z _
    exact (Real.arctan_strictMono (div_lt_div_of_pos_right
      (sub_lt_sub_right hxy _) (neg_pos.mpr (complexRoots_re_neg ha z)))).le
  · have hcard : Fintype.card (complexRoots a) = a.natDegree := by
      rw [Multiset.card_coe, complexRoots_card]
    haveI : Nonempty (complexRoots a) := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨z⟩ := ‹Nonempty (complexRoots a)›
    exact ⟨z, Finset.mem_univ z, Real.arctan_strictMono (div_lt_div_of_pos_right
      (sub_lt_sub_right hxy _) (neg_pos.mpr (complexRoots_re_neg ha z)))⟩

theorem rootPhase_tendsto {a : ℝ[X]} (ha : IsHurwitz a) :
    Tendsto (rootPhase a) atTop (𝓝 ((a.natDegree : ℝ) * Real.pi / 2)) := by
  classical
  have h (z : complexRoots a) :
      Tendsto (fun ω : ℝ => Real.arctan ((ω - (z : ℂ).im) / (-(z : ℂ).re)))
        atTop (𝓝 (Real.pi / 2)) := by
    apply Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp
    exact (tendsto_atTop_add_const_right atTop (-(z : ℂ).im) tendsto_id).atTop_div_const
      (neg_pos.mpr (complexRoots_re_neg ha z))
  have hs := tendsto_finsetSum Finset.univ (fun z _ => h z)
  change Tendsto (fun ω => ∑ z : complexRoots a,
    Real.arctan ((ω - (z : ℂ).im) / (-(z : ℂ).re))) atTop _
  simpa [Multiset.card_coe, complexRoots_card, nsmul_eq_mul, mul_div_assoc] using hs

theorem rootAmplitude_pos {a : ℝ[X]} (ha : IsHurwitz a) (ω : ℝ) :
    0 < rootAmplitude a ω := by
  classical
  apply Finset.prod_pos
  intro z _
  exact div_pos (neg_pos.mpr (complexRoots_re_neg ha z)) (Real.cos_arctan_pos _)

/-- Exact complex factorization on the finite imaginary axis. -/
theorem value_phase {a : ℝ[X]} (ha : IsHurwitz a) (hm : a.Monic) (ω : ℝ) :
    Segment.value a (Complex.I * (ω : ℂ)) = (rootAmplitude a ω : ℂ) *
      Complex.exp ((rootPhase a ω : ℂ) * Complex.I) := by
  classical
  rw [Segment.value, eval₂_eq_eval_map, (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic
    (hm.map (algebraMap ℝ ℂ)), N6.prod_map_eq_prod_occurrences]
  change (∏ z : complexRoots a, (Complex.I * (ω : ℂ) - (z : ℂ))) = _
  have hf (z : complexRoots a) : Complex.I * (ω : ℂ) - (z : ℂ) =
      (((-(z : ℂ).re) / Real.cos
        (Real.arctan ((ω - (z : ℂ).im) / (-(z : ℂ).re))) : ℝ) : ℂ) *
      Complex.exp ((Real.arctan ((ω - (z : ℂ).im) / (-(z : ℂ).re)) : ℂ) * Complex.I) := by
    rw [← N6.linear_factor_phase (neg_pos.mpr (complexRoots_re_neg ha z))]
    apply Complex.ext <;> simp <;> ring
  simp only [hf, Finset.prod_mul_distrib]
  congr 1
  · simp [rootAmplitude]
  · rw [← Complex.exp_sum]
    congr 1
    simp [rootPhase, Finset.sum_mul]

theorem re_value_phase {a : ℝ[X]} (ha : IsHurwitz a) (hm : a.Monic) (ω : ℝ) :
    (Segment.value a (Complex.I * (ω : ℂ))).re =
      rootAmplitude a ω * Real.cos (rootPhase a ω) := by
  rw [value_phase ha hm]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, zero_add, add_zero]

theorem im_value_phase {a : ℝ[X]} (ha : IsHurwitz a) (hm : a.Monic) (ω : ℝ) :
    (Segment.value a (Complex.I * (ω : ℂ))).im =
      rootAmplitude a ω * Real.sin (rootPhase a ω) := by
  rw [value_phase ha hm]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, zero_add, add_zero]

end
end SPR.General.RadiusBound
