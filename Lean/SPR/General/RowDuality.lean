import SPR.General.CompactRows
import SPR.General.CompactHull

/-!
# Dual characterization of robust SPR on a box

Strict synthesis in the original polynomial space is equivalent to
strict positivity on the compactified rows. Failure therefore produces
a finite positive dependence of genuine rows, with both physical endpoints
retained and no restriction on the numerator coordinates.
-/

namespace SPR.General

open Polynomial Set

noncomputable section

/-- An actual box has an exact-degree strict numerator. -/
def Box.HasSPR {n : ℕ} (K : Box n) : Prop :=
  ∃ b : ℝ[X], b.natDegree = n ∧
    ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w

/-- A single row-space vector gives strictly positive compactified pairings. -/
def Box.StrictRows {n : ℕ} (K : Box n) : Prop :=
  ∃ b : RowSpace n, ∀ r ∈ K.compactRows, 0 < rowDot r b

/-- The row pairing viewed as a functional of the denominator row. -/
def rowFunctional {n : ℕ} (b : RowSpace n) : RowSpace n →ₗ[ℝ] ℝ where
  toFun r := rowDot r b
  map_add' r s := by
    simp only [rowDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c r := by
    simp only [rowDot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

@[simp] theorem rowFunctional_apply {n : ℕ} (b r : RowSpace n) :
    rowFunctional b r = rowDot r b := rfl

private theorem coeff_at_order {n : ℕ} {a : ℝ[X]} (ha : a.Monic)
    (hd : a.natDegree = n) : a.coeff n = 1 :=
  (congrArg a.coeff hd.symm).trans ha.leadingCoeff

private theorem rowDot_pos_at_actual_frequency {n : ℕ} {K : Box n} {a : ℝ[X]}
    (ha : K.Contains a) (b : RowSpace n)
    (h : ∀ r ∈ K.compactRows, 0 < rowDot r b) (w : ℝ) :
    0 < Segment.pairing a (numeratorPoly b) w := by
  have hp : 0 < (1 + w^2 : ℝ) := by positivity
  have hu : w^2/(1+w^2) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one hp).2 (by linarith)⟩
  have hr := h _ (K.compactRow_mem ha hu)
  rw [rowDot_at_frequency ha.2.1.le] at hr
  exact (div_pos_iff_of_pos_right (pow_pos hp n)).1 hr

/-- The compact row test gives one actual numerator with positive leading
and constant coefficients, also for degenerate boxes. -/
theorem Box.exists_numerator_of_strictRows {n : ℕ} {K : Box n}
    (hs : K.Stable) (h : K.StrictRows) :
    ∃ b : ℝ[X], b.natDegree = n ∧ 0 < b.coeff 0 ∧ 0 < b.coeff n ∧
      ∀ a : ℝ[X], K.Contains a → ∀ w : ℝ, 0 < ratioRe a b w := by
  obtain ⟨b, hb⟩ := h
  let a := monicPoly K.lower
  have ha : K.Contains a := K.contains_monicPoly _ (fun j ↦ ⟨le_rfl, K.ordered j⟩)
  have ha₀ : 0 < a.coeff 0 :=
    Hurwitz.hurwitz_coeff_pos (hs a ha) (by rw [ha.1.leadingCoeff]; norm_num) 0 (Nat.zero_le _)
  have hb₀ := hb _ (K.compactRow_mem ha (u := 0) ⟨le_rfl, zero_le_one⟩)
  rw [rowDot_compactRow_zero] at hb₀
  have hb₀' := pos_of_mul_pos_left hb₀ ha₀.le
  have hbn := hb _ (K.compactRow_mem ha (u := 1) ⟨zero_le_one, le_rfl⟩)
  rw [rowDot_compactRow_one ha.2.1.le, coeff_at_order ha.1 ha.2.1, mul_one] at hbn
  have hcoeff₀ : (numeratorPoly b).coeff 0 = b 0 := coeff_numeratorPoly b 0
  have hcoeffn : (numeratorPoly b).coeff n = b (Fin.last n) :=
    coeff_numeratorPoly b (Fin.last n)
  have hdeg := (natDegree_numeratorPoly_le b).antisymm
    (le_natDegree_of_ne_zero (by rw [hcoeffn]; exact hbn.ne'))
  refine ⟨numeratorPoly b, hdeg, hcoeff₀.symm ▸ hb₀', hcoeffn.symm ▸ hbn, ?_⟩
  intro p hp
  exact (Segment.frequencySPR_iff_pairing_pos (hs p hp)).2
    (rowDot_pos_at_actual_frequency hp b hb)

theorem finite_compactification_surj {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u < 1) :
    ∃ w : ℝ, w^2/(1+w^2) = u := by
  let w := Real.sqrt (u/(1-u))
  have hp := sub_pos.mpr hu₁
  have hw : w^2 = u/(1-u) := Real.sq_sqrt (div_nonneg hu₀ hp.le)
  refine ⟨w, ?_⟩
  apply (div_eq_iff (by positivity)).2
  rw [hw]
  field_simp [hp.ne']
  ring

/-- A strict exact-degree original SPR numerator is strictly positive on
the whole compactified row set, including the infinite-frequency row. -/
theorem Box.strictRows_of_hasSPR {n : ℕ} {K : Box n}
    (hs : K.Stable) (h : K.HasSPR) : K.StrictRows := by
  obtain ⟨b, hb, hpos⟩ := h
  let c : RowSpace n := fun j ↦ b.coeff j
  have hc : numeratorPoly c = b := numeratorPoly_eq_of_degree hb.le
  refine ⟨c, ?_⟩
  rintro _ ⟨⟨a,u⟩, ⟨ha,hu⟩, rfl⟩
  have hm := K.contains_monicPoly a (fun j ↦ ⟨ha.1 j,ha.2 j⟩)
  have hup : ∀ w : ℝ, 0 < ratioRe (monicPoly a) b w := hpos _ hm
  rcases lt_or_eq_of_le hu.2 with hu' | rfl
  · obtain ⟨w,rfl⟩ := finite_compactification_surj hu.1 hu'
    rw [rowDot_at_frequency hm.2.1.le, hc]
    have hh := (Segment.frequencySPR_iff_pairing_pos (hs _ hm)).1 hup w
    exact div_pos hh (by positivity)
  · rw [rowDot_compactRow_one hm.2.1.le, coeff_at_order hm.1 hm.2.1, mul_one]
    change 0 < b.coeff n
    have hn := weak_top_nonneg hm.1 hm.2.1 hb.le (fun w _ ↦ (hup w).le)
    have hbne : b ≠ 0 := by
      intro hz
      have hh := hup 0
      rw [hz] at hh
      simp [ratioRe] at hh
    exact hn.lt_of_ne (by rw [← hb, coeff_natDegree]; exact (leadingCoeff_ne_zero.mpr hbne).symm)

/-- The original SPR proposition on a stable box is equivalent to separation
of the origin from the compact convex hull of its rows. -/
theorem Box.hasSPR_iff_zero_notMem_hull {n : ℕ} {K : Box n} (hs : K.Stable) :
    K.HasSPR ↔ (0 : RowSpace n) ∉ convexHull ℝ K.compactRows := by
  classical
  constructor
  · intro h hz
    obtain ⟨b,hb⟩ := K.strictRows_of_hasSPR hs h
    have hconv : Convex ℝ ((rowFunctional b) ⁻¹' Ioi 0) :=
      (convex_Ioi (0 : ℝ)).linear_preimage (rowFunctional b)
    have hsub : K.compactRows ⊆ (rowFunctional b) ⁻¹' Ioi 0 := fun r hr ↦ hb r hr
    have hn := convexHull_min hsub hconv hz
    have hf : 0 < rowFunctional b 0 := hn
    simpa [rowDot] using hf
  · intro h
    obtain ⟨f,d,hd,hf⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ K.compactRows)
      (isCompact_convexHull_of_isCompact K.isCompact_compactRows).isClosed h
    let b : RowSpace n := fun i ↦ f (Pi.single i 1)
    have hrep (r : RowSpace n) : f r = rowDot r b := by
      have hr : r = ∑ i : Fin (n+1), r i • Pi.single i (1:ℝ) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      calc
        f r = f (∑ i : Fin (n+1), r i • Pi.single i (1:ℝ)) := congrArg f hr
        _ = rowDot r b := by simp [rowDot, b]
    have hb : K.StrictRows := ⟨b, fun r hr ↦ by
      rw [← hrep]
      exact (by simpa using hd : 0 < d).trans (hf r (subset_convexHull ℝ _ hr))⟩
    obtain ⟨q,hq,_,_,hpos⟩ := K.exists_numerator_of_strictRows hs hb
    exact ⟨q,hq,hpos⟩

/-- A failed stable box has a positive zero moment on finitely many actual
compactified rows. Each index retains its own denominator and frequency. -/
theorem Box.positive_dependence_of_failure {n : ℕ} {K : Box n} (hs : K.Stable)
    (h : ¬ K.HasSPR) :
    ∃ k : ℕ, k ≤ n+2 ∧
      ∃ (a : Fin k → ℝ[X]) (u : Fin k → ℝ) (w : Fin k → ℝ),
        (∀ i, K.Contains (a i) ∧ u i ∈ Icc (0:ℝ) 1 ∧ 0 < w i) ∧
        (∑ i, w i) = 1 ∧
        (∑ i, w i • compactRow (n := n) (a i) (u i)) = 0 := by
  have hz : (0 : RowSpace n) ∈ convexHull ℝ K.compactRows := by
    by_contra hzero
    exact h ((K.hasSPR_iff_zero_notMem_hull hs).2 hzero)
  obtain ⟨k,hk,r,w,hr,_,hw,hsum,hzero⟩ := convexHull_positive_fin hz
  have hk' : k ≤ n+2 := by simpa [RowSpace, Module.finrank_fintype_fun_eq_card] using hk
  have hrows (i : Fin k) : ∃ a : ℝ[X], ∃ u : ℝ, K.Contains a ∧
      u ∈ Icc (0:ℝ) 1 ∧ compactRow (n := n) a u = r i := by
    obtain ⟨⟨a,u⟩,⟨ha,hu⟩,he⟩ := hr i
    exact ⟨monicPoly a,u,K.contains_monicPoly a (fun j ↦ ⟨ha.1 j,ha.2 j⟩),hu,he⟩
  choose a u ha hu he using hrows
  exact ⟨k,hk',a,u,w,fun i ↦ ⟨ha i,hu i,hw i⟩,hsum,by simpa only [he] using hzero⟩

end

end SPR.General
