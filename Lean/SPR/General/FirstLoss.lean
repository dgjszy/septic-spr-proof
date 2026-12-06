import SPR.General.RowDuality

/-!
# First loss along a continuous compact row family

Strict feasibility is open. Weak feasibility with a unit coefficient
vector is closed because the unit sphere is compact. At the first
failure the same row family therefore admits a nonzero weak vector.
-/

namespace SPR.General

open Set Metric

noncomputable section

variable {Y : Type*} [TopologicalSpace Y] {n : ℕ}

/-- Strict feasibility at a parameter value. -/
def strictAt (row : ℝ × Y → RowSpace n) (D : Set Y) (t : ℝ) : Prop :=
  ∃ b : RowSpace n, ∀ y ∈ D, 0 < rowDot (row (t,y)) b

/-- Weak feasibility is normalized on the compact unit sphere. -/
def weakAt (row : ℝ × Y → RowSpace n) (D : Set Y) (t : ℝ) : Prop :=
  ∃ b : RowSpace n, ‖b‖ = 1 ∧ ∀ y ∈ D, 0 ≤ rowDot (row (t,y)) b

theorem continuous_rowDot (n : ℕ) :
    Continuous (fun p : RowSpace n × RowSpace n ↦ rowDot p.1 p.2) := by
  unfold rowDot
  exact continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)

private theorem isOpen_strictAt {row : ℝ × Y → RowSpace n} (hrow : Continuous row)
    {D : Set Y} (hD : IsCompact D) : IsOpen {t | strictAt row D t} := by
  have h (b : RowSpace n) :
      IsOpen {t | ∀ y ∈ D, 0 < rowDot (row (t,y)) b} := by
    refine isOpen_universal_compact hD (p := fun x : ℝ × Y ↦ 0 < rowDot (row x) b) ?_
    exact isOpen_lt continuous_const ((continuous_rowDot n).comp
      (hrow.prodMk continuous_const))
  have he : {t | strictAt row D t} = ⋃ b : RowSpace n, {t | ∀ y ∈ D,
      0 < rowDot (row (t,y)) b} := by
    ext t
    simp [strictAt]
  rw [he]
  exact isOpen_iUnion h

private theorem norm_mem_unitSphere (b : RowSpace n) :
    b ∈ sphere (0 : RowSpace n) 1 ↔ ‖b‖ = 1 := by
  simp [mem_sphere, dist_zero_right]

private theorem isClosed_weakAt {row : ℝ × Y → RowSpace n} (hrow : Continuous row)
    (D : Set Y) : IsClosed {t | weakAt row D t} := by
  let U := sphere (0 : RowSpace n) 1
  letI : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let S : Set (ℝ × U) := {p | ∀ y ∈ D, 0 ≤ rowDot (row (p.1,y)) p.2.val}
  have hS : IsClosed S := by
    have he : S = ⋂ y : D, {p : ℝ × U | 0 ≤ rowDot (row (p.1,y.val)) p.2.val} := by
      ext p
      simp [S]
    rw [he]
    refine isClosed_iInter fun y ↦ isClosed_le continuous_const ?_
    exact (continuous_rowDot n).comp ((hrow.comp
      (continuous_fst.prodMk (continuous_const (y := y.val)))).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have him : Prod.fst '' S = {t | weakAt row D t} := by
    ext t
    constructor
    · rintro ⟨⟨_, b⟩, hb, rfl⟩
      exact ⟨b.val, (norm_mem_unitSphere b.val).1 b.property, hb⟩
    · rintro ⟨b, hbn, hb⟩
      exact ⟨(t, ⟨b, (norm_mem_unitSphere b).2 hbn⟩), hb, rfl⟩
  rw [← him]
  exact isClosedMap_fst_of_compactSpace S hS

private theorem weakAt_of_strictAt {row : ℝ × Y → RowSpace n} {D : Set Y}
    (hD : D.Nonempty) {t : ℝ} (h : strictAt row D t) : weakAt row D t := by
  obtain ⟨b,hb⟩ := h
  have hz : b ≠ 0 := by
    intro he
    obtain ⟨y,hy⟩ := hD
    have hn := hb y hy
    simp [he,rowDot] at hn
  have hp : 0 < ‖b‖ := norm_pos_iff.mpr hz
  refine ⟨‖b‖⁻¹ • b, ?_, fun y hy ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  · have he : rowDot (row (t,y)) (‖b‖⁻¹ • b) =
        ‖b‖⁻¹ * rowDot (row (t,y)) b := by
      simp only [rowDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [he]
    exact mul_nonneg (inv_nonneg.mpr hp.le) (hb y hy).le

/-- If a continuous compact row family succeeds at zero and fails at one,
the first failing parameter is positive and has a unit common weak vector. -/
theorem exists_first_loss {row : ℝ × Y → RowSpace n} (hrow : Continuous row)
    {D : Set Y} (hD : IsCompact D) (hDne : D.Nonempty)
    (h₀ : strictAt row D 0) (h₁ : ¬ strictAt row D 1) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ¬ strictAt row D t ∧ weakAt row D t ∧
      ∀ r ∈ Ico 0 t, strictAt row D r := by
  let F : Set ℝ := Icc 0 1 ∩ {r | strictAt row D r}ᶜ
  have hF : IsCompact F := isCompact_Icc.inter_right (isOpen_strictAt hrow hD).isClosed_compl
  have hFne : F.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, h₁⟩
  obtain ⟨t, ht, hmin⟩ := hF.exists_isMinOn hFne continuous_id.continuousOn
  have htpos : 0 < t := by
    have hn : t ≠ 0 := fun h ↦ ht.2 (h.symm ▸ h₀)
    exact ht.1.1.lt_of_ne hn.symm
  have hbefore (r : ℝ) (hr : r ∈ Ico 0 t) : strictAt row D r := by
    by_contra hf
    have hrF : r ∈ F := ⟨⟨hr.1, hr.2.le.trans ht.1.2⟩,hf⟩
    exact hr.2.not_ge (hmin hrF)
  refine ⟨t,⟨htpos,ht.1.2⟩,ht.2,?_,hbefore⟩
  have hw : Ioo 0 t ⊆ {r | weakAt row D r} :=
    fun r hr ↦ weakAt_of_strictAt hDne (hbefore r ⟨hr.1.le,hr.2⟩)
  have hcl : t ∈ closure (Ioo 0 t) := by
    rw [closure_Ioo htpos.ne]
    exact ⟨htpos.le,le_rfl⟩
  exact (isClosed_weakAt hrow D).closure_subset (closure_mono hw hcl)

end

end SPR.General
