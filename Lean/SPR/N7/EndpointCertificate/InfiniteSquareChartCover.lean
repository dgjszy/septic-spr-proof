import SPR.N7.EndpointCertificate.BernsteinAffineStrict

/-!
# Covering the actual open amplitude cube by three maximum charts

The maximum of the three open coordinates is the radial parameter.
The other two coordinates become strictly positive ratios bounded
by one. Ties in the maximum belong to the same chart boundaries.
-/

namespace SPR.N7.EndpointCertificate

open Set

/-- In each chart one original coordinate is the maximum radius. -/
def infiniteChartPoint (chart : Fin 3) (r s t : ℝ) : CubePoint :=
  match chart with
  | 0 => (r, r * s, r * t)
  | 1 => (r * s, r, r * t)
  | 2 => (r * s, r * t, r)

/-- The three radial charts cover the complete physical open cube,
including all ties of maximum coordinates. -/
theorem infiniteChart_cover {x y z : ℝ}
    (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) (hz : z ∈ Ioo 0 1) :
    ∃ chart : Fin 3, ∃ r ∈ Ioo 0 1, ∃ s ∈ Ioc 0 1, ∃ t ∈ Ioc 0 1,
      infiniteChartPoint chart r s t = (x, y, z) := by
  rcases le_total y x with hxy | hyx
  · rcases le_total z x with hxz | hzx
    · refine ⟨0, x, hx, y / x, ⟨div_pos hy.1 hx.1, (div_le_one hx.1).mpr hxy⟩,
        z / x, ⟨div_pos hz.1 hx.1, (div_le_one hx.1).mpr hxz⟩, ?_⟩
      simp [infiniteChartPoint, mul_div_cancel₀ _ hx.1.ne']
    · refine ⟨2, z, hz, x / z, ⟨div_pos hx.1 hz.1, (div_le_one hz.1).mpr hzx⟩,
        y / z, ⟨div_pos hy.1 hz.1, (div_le_one hz.1).mpr (hxy.trans hzx)⟩, ?_⟩
      simp [infiniteChartPoint, mul_div_cancel₀ _ hz.1.ne']
  · rcases le_total z y with hyz | hzy
    · refine ⟨1, y, hy, x / y, ⟨div_pos hx.1 hy.1, (div_le_one hy.1).mpr hyx⟩,
        z / y, ⟨div_pos hz.1 hy.1, (div_le_one hy.1).mpr hyz⟩, ?_⟩
      simp [infiniteChartPoint, mul_div_cancel₀ _ hy.1.ne']
    · refine ⟨2, z, hz, x / z, ⟨div_pos hx.1 hz.1, (div_le_one hz.1).mpr (hyx.trans hzy)⟩,
        y / z, ⟨div_pos hy.1 hz.1, (div_le_one hz.1).mpr hzy⟩, ?_⟩
      simp [infiniteChartPoint, mul_div_cancel₀ _ hz.1.ne']

/-- The positive local ratios and the open radial parameter define
the relative faces which can contain a physical chart point. -/
def infiniteChartFaces (f : CubeFace) : Bool :=
  decide (f.1 = .interior ∧ f.2.1 ≠ .low ∧ f.2.2 ≠ .low)

/-- Every physical point lies on one of those precisely allowed faces. -/
theorem infiniteChartFaces_true {f : CubeFace} {r s t : ℝ}
    (hr : r ∈ Ioo 0 1) (hs : s ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1)
    (hf₁ : f.1.Matches r) (hf₂ : f.2.1.Matches s) (hf₃ : f.2.2.Matches t) :
    infiniteChartFaces f = true := by
  apply decide_eq_true_eq.mpr
  constructor
  · cases he : f.1
    · rw [he] at hf₁
      exact ((ne_of_gt hr.1) hf₁).elim
    · rfl
    · rw [he] at hf₁
      exact ((ne_of_lt hr.2) hf₁).elim
  constructor
  · intro hf
    rw [hf] at hf₂
    exact (ne_of_gt hs.1) hf₂
  · intro hf
    rw [hf] at hf₃
    exact (ne_of_gt ht.1) hf₃

end SPR.N7.EndpointCertificate
