import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The left endpoint of the regular transport interval

The connected interval of valid parameters is obtained by extending
closed subintervals to the left. A bounded increasing shift has an
actual right limit at that endpoint.
-/

namespace SPR.N7

open Set Filter

/-- The left endpoint of the interval of an open real region that
contains the initial value. -/
theorem exists_left_transport_endpoint {G : Set ℝ} (hG : IsOpen G)
    {b w₀ : ℝ} (h₀ : w₀ ∈ G) (hb : G ⊆ Ioi b) :
    ∃ w : ℝ, b ≤ w ∧ w < w₀ ∧ Ioc w w₀ ⊆ G ∧ w ∉ G := by
  let S := {x : ℝ | x ≤ w₀ ∧ Icc x w₀ ⊆ G}
  have hS : S.Nonempty := ⟨w₀, le_rfl, fun _ hx ↦ by
    rwa [le_antisymm hx.2 hx.1]⟩
  have hB : b ∈ lowerBounds S := fun x hx ↦ (hb (hx.2 ⟨le_rfl, hx.1⟩)).le
  have hBd : BddBelow S := ⟨b, hB⟩
  let w := sInf S
  have hw_lt : w < w₀ := by
    obtain ⟨ε, hp, hball⟩ := Metric.isOpen_iff.mp hG w₀ h₀
    have hx : w₀ - ε / 2 ∈ S := by
      refine ⟨by linarith, ?_⟩
      intro y hy
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hy.2)]
      linarith [hy.1]
    have hw := csInf_le hBd hx
    dsimp only [w]
    linarith
  have hI : Ioc w w₀ ⊆ G := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := exists_lt_of_csInf_lt hS hy.1
    exact hx.2 ⟨hxy.le, hy.2⟩
  refine ⟨w, le_csInf hS hB, hw_lt, hI, ?_⟩
  intro hw
  obtain ⟨ε, hp, hball⟩ := Metric.isOpen_iff.mp hG w hw
  have hx : w - ε / 2 ∈ S := by
    refine ⟨by linarith, ?_⟩
    intro y hy
    by_cases hyw : w < y
    · exact hI ⟨hyw, hy.2⟩
    · apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt hyw))]
      linarith [hy.1]
  have he := csInf_le hBd hx
  change w ≤ w - ε / 2 at he
  linarith

/-- An increasing real parameter bounded below on the transport interval
has a right limit, lying between the lower bound and its initial value. -/
theorem exists_monotone_transport_limit {w w₀ b : ℝ} (hw : w < w₀)
    {β : ℝ → ℝ} (hm : MonotoneOn β (Ioc w w₀)) (hb : ∀ x ∈ Ioc w w₀, b ≤ β x) :
    ∃ β₀ ∈ Icc b (β w₀), Tendsto β (nhdsWithin w (Ioi w)) (nhds β₀) := by
  let S := β '' Ioc w w₀
  have h₀ : β w₀ ∈ S := ⟨w₀, ⟨hw, le_rfl⟩, rfl⟩
  have hS : S.Nonempty := ⟨_, h₀⟩
  have hB : b ∈ lowerBounds S := by
    rintro _ ⟨x, hx, rfl⟩
    exact hb x hx
  have hBd : BddBelow S := ⟨b, hB⟩
  refine ⟨sInf S, ⟨le_csInf hS hB, csInf_le hBd h₀⟩, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro l hl
    filter_upwards [Ioo_mem_nhdsGT hw] with x hx
    exact hl.trans_le (csInf_le hBd ⟨x, ⟨hx.1, hx.2.le⟩, rfl⟩)
  · intro u hu
    obtain ⟨_, ⟨x, hx, rfl⟩, hxu⟩ := exists_lt_of_csInf_lt hS hu
    filter_upwards [Ioo_mem_nhdsGT hx.1] with y hy
    exact (hm ⟨hy.1, hy.2.le.trans hx.2⟩ hx hy.2.le).trans_lt hxu

end SPR.N7
