import SPR.N7.LastWordFlatPhysicalHeights
import SPR.N7.DirectPhysicalContactMap

/-!
# The flat reciprocal chart and the ordinary Cayley contact map agree

The physical origin determines one Cayley parameter. Moving the
other actual points by its linear fractional map recovers the
same poles and contacts as the reciprocal frequency calculation.
-/

namespace SPR.N7

/-- The flat coordinate reads the same physical point after Cayley transport. -/
theorem lastWordFlat_pole_readout {h q : ℝ} (hh : 0 < h) (hq : h < q) :
    let T := h⁻¹ - h
    lastWordFlatPole T (lastWordCayleyFrequency T q) = directFlatParameter h q := by
  let T := h⁻¹ - h
  let P := directFlatParameter h q
  let t := lastWordCayleyFrequency T q
  have hq₀ := hh.trans hq
  have hd : 0 < q - h := sub_pos.mpr hq
  have hn : 0 < 1 + h * q := by positivity
  have hP : 0 < P := (directFlatParameter_mem hh hq).1
  have ht : t = (q - h) * (1 + h * q) / (h * q) := by
    unfold t T lastWordCayleyFrequency
    field_simp [hh.ne', hq₀.ne']
    ring
  have hv : lastWordCayleyFrequency 0 P = lastWordFlatFrequency T t := by
    unfold lastWordCayleyFrequency lastWordFlatFrequency P directFlatParameter
    rw [zero_add, inv_div, ht]
    unfold T
    field_simp [hh.ne', hq₀.ne', hd.ne', hn.ne'] <;> ring
  apply (lastWordCayleyFrequency_strictMono 0).injOn (lastWordCayleyCoordinate_pos _ _) hP
  rw [lastWordCayleyFrequency_coordinate, hv]

end SPR.N7
