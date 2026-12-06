import SPR.N7.LastWordFlatHeadPriceReadout

/-!
# The same source fixes a common height in physical coordinates

Each pole and each endpoint is transported by the same positive reciprocal
map. The flat Cayley parameters specify the height without any choice of
new contacts.
-/

namespace SPR.N7

/-- The positive sheet parameter of the original pole in the flat chart. -/
noncomputable def lastWordFlatPole (T a : ℝ) : ℝ :=
  lastWordCayleyCoordinate 0 (lastWordFlatFrequency T a)

/-- The pair of original positive prices bounds the one common height
between the first and the last actual lower contact. -/
theorem lastWordFlat_physical_heights {T x y z s f : ℝ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hs₀ : 0 < s) (hf₀ : 0 < f)
    (hs : 0 < lastWordDD x y z (fun t ↦ (t - s) * (√((t - T) ^ 2 + 4) / t)))
    (hf : 0 < lastWordDD x y z (fun t ↦ (f - t) * (√((t - T) ^ 2 + 4) / t))) :
    let v := lastWordFlatFrequency T
    let u₁ := lastWordFlatPole T x
    let u₂ := lastWordFlatPole T y
    let u₃ := lastWordFlatPole T z
    let p := u₁ * u₂ * u₃
    let M := (v x + v y + v z + (p - p⁻¹)) / 2
    v s < M ∧ M < v f := by
  let v := lastWordFlatFrequency T
  let u₁ := lastWordFlatPole T x
  let u₂ := lastWordFlatPole T y
  let u₃ := lastWordFlatPole T z
  have hu₁ : 0 < u₁ := lastWordCayleyCoordinate_pos _ _
  have hxy' : v x < v y :=
    (lastWordFlatFrequency_strictMonoOn T) hx (hx.trans hxy) hxy
  have hyz' : v y < v z :=
    (lastWordFlatFrequency_strictMonoOn T) (hx.trans hxy) (hx.trans (hxy.trans hyz)) hyz
  have hu₁₂ : u₁ < u₂ := lastWordCayleyCoordinate_strictMono 0 hxy'
  have hu₂₃ : u₂ < u₃ := lastWordCayleyCoordinate_strictMono 0 hyz'
  have he (a : ℝ) : lastWordFlatPole T a - (lastWordFlatPole T a)⁻¹ = v a := by
    simpa only [lastWordCayleyFrequency, zero_add] using
      lastWordCayleyFrequency_coordinate 0 (v a)
  obtain ⟨hs', hf'⟩ := lastWordFlat_head_prices hx hxy hyz hs₀ hf₀ hs hf
  have h := lastWordFlat_two_heights (s := v s) (f := v f) hu₁ hu₁₂ hu₂₃
    (by simpa only [u₁, u₂, u₃, he] using hs')
    (by simpa only [u₁, u₂, u₃, he] using hf')
  simpa only [u₁, u₂, u₃, he] using h

end SPR.N7
