import SPR.N7.EndpointCertificate.InfiniteSquareChartCover
import SPR.N7.EndpointCertificate.InfiniteSquareCertificateData
import SPR.N7.EndpointCertificate.InfinitePackedPrimitive
import SPR.N7.EndpointCertificate.PackedPowerSubstitution

/-!
# Exact shifted ordinary data on each infinite-amplitude chart

The signed coefficient identity is checked against the actual radial
map with its reflected first component. The removed radial factor is
strictly positive at each physical point.
-/

namespace SPR.N7.EndpointCertificate

open IntegralPowerCircuit

/-- The three actual radial circuits prior to reflection. -/
def infiniteAmplitudes (chart : Fin 3) :
    IntegralPowerCircuit × IntegralPowerCircuit × IntegralPowerCircuit :=
  let r := coordinate .first
  let s := coordinate .second
  let t := coordinate .third
  match chart with
  | 0 => (r, r * s, r * t)
  | 1 => (r * s, r, r * t)
  | 2 => (r * s, r * t, r)

/-- The exact three coordinates are shared with the maximum chart cover. -/
theorem infiniteAmplitudes_real (chart : Fin 3) (r s t : ℝ) :
    ((infiniteAmplitudes chart).1.realValue r s t,
     (infiniteAmplitudes chart).2.1.realValue r s t,
     (infiniteAmplitudes chart).2.2.realValue r s t) =
      infiniteChartPoint chart r s t := by
  fin_cases chart <;> simp [infiniteAmplitudes, infiniteChartPoint]

/-- The original primitive expression after its physical radial map. -/
def infiniteRawCircuit (chart : Fin 3) (i : Fin 8) : IntegralPowerCircuit :=
  let (X,Y,Z) := infiniteAmplitudes chart
  packedPowerSubstitute (constant 1 - X) Y Z (infinitePrimitive i).terms

/-- The representative chart expression multiplied by its initial radial power. -/
def infiniteShiftedCircuit (i : Fin 8) (p : PowerBasis) : IntegralPowerCircuit :=
  coordinate .first ^ infiniteChartRadialPower i * ofPowerBasis p

/-- The exact physical identity of a represented chart comparison. -/
def InfiniteChartRepresented (chart : Fin 3) (i : Fin 8) (p : PowerBasis) : Prop :=
  ∀ r s t : ℝ, let u := infiniteChartPoint chart r s t
    r ^ infiniteChartRadialPower i * p.eval r s t =
      (infinitePrimitive i).eval (1 - u.1) u.2.1 u.2.2

/-- Each fixed integral comparison verifies its original physical
chart meaning by one exact integer equality. -/
theorem infiniteChart_represented_of_packed {chart : Fin 3} {i : Fin 8} {p : PowerBasis}
    {B : ℤ} (hB : 0 < B) (hP : ∀ a ∈ p.terms, a.coeff.den = 1)
    (hb : (infiniteRawCircuit chart i).budget + (infiniteShiftedCircuit i p).budget < B)
    (hl : (infiniteRawCircuit chart i).degree.1 < 64 ∧
      (infiniteRawCircuit chart i).degree.2.1 < 64)
    (hr : (infiniteShiftedCircuit i p).degree.1 < 64 ∧
      (infiniteShiftedCircuit i p).degree.2.1 < 64)
    (he : (infiniteRawCircuit chart i).test id B (B ^ 64) (B ^ 4096) =
      (infiniteShiftedCircuit i p).test id B (B ^ 64) (B ^ 4096)) :
    InfiniteChartRepresented chart i p := by
  intro r s t
  have H := test_eq_of_base hB hb hl hr he r s t
  change (infiniteRawCircuit chart i).realValue r s t = (infiniteShiftedCircuit i p).realValue r s t at H
  have h := infiniteAmplitudes_real chart r s t
  have hX := congrArg Prod.fst h
  have hY := congrArg (fun x : CubePoint ↦ x.2.1) h
  have hZ := congrArg (fun x : CubePoint ↦ x.2.2) h
  simp only [Prod.fst, Prod.snd] at hX hY hZ
  simp only [infiniteRawCircuit, packedPowerSubstitute_real _ _ _ _ (infinitePacked_coeff_integral i),
    infiniteShiftedCircuit, realValue_mul, realValue_pow, realValue_coordinate_first,
    realValue_ofPowerBasis _ hP, realValue_sub, realValue_constant, Int.cast_one,
    hX, hY, hZ] at H
  exact H.symm

end SPR.N7.EndpointCertificate
