import SPR.N7.EndpointCertificate.IntegerPowerReadouts

/-!
# Exact integral evaluation with three circuit coordinates

A static integer coefficient list can be composed with three
polynomial circuits before any collecting of like terms.
-/

namespace SPR.N7.EndpointCertificate

open IntegralPowerCircuit

/-- Substitute three integral circuit coordinates in the same ordinary list. -/
def packedPowerSubstitute (X Y Z : IntegralPowerCircuit) : List Term → IntegralPowerCircuit
  | [] => constant 0
  | a :: p => constant a.coeff.num * X ^ a.index.1 * Y ^ a.index.2.1 * Z ^ a.index.2.2 +
    packedPowerSubstitute X Y Z p

/-- The original ordinary polynomial has exactly the same real composition. -/
theorem packedPowerSubstitute_real (X Y Z : IntegralPowerCircuit) (p : List Term)
    (h : ∀ a ∈ p, a.coeff.den = 1) (x y z : ℝ) :
    (packedPowerSubstitute X Y Z p).realValue x y z =
      weighted (PowerBasis.power (X.realValue x y z) (Y.realValue x y z) (Z.realValue x y z)) p := by
  induction p with
  | nil => simp [packedPowerSubstitute, weighted, realValue_constant]
  | cons a p ih =>
    have hc : (a.coeff.num : ℝ) = (a.coeff : ℝ) := by
      exact_mod_cast Rat.coe_int_num_of_den_eq_one (h a List.mem_cons_self)
    simp only [packedPowerSubstitute, realValue_add, realValue_mul, realValue_pow,
      realValue_constant, hc, weighted_cons]
    rw [ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))]
    unfold PowerBasis.power
    ring

end SPR.N7.EndpointCertificate
