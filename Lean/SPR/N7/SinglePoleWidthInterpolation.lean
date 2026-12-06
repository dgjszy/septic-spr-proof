import SPR.N7.SinglePoleExitClassification
import SPR.N7.SinglePoleSquareWidthTerminal

/-!
# The ordinary width in the three reference-pole basis

The two quadratic residuals share the same three signed
coefficients up to the exact contact factors. The difference of
the squared factors makes each term divisible by the cubic
reference. The resulting cubic is the actual ordinary width.
-/

namespace SPR.N7

open Polynomial SPR.General.RadiusBound

/-- Exact Lagrange interpolation of a quadratic at three distinct poles. -/
theorem threePole_interpolation {p : Fin 3 → ℝ} (hp : Function.Injective p)
    {H : ℝ[X]} (hH : H.natDegree ≤ 2) :
    H = ∑ i, C (H.eval (p i) / (nodeOmit p i).eval (p i)) * nodeOmit p i := by
  classical
  let R := ∑ i, C (H.eval (p i) / (nodeOmit p i).eval (p i)) * nodeOmit p i
  have hR : R.natDegree ≤ 2 := by
    unfold R
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_C_mul_le _ _).trans
    rw [nodeOmit, natDegree_prod_of_monic (s := Finset.univ.erase i)
      (f := fun j ↦ X - C (p j)) (fun j _ ↦ monic_X_sub_C (p j)),
      Finset.sum_congr rfl (fun j _ ↦ natDegree_X_sub_C (p j)), Finset.sum_const,
      smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    decide
  have hval (i : Fin 3) : R.eval (p i) = H.eval (p i) := by
    unfold R
    rw [eval_finsetSum, Finset.sum_eq_single i]
    · simp only [eval_mul, eval_C]
      exact div_mul_cancel₀ _ (nodeOmit_eval_ne_zero hp i)
    · intro j _ hij
      simp only [eval_mul, eval_C, eval_nodeOmit_other hij, mul_zero]
    · simp
  have hdiv : nodeProduct p ∣ H - R :=
    nodeProduct_dvd hp (fun i ↦ by rw [eval_sub, hval, sub_self])
  apply sub_eq_zero.mp
  apply eq_zero_of_dvd_of_natDegree_lt hdiv
  have h := (natDegree_sub_le H R).trans (max_le hH hR)
  rw [nodeProduct_degree]
  exact h.trans_lt (by decide : 2 < Fintype.card (Fin 3))

/-- The exact factorization at an arbitrary reference pole in the
single-pole chart. -/
theorem singlePole_conjugateFactor {l m t : ℝ} (ht : t < 1) :
    let G := singlePoleContactPair l m
    let k := G.eval t / (1 - t)
    G - C k * (1 - X) = (X - C t) * (X - C (singlePoleConjugate l m t)) := by
  let G := singlePoleContactPair l m
  let k := G.eval t / (1 - t)
  let p := singlePoleConjugate l m t
  have hk : k = ((t - l) * (t - m)) / (1 - t) := by
    simp [k, G, singlePoleContactPair]
  have hd := (sub_pos.mpr ht).ne'
  have hsum : t + p = l + m - k := by
    rw [hk]
    unfold p singlePoleConjugate
    field_simp [hd]
    ring
  have hprod : t * p = l * m - k := by
    rw [hk]
    unfold p singlePoleConjugate
    field_simp [hd]
    ring
  change G - C k * (1 - X) = (X - C t) * (X - C p)
  have hR : (X - C t) * (X - C p) = X ^ 2 - C (t + p) * X + C (t * p) := by
    rw [map_add, map_mul]
    ring
  rw [hR, hsum, hprod]
  unfold G singlePoleContactPair
  simp only [map_add, map_sub, map_mul]
  ring

/-- For two quadratic residuals with their matching three pole
values, the same three signed terms construct a compatible ordinary width. -/
theorem singlePole_construct_width {p : Fin 3 → ℝ} {l m : ℝ} {H I : ℝ[X]}
    (hp : Function.Injective p) (hpm : ∀ i, p i < 1)
    (hG : ∀ i, (singlePoleContactPair l m).eval (p i) ≠ 0)
    (hH : H.natDegree ≤ 2) (hI : I.natDegree ≤ 2)
    (hspec : ∀ i, (1 - p i) ^ 2 * H.eval (p i) =
      (singlePoleContactPair l m).eval (p i) ^ 2 * I.eval (p i)) :
    let G := singlePoleContactPair l m
    let c (i : Fin 3) := G.eval (p i) * I.eval (p i) / (nodeOmit p i).eval (p i)
    let U := ∑ i, C (c i) * (X - C (singlePoleConjugate l m (p i))) *
      (C ((G.eval (p i))⁻¹) * G + C ((1 - p i)⁻¹) * (1 - X))
    (1 - X) ^ 2 * H + nodeProduct p * U = G ^ 2 * I := by
  classical
  let G := singlePoleContactPair l m
  let T := nodeProduct p
  let g (i : Fin 3) := G.eval (p i)
  let d (i : Fin 3) := 1 - p i
  let B (i : Fin 3) := nodeOmit p i
  let c (i : Fin 3) := g i * I.eval (p i) / (B i).eval (p i)
  let Q (i : Fin 3) := X - C (singlePoleConjugate l m (p i))
  let J (i : Fin 3) := C ((g i)⁻¹) * G + C ((d i)⁻¹) * (1 - X)
  have hB (i : Fin 3) : (B i).eval (p i) ≠ 0 := nodeOmit_eval_ne_zero hp i
  have hg (i : Fin 3) : g i ≠ 0 := hG i
  have hd (i : Fin 3) : d i ≠ 0 := (sub_pos.mpr (hpm i)).ne'
  have hIf : I = ∑ i, C (c i / g i) * B i := by
    have h := threePole_interpolation hp hI
    conv_lhs => rw [h]
    apply Finset.sum_congr rfl
    intro i _
    have h' : I.eval (p i) / (B i).eval (p i) = c i / g i := by
      unfold c
      field_simp [hg i, hB i]
    rw [h']
  have hHf : H = ∑ i, C (c i * g i / d i ^ 2) * B i := by
    have h := threePole_interpolation hp hH
    conv_lhs => rw [h]
    apply Finset.sum_congr rfl
    intro i _
    have h' : H.eval (p i) / (B i).eval (p i) = c i * g i / d i ^ 2 := by
      unfold c
      field_simp [hB i, hd i]
      nlinarith only [hspec i]
    rw [h']
  have hf (i : Fin 3) : (G - C (g i / d i) * (1 - X)) = (X - C (p i)) * Q i :=
    singlePole_conjugateFactor (hpm i)
  have hfactor (i : Fin 3) :
      G ^ 2 * C (c i / g i) - (1 - X) ^ 2 * C (c i * g i / d i ^ 2) =
        C (c i) * ((G - C (g i / d i) * (1 - X)) * J i) := by
    have h₀ : C (c i / g i) = C (c i) * C ((g i)⁻¹) := by rw [← map_mul, div_eq_mul_inv]
    have h₁ : C (c i * g i / d i ^ 2) = C (c i) * (C (g i / d i) * C ((d i)⁻¹)) := by
      rw [← map_mul, ← map_mul]
      congr 1
      simp only [div_eq_mul_inv, inv_pow]
      ring
    have h₂ : C (g i / d i) * C ((g i)⁻¹) = C ((d i)⁻¹) := by
      rw [← map_mul]
      congr 1
      field_simp [hg i, hd i]
    rw [h₀, h₁]
    unfold J
    linear_combination (C (c i) * G * (1 - X)) * h₂
  let U := ∑ i, C (c i) * Q i * J i
  have he : G ^ 2 * I - (1 - X) ^ 2 * H = T * U := by
    calc
      _ = ∑ i, (G ^ 2 * C (c i / g i) - (1 - X) ^ 2 * C (c i * g i / d i ^ 2)) * B i := by
        rw [hIf, hHf, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        unfold U
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hfactor, hf]
        calc
          _ = C (c i) * Q i * J i * ((X - C (p i)) * B i) := by ring
          _ = _ := by
            rw [show (X - C (p i)) * B i = T from nodeOmit_factor p i]
            ring
  change (1 - X) ^ 2 * H + T * U = G ^ 2 * I
  linear_combination -he

/-- The cubic width attached to the three simultaneous spectral
readings, as one ordinary polynomial. -/
theorem singlePole_width_pole_decomposition {p : Fin 3 → ℝ} {l m : ℝ} {H I U : ℝ[X]}
    (hp : Function.Injective p) (hpm : ∀ i, p i < 1)
    (hG : ∀ i, (singlePoleContactPair l m).eval (p i) ≠ 0)
    (hH : H.natDegree ≤ 2) (hI : I.natDegree ≤ 2)
    (hS : (1 - X) ^ 2 * H + nodeProduct p * U = singlePoleContactPair l m ^ 2 * I) :
    let G := singlePoleContactPair l m
    let c (i : Fin 3) := G.eval (p i) * I.eval (p i) / (nodeOmit p i).eval (p i)
    U = ∑ i, C (c i) * (X - C (singlePoleConjugate l m (p i))) *
      (C ((G.eval (p i))⁻¹) * G + C ((1 - p i)⁻¹) * (1 - X)) := by

  let G := singlePoleContactPair l m
  let T := nodeProduct p
  let c (i : Fin 3) := G.eval (p i) * I.eval (p i) / (nodeOmit p i).eval (p i)
  let V := ∑ i, C (c i) * (X - C (singlePoleConjugate l m (p i))) *
      (C ((G.eval (p i))⁻¹) * G + C ((1 - p i)⁻¹) * (1 - X))
  have hspec (i : Fin 3) : (1 - p i) ^ 2 * H.eval (p i) =
      (G.eval (p i)) ^ 2 * I.eval (p i) := by
    have h := congrArg (eval (p i)) hS
    change ((1 - X) ^ 2 * H + T * U).eval (p i) = (G ^ 2 * I).eval (p i) at h
    have hz : T.eval (p i) = 0 := by
      rw [eval_nodeProduct]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    simpa only [eval_add, eval_mul, eval_pow, eval_sub, eval_one, eval_X,
      hz, zero_mul, add_zero] using h
  have he := singlePole_construct_width hp hpm hG hH hI hspec
  change (1 - X) ^ 2 * H + T * V = G ^ 2 * I at he
  change U = V
  apply mul_left_cancel₀ (nodeProduct_monic p).ne_zero
  change T * U = T * V
  linear_combination hS - he

end SPR.N7
