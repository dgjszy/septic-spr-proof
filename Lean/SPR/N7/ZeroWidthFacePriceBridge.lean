import SPR.N7.SquarePriceFaceChart
import SPR.N7.ZeroWidthLowerNormalization
import SPR.N7.ZeroWidthAffineElimination
import SPR.N7.ZeroWidthStrictPrice
import SPR.N7.ZeroWidthPriceAlgebra

/-!
# The original zero constant width implies the paired price signs

The same normalized spectrum supplies both Taylor prices
and the original half-distance. Eliminating the exterior
coordinate therefore gives the two exact sign alternatives
on a single triple of admissible early prices.
-/

namespace SPR.N7

open Polynomial

/-- The zero constant width forces the nonnegative determinant
and one other sign at the same point of the open price cube. -/
theorem SquarePriceFaceChart.zero_constant_signs (F : SquarePriceFaceChart)
    (hU₀ : F.U.coeff 0 = 0) :
    ∃ R : ZeroWidthPrices,
      R.m < zeroWidthMaxPrice R.a R.d ∧
      0 ≤ zeroWidthSignL R.a R.d R.m ∧
      (0 ≤ zeroWidthSignJ R.a R.d R.m ∨ zeroWidthSignB R.a R.d R.m ≤ 0) := by
  let B := (1 - F.t) / F.t
  let C₀ := B * F.e / (F.e - 1)
  let b := B⁻¹
  let c := C₀⁻¹
  let S := b + c
  let L := b * c
  let P := F.p ^ 2
  let Q := F.q ^ 2
  let a := P * F.x
  let d := (1 - F.x) / Q
  let m := F.x⁻¹ - 1
  let n := F.x⁻¹
  let k := (d ^ 2 - 1 - a ^ 2) / (2 * a ^ 2)
  let j := ((a ^ 2)⁻¹ - k ^ 2) / 2
  let V := zeroWidthProjectiveWidth B F.U
  let G := C ((F.e - 1)⁻¹) * zeroWidthProjectiveQuadratic B F.G
  let I := zeroWidthProjectiveQuadratic B F.I
  let M := B * C₀ * F.x
  let g := B * C₀ / P
  let A₁ := -G.coeff 1 / g
  let μ₀ := B ^ 2 / ((1 + B) * (F.e - 1) ^ 2)
  let μ := μ₀ / M ^ 2
  have hB : 0 < B := div_pos (sub_pos.mpr F.t_lt_one) F.t_pos
  have hE₁ := sub_pos.mpr F.e_gt_one
  have hE := zero_lt_one.trans F.e_gt_one
  have hC : 0 < C₀ := div_pos (mul_pos hB hE) hE₁
  have hb : 0 < b := inv_pos.mpr hB
  have hc : 0 < c := inv_pos.mpr hC
  have hM : 0 < M := mul_pos (mul_pos hB hC) F.x_pos
  have hμ : 0 < μ := by
    exact div_pos (div_pos (sq_pos_of_pos hB)
      (mul_pos (add_pos zero_lt_one hB) (sq_pos_of_pos hE₁))) (sq_pos_of_pos hM)
  have hP : 0 < P := sq_pos_of_pos F.p_pos
  have hP₁ : P < 1 := by
    simpa only [P, one_pow] using (sq_lt_sq₀ F.p_pos.le zero_le_one).mpr F.p_lt_one
  have hQ : 0 < Q := sq_pos_of_pos F.q_pos
  have hQ₁ : Q < 1 := by
    simpa only [Q, one_pow] using (sq_lt_sq₀ F.q_pos.le zero_le_one).mpr F.q_lt_one
  obtain ⟨ha, ha₁, hd, hm, hPread, hQread, hPQ, hprice⟩ :=
    zeroWidth_strictPrice F.p_pos F.q_pos F.q_lt_one F.p_bound F.x_pos F.x_bound F.strict_price
  have hn : n = 1 + m := by unfold n m; ring
  have hPA : P = a * n := by rwa [hn]
  obtain ⟨hIc, hkb⟩ := zeroWidth_early_transform F.t_pos F.t_lt_one F.p_pos F.q_pos
    F.x_pos F.x_lt_one F.I_degree F.I_linear_nonneg F.I_zero F.I_first F.I_last
  have hk : 0 < k := hb.trans_le hkb
  obtain ⟨hGc, hG₁⟩ := zeroWidth_contact_transform F.t_pos F.t_lt_one F.e_gt_one hP
    F.G_degree F.G_zero F.G_first F.G_last
  have hLC : P / (B * C₀) = P * L := by unfold L b c; rw [div_eq_mul_inv, mul_inv]
  change G = C g * zeroWidthContact A₁ (P / (B * C₀)) at hGc
  rw [hLC] at hGc
  have hG₁' : (1 - A₁ + P * L) / (P * L) = (1 + b⁻¹) * (1 + c⁻¹) * Q := by
    change G.eval 1 = (1 + B) * (1 + C₀) * Q at hG₁
    rw [hGc] at hG₁
    simp only [eval_mul, eval_C, zeroWidthContact, eval_add, eval_sub, eval_one, eval_X, eval_pow,
      one_pow, mul_one] at hG₁
    have hg : g = (P * L)⁻¹ := by
      unfold g L b c
      field_simp [hP.ne', hB.ne', hC.ne']
    rw [hg, mul_comm] at hG₁
    simpa only [b, c, inv_inv, div_eq_mul_inv] using hG₁
  have hspec := zeroWidth_projective_identity F.t_pos F.t_lt_one F.e_gt_one
    F.I_degree F.G_degree F.U_degree F.H_eval F.spectrum
  have hD := zeroWidth_lowerCubic_factor hB hC F.x_pos
  have hscale : g * a = M := by
    unfold g a M
    field_simp [hP.ne']
  have hS' := zeroWidth_normalized_taylor_identity hM hscale hD hGc hIc hspec
  have hV := zeroWidthProjectiveWidth_coeffs hB F.U_degree hU₀
  have hbi : b = F.t / (1 - F.t) := by unfold b B; rw [inv_div]
  have hci : c = b * (F.e - 1) / F.e := by
    unfold c b C₀
    field_simp [hB.ne', hE.ne', hE₁.ne']
  obtain ⟨_, hcb, hdist⟩ := zeroWidth_halfDistance_reciprocals F.t_pos F.t_lt_one
    F.e_gt_one F.half_distance
  rw [← hbi, ← hci] at hcb hdist
  have hB' : b⁻¹ = B := inv_inv _
  have hV₁ : V.coeff 1 = (b⁻¹) ^ 2 * F.U.coeff 1 := by rw [hB']; exact hV.2.1
  have hV₂ : V.coeff 2 = b⁻¹ * (2 * F.U.coeff 1 + F.U.coeff 2) := by
    rw [hB']; exact hV.2.2
  obtain ⟨hL, hD₂, hD₃⟩ := zeroWidth_affine_budget_readout (k := k) (j := j)
    hb hc hcb hP hQ₁ hPA (S := S) (L := L) rfl rfl hμ
    (F.U_nonneg 1) (F.U_nonneg 2) hG₁' hV.1 hV₁ hV₂ hS'
  let R : ZeroWidthPrices := ⟨a, d, m, ha, ha₁, hd, hm⟩
  have hRp : R.P = P := hPread.symm
  have hRq : R.Q = Q := hQread.symm
  have hkr : R.k = k := rfl
  have hjr : R.j = j := rfl
  have har : R.a = a := rfl
  have hmr : R.m = m := rfl
  have hn' : n - 1 = m := by rw [hn]; ring
  have hηeq : R.eta = (1 - P * Q) / (P * (1 - Q)) := by
    unfold ZeroWidthPrices.eta
    rw [hRp, hRq]
  have hZeq : R.upper = (k + n - 1 + P * Q) / (P * (1 - Q)) := by
    unfold ZeroWidthPrices.upper
    rw [hRp, hRq, hkr, hmr, hn]
    ring
  have hη : 1 < R.eta := by
    rw [hηeq]
    apply (one_lt_div (mul_pos hP (sub_pos.mpr hQ₁))).mpr
    linarith only [hP₁]
  have hη' : 0 < R.eta := zero_lt_one.trans hη
  have hpp : 0 < P * Q := mul_pos hP hQ
  have hPP : P * Q < 1 / 2 := by change 2 * (P * Q) < 1 at hPQ; linarith only [hPQ]
  have hUpper : R.upper / R.eta = (k + m + P * Q) / (1 - P * Q) := by
    rw [hZeq, hηeq, hn]
    have hpos : 0 < 1 - P * Q := by linarith only [hPP]
    field_simp [hP.ne', (sub_pos.mpr hQ₁).ne', hpos.ne'] <;> ring
  have hL' : L = R.upper - R.eta * S := by
    rw [hZeq, hηeq]
    exact hL
  have hS : S < R.upper / R.eta := by
    apply (lt_div_iff₀ hη').mpr
    have hprod : 0 < L := mul_pos hb hc
    nlinarith only [hL', hprod]
  have hhalf := zeroWidth_reciprocal_cap hc hcb rfl hL' hdist
  have hD₂' : 0 ≤ R.M₂ * S + R.C₂ := by
    unfold ZeroWidthPrices.M₂ ZeroWidthPrices.C₂
    rw [hkr, hjr, hmr, ← hn, hRp, hZeq, hηeq]
    exact hD₂
  have hD₃' : 0 ≤ R.M₃ * S + R.C₃ - m * (R.M₂ * S + R.C₂) := by
    unfold ZeroWidthPrices.M₃ ZeroWidthPrices.C₃ ZeroWidthPrices.M₂ ZeroWidthPrices.C₂
    rw [hkr, hjr, har, hmr, ← hn, hRp, hZeq, hηeq, ← hn']
    exact hD₃
  have hresult : 0 ≤ R.delta ∧ (0 ≤ R.C₂ ∨ R.halfBudget ≤ 0) := by
    unfold ZeroWidthPrices.delta ZeroWidthPrices.halfBudget ZeroWidthPrices.M₂
      ZeroWidthPrices.C₂ ZeroWidthPrices.M₃ ZeroWidthPrices.C₃
    rw [hkr, hjr, har, hmr, hRp]
    apply zeroWidth_eliminate_affine ha hk hm hP₁ hpp hPP hη hUpper hS hhalf
    · simpa only [ZeroWidthPrices.M₂, ZeroWidthPrices.C₂, hkr, hjr, hmr, hRp] using hD₂'
    · simpa only [ZeroWidthPrices.M₃, ZeroWidthPrices.C₃, ZeroWidthPrices.M₂,
        ZeroWidthPrices.C₂, hkr, hjr, har, hmr, hRp] using hD₃'
  have hM₂ : 0 < R.M₂ := by
    unfold ZeroWidthPrices.M₂
    rw [hRp]
    exact add_pos (add_pos hk (add_pos zero_lt_one hm)) (mul_pos (sub_pos.mpr hP₁) hη')
  exact ⟨R, zeroWidth_price_open ha ha₁ hd hm hprice, R.signs_of_budget hM₂ hresult.1 hresult.2⟩

end SPR.N7
