import SPR.N7.LastWordDefiniteNormalization
import SPR.N7.LastWordDividedDifference

/-!
# The genuine lower-source endpoint prices under one positive scale

The residual amplitude and all three reference poles use the same
scale. The two signed second divided differences keep their strict
sign without changing any of the original contacts.
-/

namespace SPR.N7

open Polynomial

/-- The normalized real amplitude at a positive rescaling of a fixed point. -/
theorem lastWord_residual_amplitude_scaling {H : ℝ[X]} {γ A B t : ℝ}
    (hγ : 0 < γ) (hB : 0 < B) (hH₂ : 0 < H.coeff 2)
    (hH : ∀ t : ℝ, H.eval t = H.coeff 2 * ((t - A) ^ 2 + B ^ 2)) :
    let l := B / 2
    let k := √(H.coeff 2 / γ)
    √(H.eval t / γ) = l * k * √((t / l - A / l) ^ 2 + 4) := by
  let l := B / 2
  let k := √(H.coeff 2 / γ)
  have hl : 0 < l := div_pos hB (by norm_num)
  have hk : 0 < k := Real.sqrt_pos.mpr (div_pos hH₂ hγ)
  have hE : 0 ≤ H.eval t / γ := by rw [hH]; positivity
  change _ = l * k * _
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt hE, mul_pow, mul_pow, show k ^ 2 = H.coeff 2 / γ from
    Real.sq_sqrt (div_nonneg hH₂.le hγ.le), Real.sq_sqrt (by positivity), hH]
  field_simp [hγ.ne', hl.ne']
  unfold l
  ring

private theorem lastWord_scaled_price_atom {x y z a l U ε : ℝ}
    (hx : x ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z) (hl : 0 < l) :
    ε * (x / l - a / l) * (U / l) / (x / l) /
        ((x / l - y / l) * (x / l - z / l)) =
      l * (ε * (x - a) * U / x / ((x - y) * (x - z))) := by
  rw [← sub_div, ← sub_div, ← sub_div]
  field_simp [hx, hl.ne', sub_ne_zero.mpr hxy, sub_ne_zero.mpr hxz]

/-- Exact preservation of the original signed price after the same
positive frequency normalization at all three reference poles. -/
theorem lastWord_scaled_price_pos {x y z a l ε : ℝ} {F G : ℝ → ℝ}
    (hx : 0 < x) (hxy : x < y) (hyz : y < z) (hl : 0 < l)
    (hF : ∀ t, F t = l * G (t / l))
    (hpos : 0 < lastWordDD x y z (fun t ↦ ε * (t - a) * F t / t)) :
    0 < lastWordDD (x / l) (y / l) (z / l) (fun t ↦ ε * (t - a / l) * G t / t) := by
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  have hxz := hxy.trans hyz
  have hG (t : ℝ) : G (t / l) = F t / l := by
    rw [hF, mul_comm l, mul_div_cancel_right₀ _ hl.ne']
  have hval :
      lastWordDD (x / l) (y / l) (z / l) (fun t ↦ ε * (t - a / l) * G t / t) =
        l * lastWordDD x y z (fun t ↦ ε * (t - a) * F t / t) := by
    unfold lastWordDD
    dsimp only
    rw [hG x, hG y, hG z,
      lastWord_scaled_price_atom hx.ne' hxy.ne hxz.ne hl,
      lastWord_scaled_price_atom hy.ne' hxy.ne' hyz.ne hl,
      lastWord_scaled_price_atom hz.ne' hxz.ne' hyz.ne' hl]
    ring
  rw [hval]
  exact mul_pos hl hpos

/-- Both endpoint prices stay strictly positive after removing the same
positive residual amplitude from the three scaled poles. -/
theorem lastWord_normalized_head_prices {H : ℝ[X]} {γ A B x y z s f : ℝ}
    (hγ : 0 < γ) (hB : 0 < B) (hH₂ : 0 < H.coeff 2)
    (hH : ∀ t : ℝ, H.eval t = H.coeff 2 * ((t - A) ^ 2 + B ^ 2))
    (hx : 0 < x) (hxy : x < y) (hyz : y < z)
    (hs : 0 < lastWordDD x y z (fun t ↦ (t - s) * √(H.eval t / γ) / t))
    (hf : 0 < lastWordDD x y z (fun t ↦ (f - t) * √(H.eval t / γ) / t)) :
    let l := B / 2
    let U (t : ℝ) := √((t - A / l) ^ 2 + 4) / t
    0 < lastWordDD (x / l) (y / l) (z / l) (fun t ↦ (t - s / l) * U t) ∧
    0 < lastWordDD (x / l) (y / l) (z / l) (fun t ↦ (f / l - t) * U t) := by
  let l := B / 2
  let k := √(H.coeff 2 / γ)
  let F (t : ℝ) := √(H.eval t / γ)
  let G (t : ℝ) := k * √((t - A / l) ^ 2 + 4)
  have hl : 0 < l := div_pos hB (by norm_num)
  have hk : 0 < k := Real.sqrt_pos.mpr (div_pos hH₂ hγ)
  have he (t : ℝ) : F t = l * G (t / l) := by
    unfold F G
    rw [lastWord_residual_amplitude_scaling hγ hB hH₂ hH]
    change l * k * √((t / l - A / l) ^ 2 + 4) = _
    rw [mul_assoc]
  have hpos {a ε : ℝ}
      (h : 0 < lastWordDD x y z (fun t ↦ ε * (t - a) * F t / t)) :
      0 < lastWordDD (x / l) (y / l) (z / l)
        (fun t ↦ ε * (t - a / l) * (√((t - A / l) ^ 2 + 4) / t)) := by
    have h' := lastWord_scaled_price_pos hx hxy hyz hl he h
    have heq : lastWordDD (x / l) (y / l) (z / l)
        (fun t ↦ ε * (t - a / l) * G t / t) =
        k * lastWordDD (x / l) (y / l) (z / l)
          (fun t ↦ ε * (t - a / l) * (√((t - A / l) ^ 2 + 4) / t)) := by
      unfold lastWordDD G
      ring
    rw [heq] at h'
    exact pos_of_mul_pos_right h' hk.le
  have hs' := hpos (a := s) (ε := 1) (by simpa only [one_mul] using hs)
  have hf' := hpos (a := f) (ε := -1) (by simpa only [neg_one_mul, neg_sub] using hf)
  simpa only [one_mul, neg_one_mul, neg_sub] using And.intro hs' hf'

end SPR.N7
