import SPR.N7.DirectLastProductReduction
import SPR.N7.DirectLastHighOriginReadout
import SPR.N7.DirectLastAffineSmallReadout
import SPR.N7.DirectLastSmallPayment

/-!
# Exclude the original direct last word at small pole product

Affine and cubic ordinary even widths give the same early interval
and the required pair of filled late readings. The shared payment
returns to the original contact certificate on every width boundary.
-/

namespace SPR.N7

open Polynomial SPR.General SPR.General.RadiusBound

/-- A small original origin gives the strict large-center cutoff. -/
theorem directLast_large_center_of_small_origin {A : ℝ}
    (hh₁ : lastWordCayleyCoordinate A 0 < 1 / 2) : 4 < 3 * A ^ 2 := by
  let h := lastWordCayleyCoordinate A 0
  have hh : 0 < h := lastWordCayleyCoordinate_pos _ _
  have hA := directLast_endpoint_readout A
  have hI := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 2) hh).mpr hh₁
  norm_num at hI
  change A = h⁻¹ - h at hA
  have hA₁ : 3 / 2 < A := by linarith only [hA, hI, hh₁]
  nlinarith only [hA₁, sq_nonneg (A - 3 / 2)]

/-- The remaining genuine direct infinity word is impossible for
both the affine and the cubic ordinary even width. -/
theorem directLastSmallProductExclusion : DirectLastSmallProductExclusion := by
  intro K D T B hs hf _ hk hw _ _ _ Q R N hx hub hby hyc hcv hP
  obtain ⟨_, hd, _⟩ := infinity_reference_core_geometry hs hf D B hk
  have hb : B.core.natDegree ≤ 7 := hd.trans_le (by decide)
  have hα := N.first_after_center
  have hReturn {l A : ℝ} (hl : 0 < l) (hA : 0 ≤ A) :
      (let p (i : Fin 3) := lastWordLongNode N.center N.scale l (Q.p i)
       let t (i : Fin 7) := lastWordLongNode N.center N.scale l (Q.x i)
       LastWordLongPayment p t (N.center / l) (1 / l ^ 2) A ∧
         3 / 2 ≤ A + (1 + lastWordFlatAngleIncrement (N.center / l) (1 / l ^ 2) (t 3))) → False :=
    T.direct_last_flat_paid_impossible hs hf D B hk hw R hx hub hby hyc hcv N hα hl hA
  rcases (N.width_nonneg 3).eq_or_lt with hZero | hCubic
  · obtain ⟨F⟩ := N.affine_data hZero.symm
    have hFirst := F.first_pole_lt_one hP
    have hEarly := F.first_quadratic
    have hOrigin := N.origin_lt_half_of_quadratic hP hFirst (F.origin_square_lt_third hP)
      (fun _ ↦ hEarly.2)
    obtain ⟨l, hl, A, hA, hPaid⟩ := N.flat_small_payment hb hOrigin hP hyc hFirst
      hEarly F.flat_filled_roots
    exact hReturn hl hA hPaid
  · obtain ⟨F⟩ := N.cayley_data hCubic
    have hFirst := F.first_pole_lt_one hP
    have hOrigin := N.origin_lt_half_of_quadratic hP hFirst (F.origin_square_lt_third hP)
      (fun hA ↦ (F.early_quadratic_of_large_center hA 0).2)
    have hEarly := F.early_quadratic_of_large_center (directLast_large_center_of_small_origin hOrigin) 0
    have hFilled : let u (i : Fin 3) := lastWordFlatPole N.center (Q.p i / N.scale)
        let t (i : Fin 7) := lastWordFlatFrequency N.center (Q.x i / N.scale)
        ∃ g > 0, directFilledQuadratic (u 0) (u 1) (u 2) g (t 4) = 0 ∧
          directFilledQuadratic (u 0) (u 1) (u 2) g (t 5) ≤ 0 := by
      obtain ⟨hg, hd, he⟩ := F.flat_filled_roots hCubic
      exact ⟨_, hg, hd, he⟩
    obtain ⟨l, hl, A, hA, hPaid⟩ := N.flat_small_payment hb hOrigin hP hyc hFirst hEarly hFilled
    exact hReturn hl hA hPaid

end SPR.N7
