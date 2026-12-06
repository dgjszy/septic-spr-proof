import SPR.General.FirstLoss

/-!
# First loss for an ordinary independent box

The coefficient midpoint map contracts every interval simultaneously.
The first failing box remains stable, retains the original width pattern,
and has a common weak numerator on the same compactified rows.
-/

namespace SPR.General

open Set Polynomial

noncomputable section

/-- Coefficient midpoint of the actual ordinary box. -/
def Box.midpoint {n : ℕ} (K : Box n) (j : Fin n) : ℝ := (K.lower j + K.upper j) / 2

/-- Scale a coefficient vector along the ray from the midpoint. -/
def Box.scaleFromMidpoint {n : ℕ} (K : Box n) (r : ℝ) (a : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ K.midpoint j + r * (a j - K.midpoint j)

/-- The closed box at a nonnegative radius on the original midpoint ray. -/
def Box.contract {n : ℕ} (K : Box n) (r : ℝ) (hr : 0 ≤ r) : Box n where
  lower := K.scaleFromMidpoint r K.lower
  upper := K.scaleFromMidpoint r K.upper
  ordered j := add_le_add_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (K.ordered j) _) hr) _

theorem Box.mem_coefficients_iff {n : ℕ} {K : Box n} {a : Fin n → ℝ} :
    a ∈ K.coefficients ↔ ∀ j, K.lower j ≤ a j ∧ a j ≤ K.upper j := by
  constructor
  · intro h j
    exact ⟨h.1 j,h.2 j⟩
  · intro h
    exact ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩

/-- Contracting by a factor in `[0,1]` gives an actual subbox. -/
theorem Box.contract_contains_subset {n : ℕ} (K : Box n) {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) {a : ℝ[X]} (ha : (K.contract r hr).Contains a) :
    K.Contains a := by
  refine ⟨ha.1,ha.2.1,fun j ↦ ?_⟩
  have hL : K.lower j ≤ K.midpoint j := by
    unfold Box.midpoint
    linarith only [K.ordered j]
  have hU : K.midpoint j ≤ K.upper j := by
    unfold Box.midpoint
    linarith only [K.ordered j]
  have hL' := mul_le_mul_of_nonpos_right hr₁ (sub_nonpos.mpr hL)
  have hU' := mul_le_mul_of_nonneg_right hr₁ (sub_nonneg.mpr hU)
  have hw := ha.2.2 j
  change K.midpoint j + r*(K.lower j-K.midpoint j) ≤ a.coeff j ∧
    a.coeff j ≤ K.midpoint j+r*(K.upper j-K.midpoint j) at hw
  exact ⟨by linarith only [hL',hw.1],by linarith only [hU',hw.2]⟩

theorem Box.contract_stable {n : ℕ} (K : Box n) (hs : K.Stable) {r : ℝ}
    (hr : 0 ≤ r) (hr₁ : r ≤ 1) : (K.contract r hr).Stable :=
  fun a ha ↦ hs a (K.contract_contains_subset hr hr₁ ha)

/-- Each actual interval width scales with exactly the same factor. -/
theorem Box.contract_width {n : ℕ} (K : Box n) {r : ℝ} (hr : 0 ≤ r) (j : Fin n) :
    (K.contract r hr).upper j - (K.contract r hr).lower j =
      r*(K.upper j-K.lower j) := by
  simp only [Box.contract, Box.scaleFromMidpoint]
  ring

theorem Box.contract_one {n : ℕ} (K : Box n) : K.contract 1 zero_le_one = K := by
  cases K with
  | mk l u h =>
    have he (v : Fin n → ℝ) :
        (Box.mk l u h).scaleFromMidpoint 1 v = v := by
      ext j
      simp [Box.scaleFromMidpoint]
    simp [Box.contract,he]

private theorem scaledCoefficients_image {n : ℕ} (K : Box n) {r : ℝ} (hr : 0 ≤ r) :
    K.scaleFromMidpoint r '' K.coefficients = (K.contract r hr).coefficients := by
  ext a
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [Box.mem_coefficients_iff] at hp ⊢
    intro j
    exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hp j).1 _) hr) _,
      add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right (hp j).2 _) hr) _⟩
  · intro ha
    rw [Box.mem_coefficients_iff] at ha
    rcases eq_or_lt_of_le hr with hzero | hpos
    · have he (j : Fin n) : a j = K.midpoint j := by
        have h := ha j
        simp only [Box.contract,Box.scaleFromMidpoint,← hzero,zero_mul,add_zero] at h
        exact h.2.antisymm h.1
      refine ⟨K.lower,⟨le_rfl,K.ordered⟩,?_⟩
      funext j
      simp [Box.scaleFromMidpoint,← hzero,he]
    · let p (j : Fin n) := K.midpoint j + (a j-K.midpoint j)/r
      have hpre : K.scaleFromMidpoint r p = a := by
        funext j
        dsimp [Box.scaleFromMidpoint,p]
        rw [add_sub_cancel_left, mul_div_cancel₀ _ hpos.ne']
        ring
      refine ⟨p,Box.mem_coefficients_iff.mpr (fun j ↦ ?_),hpre⟩
      have hj := ha j
      change K.midpoint j+r*(K.lower j-K.midpoint j) ≤ a j ∧
        a j ≤ K.midpoint j+r*(K.upper j-K.midpoint j) at hj
      constructor
      · change K.lower j ≤ K.midpoint j + (a j-K.midpoint j)/r
        have h := (le_div_iff₀ hpos).2 (show (K.lower j-K.midpoint j)*r ≤
          a j-K.midpoint j by linarith only [hj.1])
        linarith only [h]
      · change K.midpoint j+(a j-K.midpoint j)/r ≤ K.upper j
        have h := (div_le_iff₀ hpos).2 (show a j-K.midpoint j ≤
          (K.upper j-K.midpoint j)*r by linarith only [hj.2])
        linarith only [h]

/-- All rows on a radius layer, using the common compact parameter domain of the original box. -/
def Box.rowFamily {n : ℕ} (K : Box n) (p : ℝ × ((Fin n → ℝ) × ℝ)) : RowSpace n :=
  compactRow (monicPoly (K.scaleFromMidpoint p.1 p.2.1)) p.2.2

theorem Box.continuous_rowFamily {n : ℕ} (K : Box n) : Continuous K.rowFamily := by
  let f (p : ℝ × ((Fin n → ℝ) × ℝ)) := (K.scaleFromMidpoint p.1 p.2.1,p.2.2)
  have h₁ : Continuous (fun p : ℝ × ((Fin n → ℝ) × ℝ) ↦
      K.scaleFromMidpoint p.1 p.2.1) := by
    apply continuous_pi
    intro j
    change Continuous (fun p : ℝ × ((Fin n → ℝ) × ℝ) ↦
      K.midpoint j + p.1 * (p.2.1 j - K.midpoint j))
    have hj : Continuous (fun p : ℝ × ((Fin n → ℝ) × ℝ) ↦ p.2.1 j) :=
      (continuous_apply j).comp (continuous_fst.comp continuous_snd)
    exact continuous_const.add (continuous_fst.mul (hj.sub continuous_const))
  have hf : Continuous f := h₁.prodMk (continuous_snd.comp continuous_snd)
  change Continuous ((fun x : (Fin n → ℝ) × ℝ ↦
    compactRow (n := n) (monicPoly x.1) x.2) ∘ f)
  exact (continuous_compactRow n).comp hf

theorem Box.rowFamily_image {n : ℕ} (K : Box n) {r : ℝ} (hr : 0 ≤ r) :
    (fun x : (Fin n → ℝ) × ℝ ↦ K.rowFamily (r,x)) ''
      (K.coefficients ×ˢ Icc 0 1) = (K.contract r hr).compactRows := by
  ext row
  constructor
  · rintro ⟨⟨a,u⟩,⟨ha,hu⟩,rfl⟩
    refine ⟨(K.scaleFromMidpoint r a,u),⟨?_,hu⟩,rfl⟩
    rw [← scaledCoefficients_image K hr]
    exact ⟨a,ha,rfl⟩
  · rintro ⟨⟨a,u⟩,⟨ha,hu⟩,rfl⟩
    have hh : a ∈ K.scaleFromMidpoint r '' K.coefficients := by
      rwa [scaledCoefficients_image K hr]
    obtain ⟨p,hp,rfl⟩ := hh
    exact ⟨(p,u),⟨hp,hu⟩,rfl⟩

private theorem strictAt_iff_contract {n : ℕ} (K : Box n) {r : ℝ} (hr : 0 ≤ r) :
    strictAt K.rowFamily (K.coefficients ×ˢ Icc 0 1) r ↔ (K.contract r hr).StrictRows := by
  rw [Box.StrictRows, ← K.rowFamily_image hr]
  unfold strictAt
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b, fun x ⟨y,hy,he⟩ ↦ he ▸ hb y hy⟩
  · rintro ⟨b,hb⟩
    exact ⟨b, fun y hy ↦ hb _ ⟨y,hy,rfl⟩⟩

private theorem hasSPR_contract_zero {n : ℕ} (K : Box n) (hs : K.Stable) :
    (K.contract 0 le_rfl).HasSPR := by
  let a := monicPoly K.midpoint
  have ha : (K.contract 0 le_rfl).Contains a :=
    (K.contract 0 le_rfl).contains_monicPoly K.midpoint (by
      intro j
      simp [Box.contract,Box.scaleFromMidpoint])
  refine ⟨a,ha.2.1,fun p hp w ↦ ?_⟩
  have hp' : p = a := by
    rw [eq_monicPoly_of_monic hp.1 hp.2.1]
    congr 1
    funext j
    have hh := hp.2.2 j
    simp only [Box.contract, Box.scaleFromMidpoint, zero_mul, add_zero] at hh
    exact le_antisymm hh.2 hh.1
  subst p
  have hne := Segment.value_ne_zero (K.contract_stable hs le_rfl zero_le_one a ha)
    (z := axis w) (by simp [axis])
  change 0 < (Segment.value a (axis w) / Segment.value a (axis w)).re
  rw [div_self hne]
  simp

/-- A first failing stable subbox carries a nonzero weak vector in the full coefficient space. -/
theorem Box.exists_first_loss {n : ℕ} (K : Box n) (hs : K.Stable) (hf : ¬ K.HasSPR) :
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ 1 ∧ ¬ (K.contract r hr.le).HasSPR ∧
      ∃ b : RowSpace n, ‖b‖ = 1 ∧
        ∀ row ∈ (K.contract r hr.le).compactRows, 0 ≤ rowDot row b := by
  let D := K.coefficients ×ˢ Icc (0:ℝ) 1
  have hD : IsCompact D := K.isCompact_coefficients.prod isCompact_Icc
  have hDne : D.Nonempty := ⟨(K.lower,0),⟨le_rfl,K.ordered⟩,⟨le_rfl,zero_le_one⟩⟩
  have h₀ : strictAt K.rowFamily D 0 :=
    (strictAt_iff_contract K le_rfl).2 ((K.contract 0 le_rfl).strictRows_of_hasSPR
      (K.contract_stable hs le_rfl zero_le_one) (hasSPR_contract_zero K hs))
  have h₁ : ¬ strictAt K.rowFamily D 1 := by
    intro h
    have h' := (strictAt_iff_contract K zero_le_one).1 h
    rw [K.contract_one] at h'
    obtain ⟨b,hb,_,_,hpos⟩ := K.exists_numerator_of_strictRows hs h'
    exact hf ⟨b,hb,hpos⟩
  obtain ⟨r,hr,hfail,⟨b,hb,hweak⟩,_⟩ := SPR.General.exists_first_loss
    K.continuous_rowFamily hD hDne h₀ h₁
  refine ⟨r,hr.1,hr.2,?_,b,hb,?_⟩
  · intro h
    exact hfail ((strictAt_iff_contract K hr.1.le).2
      ((K.contract r hr.1.le).strictRows_of_hasSPR (K.contract_stable hs hr.1.le hr.2) h))
  · rw [← K.rowFamily_image hr.1.le]
    rintro row ⟨p,hp,rfl⟩
    exact hweak p hp

end

end SPR.General
