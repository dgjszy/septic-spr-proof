import SPR.N7.PoleExchange

/-!
# Pole-weight eliminations for the direct five-contact chart

The two interior source roots are removed using strict chord inequalities
for the corresponding pole sums. The head root remains an actual witness
between the two prices.
-/

namespace SPR.N7

private def InPoleGap {ι : Type*} (p : ι → ℝ) (a b : ℝ) : Prop :=
  ∀ i, p i < a ∨ b < p i

private theorem InPoleGap.ne {ι : Type*} {p : ι → ℝ} {a b x : ℝ}
    (h : InPoleGap p a b) (ha : a ≤ x) (hb : x ≤ b) (i : ι) : x ≠ p i := by
  rcases h i with hl | hr
  · exact (hl.trans_le ha).ne'
  · exact (hb.trans_lt hr).ne

private theorem InPoleGap.mul_pos {ι : Type*} {p : ι → ℝ} {a b x y : ℝ}
    (h : InPoleGap p a b) (hax : a ≤ x) (hxb : x ≤ b) (hay : a ≤ y) (hyb : y ≤ b)
    (i : ι) : 0 < (x - p i) * (y - p i) := by
  rcases h i with hl | hr
  · exact _root_.mul_pos (sub_pos.mpr (hl.trans_le hax)) (sub_pos.mpr (hl.trans_le hay))
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hxb.trans_lt hr)) (sub_neg.mpr (hyb.trans_lt hr))

private theorem weighted_center_endpoint {ι : Type*} [Fintype ι] [Nonempty ι]
    {p n : ι → ℝ} {a z b : ℝ} (haz : a < z) (hzb : z < b) (hgap : InPoleGap p a b)
    (hn : ∀ i, 0 < n i)
    (h : poleSum p (fun i ↦ n i * (z - p i)) a <
      poleSum p (fun i ↦ n i * (z - p i)) z) :
    poleSum p (fun i ↦ n i * (z - p i)) a <
      poleSum p (fun i ↦ n i * (z - p i)) b := by
  let Y := poleSum p (fun i ↦ n i * (z - p i))
  have term (i : ι) :
      (b - z) * (n i * (z - p i) / (a - p i)) +
        (z - a) * (n i * (z - p i) / (b - p i)) -
        (b - a) * (n i * (z - p i) / (z - p i)) =
      (b - z) * (z - a) * (b - a) * (n i / ((a - p i) * (b - p i))) := by
    field_simp [sub_ne_zero.mpr (hgap.ne le_rfl (haz.trans hzb).le i),
      sub_ne_zero.mpr (hgap.ne haz.le hzb.le i),
      sub_ne_zero.mpr (hgap.ne (haz.trans hzb).le le_rfl i)]
    ring
  have hsum : 0 < (b - z) * Y a + (z - a) * Y b - (b - a) * Y z := by
    dsimp only [Y, poleSum]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    rw [term]
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hzb) (sub_pos.mpr haz))
      (sub_pos.mpr (haz.trans hzb)))
      (div_pos (hn i) (hgap.mul_pos le_rfl (haz.trans hzb).le (haz.trans hzb).le le_rfl i))
  by_contra! hba
  have h₁ := mul_le_mul_of_nonneg_left hba (sub_nonneg.mpr haz.le)
  have h₂ := mul_lt_mul_of_pos_left h (sub_pos.mpr (haz.trans hzb))
  linarith only [h₁, h₂, hsum]

private theorem remove_center_factor {ι : Type*} [Fintype ι] {p n : ι → ℝ} {x z : ℝ}
    (hx : ∀ i, x ≠ p i) (hz : ∀ i, z ≠ p i) :
    poleSum p (fun i ↦ n i * (z - p i)) x - poleSum p (fun i ↦ n i * (z - p i)) z =
      (z - x) * poleSum p n x := by
  unfold poleSum
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [sub_ne_zero.mpr (hx i), sub_ne_zero.mpr (hz i)]
  ring

private theorem replace_center_factor {ι : Type*} [Fintype ι] {p m : ι → ℝ} {x a g : ℝ}
    (hx : ∀ i, x ≠ p i) (ha : ∀ i, a ≠ p i) (hg : ∀ i, g ≠ p i) :
    let M := poleSum p m
    let H := poleSum p (fun i ↦ m i / (a - p i) * (g - p i))
    (M x - M a) * (g - x) = (a - x) * (H x - H g) := by
  dsimp only [poleSum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [sub_ne_zero.mpr (hx i), sub_ne_zero.mpr (ha i), sub_ne_zero.mpr (hg i)]
  ring

/-- The direct chart has a strict price ordering at its actual head root.
The original positive weights are the residues of its reference ratio. -/
theorem direct_five_pole_price_order {c₁ c₂ c₃ f g z u v a b : ℝ} {n : Fin 4 → ℝ}
    (hc₁ : 0 < c₁) (hf₀ : 0 < f) (hfc₁ : f < c₁) (hc₁u : c₁ < u)
    (hug : u < g) (hgv : g < v) (hvc₂ : v < c₂)
    (hc₂a : c₂ < a) (haz : a < z) (hzb : z < b) (hbc₃ : b < c₃)
    (hn : ∀ i, 0 < n i)
    (hNv : 0 < poleSum ![0, c₁, c₂, c₃] n v)
    (hNa : poleSum ![0, c₁, c₂, c₃] n a < 0) :
    let p : Fin 4 → ℝ := ![0, c₁, c₂, c₃]
    let L i := n i * (z - p i) / (a - p i) * (g - p i) / (v - p i) * (f - p i)
    poleSum p L u < poleSum p L f ∧ poleSum p L f < poleSum p L b := by
  dsimp only
  let p : Fin 4 → ℝ := ![0, c₁, c₂, c₃]
  let Yw i := n i * (z - p i)
  let Zw i := Yw i / (a - p i) * (g - p i)
  let L i := Zw i / (v - p i) * (f - p i)
  let Y := poleSum p Yw
  let Z := poleSum p Zw
  let K := poleSum p L
  have huv := hug.trans hgv
  have hva := hvc₂.trans hc₂a
  have hab := haz.trans hzb
  have hfg := (hfc₁.trans hc₁u).trans hug
  have hgapA : InPoleGap p a b := by
    intro i
    fin_cases i
    · exact Or.inl (show 0 < a by linarith)
    · exact Or.inl (hc₁u.trans (huv.trans hva))
    · exact Or.inl hc₂a
    · exact Or.inr hbc₃
  have hgapU : InPoleGap p u v := by
    intro i
    fin_cases i
    · exact Or.inl (hc₁.trans hc₁u)
    · exact Or.inl hc₁u
    · exact Or.inr hvc₂
    · exact Or.inr (hva.trans (hab.trans hbc₃))
  have hf : ∀ i, f ≠ p i := by
    have hgap : InPoleGap p f f := by
      intro i
      fin_cases i
      · exact Or.inl hf₀
      · exact Or.inr hfc₁
      · exact Or.inr (hfg.trans (hgv.trans hvc₂))
      · exact Or.inr (hfg.trans (hgv.trans (hva.trans (hab.trans hbc₃))))
    exact hgap.ne le_rfl le_rfl
  have ha := hgapA.ne le_rfl hab.le
  have hz := hgapA.ne haz.le hzb.le
  have hb := hgapA.ne hab.le le_rfl
  have hu := hgapU.ne le_rfl huv.le
  have hg := hgapU.ne hug.le hgv.le
  have hv := hgapU.ne huv.le le_rfl
  have hY₁ : Y a < Y z := by
    have he : Y a - Y z = (z - a) * poleSum p n a := remove_center_factor ha hz
    apply sub_neg.mp
    rw [he]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr haz) hNa
  have hY₂ : Y z < Y v := by
    have he : Y v - Y z = (z - v) * poleSum p n v := remove_center_factor hv hz
    apply sub_pos.mp
    rw [he]
    exact mul_pos (sub_pos.mpr (hva.trans haz)) hNv
  have hYba : Y a < Y b := weighted_center_endpoint haz hzb hgapA hn hY₁
  have hZv : Z v < Z g := by
    have he : (Y v - Y a) * (g - v) = (a - v) * (Z v - Z g) :=
      replace_center_factor hv ha hg
    have hneg : (Y v - Y a) * (g - v) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr (hY₁.trans hY₂)) (sub_neg.mpr hgv)
    rw [he] at hneg
    exact sub_neg.mp (neg_of_mul_neg_right hneg (sub_nonneg.mpr hva.le))
  have hZb : Z g < Z b := by
    have he : (Y b - Y a) * (g - b) = (a - b) * (Z b - Z g) :=
      replace_center_factor hb ha hg
    have hneg : (Y b - Y a) * (g - b) < 0 :=
      mul_neg_of_pos_of_neg (sub_pos.mpr hYba) (sub_neg.mpr (hgv.trans (hva.trans hab)))
    rw [he] at hneg
    exact sub_pos.mp (pos_of_mul_neg_right hneg (sub_nonpos.mpr hab.le))
  have hZvu : Z v < Z u := by
    have hpos (i : Fin 4) : 0 < Yw i / (a - p i) := by
      dsimp [Yw]
      rw [mul_div_assoc]
      apply mul_pos (hn i)
      rcases hgapA i with hl | hr
      · exact div_pos (sub_pos.mpr (hl.trans haz)) (sub_pos.mpr hl)
      · exact div_pos_of_neg_of_neg (sub_neg.mpr (hzb.trans hr)) (sub_neg.mpr (hab.trans hr))
    have hgap : InPoleGap (fun i ↦ -(p i)) (-v) (-u) := by
      intro i
      rcases hgapU i with hl | hr
      · exact Or.inr (neg_lt_neg hl)
      · exact Or.inl (neg_lt_neg hr)
    have reflect (x : ℝ) :
        poleSum (fun i ↦ -(p i))
          (fun i ↦ (Yw i / (a - p i)) * (-g - -(p i))) (-x) = Z x := by
      unfold Z poleSum
      apply Finset.sum_congr rfl
      intro i _
      change Yw i / (a - p i) * (-g - -(p i)) / (-x - -(p i)) = Zw i / (x - p i)
      rw [show -g - -(p i) = -(g - p i) by ring,
        show -x - -(p i) = -(x - p i) by ring, mul_neg, neg_div_neg_eq]
    have h := weighted_center_endpoint (neg_lt_neg hgv) (neg_lt_neg hug) hgap hpos
    rw [reflect v, reflect g, reflect u] at h
    exact h hZv
  have hKu : K u < K f := by
    have he : (Z u - Z v) * (f - u) = (v - u) * (K u - K f) :=
      replace_center_factor hu hv hf
    have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hZvu) (sub_neg.mpr (hfc₁.trans hc₁u))
    rw [he] at hneg
    exact sub_neg.mp (neg_of_mul_neg_right hneg (sub_nonneg.mpr huv.le))
  have hKb : K f < K b := by
    have he : (Z b - Z v) * (f - b) = (v - b) * (K b - K f) :=
      replace_center_factor hb hv hf
    have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr (hZv.trans hZb))
      (sub_neg.mpr (hfg.trans (hgv.trans (hva.trans hab))))
    rw [he] at hneg
    exact sub_pos.mp (pos_of_mul_neg_right hneg (sub_nonpos.mpr (hva.trans hab).le))
  exact ⟨hKu, hKb⟩

end SPR.N7
