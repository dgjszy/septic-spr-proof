import SPR.General.BoxFirstLoss

/-!
# Contact certificates from an ordinary-box first loss

A unit weak vector makes every row of a positive zero certificate a
contact. Applying the dimension bound inside that one kernel removes
one row from the ambient bound.
-/

namespace SPR.General

open Set

noncomputable section

/-- One weak numerator and a positive dependence of its actual box contacts. -/
structure Box.ContactCertificate {n : ℕ} (K : Box n) where
  count : ℕ
  count_le : count ≤ n + 1
  weak : RowSpace n
  weak_norm : ‖weak‖ = 1
  weak_nonneg : ∀ row ∈ K.compactRows, 0 ≤ rowDot row weak
  denominator : Fin count → Polynomial ℝ
  coordinate : Fin count → ℝ
  weight : Fin count → ℝ
  member : ∀ i, K.Contains (denominator i)
  coordinate_mem : ∀ i, coordinate i ∈ Icc 0 1
  weight_pos : ∀ i, 0 < weight i
  weight_sum : (∑ i, weight i) = 1
  contact : ∀ i, rowDot (compactRow (denominator i) (coordinate i)) weak = 0
  independent : AffineIndependent ℝ (fun i ↦ compactRow (n := n) (denominator i) (coordinate i))
  zero_rows : (∑ i, weight i • compactRow (n := n) (denominator i) (coordinate i)) = 0

private theorem finrank_rowFunctional_ker {n : ℕ} {b : RowSpace n} (hb : b ≠ 0) :
    Module.finrank ℝ (rowFunctional b).ker = n := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra! hn
    apply hb
    exact funext hn
  have hsurj : Function.Surjective (rowFunctional b) := by
    intro x
    refine ⟨Pi.single i (x/b i), ?_⟩
    simp only [rowFunctional_apply, rowDot, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji
      simp [hji]
    · simp
  have h := (rowFunctional b).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

/-- A failed box with a unit weak vector has a contact certificate whose
support contains at most one more point than the box order. -/
theorem Box.exists_contactCertificate {n : ℕ} {K : Box n} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (b : RowSpace n) (hb : ‖b‖ = 1)
    (hw : ∀ row ∈ K.compactRows, 0 ≤ rowDot row b) :
    Nonempty K.ContactCertificate := by
  have hzero : (0:RowSpace n) ∈ convexHull ℝ K.compactRows := by
    by_contra he
    exact hf ((K.hasSPR_iff_zero_notMem_hull hs).2 he)
  have hbne : b ≠ 0 := by
    intro he
    simp [he] at hb
  obtain ⟨k,hk,z,w,hz,hi,hsum,hzsum⟩ := convexHull_zero_contacts hzero (rowFunctional b) hw
  have hk' : k ≤ n+1 := by rwa [finrank_rowFunctional_ker hbne] at hk
  have hex (i : Fin k) : ∃ a : Polynomial ℝ, ∃ u : ℝ, K.Contains a ∧
      u ∈ Icc (0:ℝ) 1 ∧ compactRow (n := n) a u = z i := by
    obtain ⟨⟨a,u⟩,⟨ha,hu⟩,he⟩ := (hz i).1
    exact ⟨monicPoly a,u,K.contains_monicPoly a (Box.mem_coefficients_iff.mp ha),hu,he⟩
  choose a u ha hu he using hex
  exact ⟨⟨k,hk',b,hb,hw,a,u,w,ha,hu,fun i ↦ (hz i).2.2,hsum,
    fun i ↦ by rw [he]; exact (hz i).2.1,by simpa only [he] using hi,
    by simpa only [he] using hzsum⟩⟩

/-- Failure produces a smaller stable box on the same midpoint ray and a
full coefficient contact certificate for that very box. -/
theorem Box.first_loss_has_contactCertificate {n : ℕ} (K : Box n) (hs : K.Stable)
    (hf : ¬ K.HasSPR) :
    ∃ r : ℝ, ∃ hr : 0 < r, r ≤ 1 ∧ ¬ (K.contract r hr.le).HasSPR ∧
      Nonempty (K.contract r hr.le).ContactCertificate := by
  obtain ⟨r,hr,h₁,hfail,b,hb,hw⟩ := K.exists_first_loss hs hf
  exact ⟨r,hr,h₁,hfail,(K.contract r hr.le).exists_contactCertificate
    (K.contract_stable hs hr.le h₁) hfail b hb hw⟩

/-- A direction that is strictly positive on every contact row of a weak
vector suffices for strict synthesis on the same stable box. -/
theorem Box.hasSPR_of_contact_direction {n : ℕ} {K : Box n} (hs : K.Stable)
    (b d : RowSpace n) (hb : ∀ row ∈ K.compactRows, 0 ≤ rowDot row b)
    (hd : ∀ row ∈ K.compactRows, rowDot row b = 0 → 0 < rowDot row d) : K.HasSPR := by
  classical
  apply (K.hasSPR_iff_zero_notMem_hull hs).2
  intro hzero
  obtain ⟨k, _, r, μ, hr, _, hsum, hzero⟩ :=
    convexHull_zero_contacts hzero (rowFunctional b) hb
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  have hz : ∑ i, μ i * rowDot (r i) d = 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero, rowFunctional_apply] using
      congrArg (rowFunctional d) hzero
  exact (Finset.sum_pos (fun i _ ↦ mul_pos (hr i).2.2 (hd (r i) (hr i).1 (hr i).2.1))
    hne).ne' hz

/-- A positive dependence on affinely independent rows has no two rows
on the same positive ray. This also applies to rows at the physical ends. -/
theorem Box.ContactCertificate.eq_of_pos_smul_row {n : ℕ} {K : Box n}
    (D : K.ContactCertificate) (i j : Fin D.count) {c : ℝ} (hc : 0 < c)
    (h : compactRow (n := n) (D.denominator i) (D.coordinate i) =
      c • compactRow (n := n) (D.denominator j) (D.coordinate j)) : i = j := by
  classical
  by_contra hij
  let p (k : Fin D.count) : RowSpace n := compactRow (D.denominator k) (D.coordinate k)
  let v (k : Fin D.count) : ℝ :=
    (1 - c) * D.weight k - (if k = i then 1 else 0) + (if k = j then c else 0)
  have hs : ∑ k, v k = 0 := by
    simp [v, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, D.weight_sum]
  have hv : ∑ k, v k • p k = 0 := by
    simp only [v, add_smul, sub_smul, mul_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.smul_sum]
    simp only [ite_smul, zero_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hh : p i = c • p j := h
    rw [show ∑ k, D.weight k • p k = 0 from D.zero_rows, smul_zero, zero_sub, hh,
      neg_zero, zero_sub, neg_add_cancel]
  have hvz (k : Fin D.count) : v k = 0 :=
    D.independent.eq_zero_of_sum_eq_zero hs hv k (Finset.mem_univ k)
  have hvi := hvz i
  have hvj := hvz j
  have hji : j ≠ i := fun h ↦ hij h.symm
  simp [v, hij, hji] at hvi hvj
  have hc' : 0 < 1 - c := pos_of_mul_pos_left (by linarith only [hvi]) (D.weight_pos i).le
  have hap := mul_pos hc' (D.weight_pos j)
  linarith

end

end SPR.General
