module

public import CriticalCollapse.Proofs.GtCore148.Main

@[expose] public section
namespace CriticalCollapse.Gt10Fix169
open Set Goursat GGGou2 GtCore148

/-- (GT-10 conclusion): the sup norm, over the two
data edges `L ∪ B`, of the data and of their tangential derivatives (order one).
The tangential derivatives are the within-edge derivatives of the data. -/
noncomputable def gt10DataNorm (u₀ u₁ v₀ v₁ : ℝ) (XB XL : ℝ → ℝ × ℝ × ℝ) : ℝ :=
  sSup (((fun u => ‖XB u‖) '' uIcc u₀ u₁) ∪
    ((fun u => ‖derivWithin XB (uIcc u₀ u₁) u‖) '' uIcc u₀ u₁) ∪
    ((fun v => ‖XL v‖) '' uIcc v₀ v₁) ∪
    ((fun v => ‖derivWithin XL (uIcc v₀ v₁) v‖) '' uIcc v₀ v₁))

/-- Swapping the roles of the two edges does not change the data norm. -/
lemma gt10DataNorm_swap (u₀ u₁ v₀ v₁ : ℝ) (XB XL : ℝ → ℝ × ℝ × ℝ) :
    gt10DataNorm v₀ v₁ u₀ u₁ XL XB = gt10DataNorm u₀ u₁ v₀ v₁ XB XL := by
  unfold gt10DataNorm
  congr 1
  ext x
  simp only [mem_union]
  tauto

/-- Norm facts on one edge: each of the four edge-norm families is bounded by the data norm. -/
lemma gt10DataNorm_facts {u₀ u₁ v₀ v₁ : ℝ} {XB XL : ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) {k : ℕ} (hk : 2 ≤ k)
    (hXB : ContDiffOn ℝ k XB (uIcc u₀ u₁)) (hXL : ContDiffOn ℝ k XL (uIcc v₀ v₁)) :
    0 ≤ gt10DataNorm u₀ u₁ v₀ v₁ XB XL ∧
    (∀ u ∈ uIcc u₀ u₁, ‖XB u‖ ≤ gt10DataNorm u₀ u₁ v₀ v₁ XB XL) ∧
    (∀ u ∈ uIcc u₀ u₁, ‖derivWithin XB (uIcc u₀ u₁) u‖ ≤ gt10DataNorm u₀ u₁ v₀ v₁ XB XL) ∧
    (∀ v ∈ uIcc v₀ v₁, ‖XL v‖ ≤ gt10DataNorm u₀ u₁ v₀ v₁ XB XL) ∧
    (∀ v ∈ uIcc v₀ v₁, ‖derivWithin XL (uIcc v₀ v₁) v‖ ≤ gt10DataNorm u₀ u₁ v₀ v₁ XB XL) := by
  have hk1 : (1 : WithTop ℕ∞) + 1 ≤ (k : WithTop ℕ∞) := by exact_mod_cast (by omega : 1 + 1 ≤ k)
  have hdB := hXB.derivWithin (uniqueDiffOn_uIcc_of_ne hu) hk1
  have hdL := hXL.derivWithin (uniqueDiffOn_uIcc_of_ne hv) hk1
  have c1 := (hXB.continuousOn).norm
  have c2 := (hdB.continuousOn).norm
  have c3 := (hXL.continuousOn).norm
  have c4 := (hdL.continuousOn).norm
  have b1 := (isCompact_uIcc (a := u₀) (b := u₁)).bddAbove_image c1
  have b2 := (isCompact_uIcc (a := u₀) (b := u₁)).bddAbove_image c2
  have b3 := (isCompact_uIcc (a := v₀) (b := v₁)).bddAbove_image c3
  have b4 := (isCompact_uIcc (a := v₀) (b := v₁)).bddAbove_image c4
  have hbdd : BddAbove (((fun u => ‖XB u‖) '' uIcc u₀ u₁) ∪
    ((fun u => ‖derivWithin XB (uIcc u₀ u₁) u‖) '' uIcc u₀ u₁) ∪
    ((fun v => ‖XL v‖) '' uIcc v₀ v₁) ∪
    ((fun v => ‖derivWithin XL (uIcc v₀ v₁) v‖) '' uIcc v₀ v₁)) :=
    ((b1.union b2).union b3).union b4
  have key : ∀ x, x ∈ (((fun u => ‖XB u‖) '' uIcc u₀ u₁) ∪
    ((fun u => ‖derivWithin XB (uIcc u₀ u₁) u‖) '' uIcc u₀ u₁) ∪
    ((fun v => ‖XL v‖) '' uIcc v₀ v₁) ∪
    ((fun v => ‖derivWithin XL (uIcc v₀ v₁) v‖) '' uIcc v₀ v₁)) →
      x ≤ gt10DataNorm u₀ u₁ v₀ v₁ XB XL := fun x hx => le_csSup hbdd hx
  have e1 : ∀ u ∈ uIcc u₀ u₁, ‖XB u‖ ≤ gt10DataNorm u₀ u₁ v₀ v₁ XB XL :=
    fun u hu' => key _ (Or.inl (Or.inl (Or.inl ⟨u,hu',rfl⟩)))
  refine ⟨(norm_nonneg _).trans (e1 u₀ left_mem_uIcc),e1,?_,?_,?_⟩
  · exact fun u hu' => key _ (Or.inl (Or.inl (Or.inr ⟨u,hu',rfl⟩)))
  · exact fun v hv' => key _ (Or.inl (Or.inr ⟨v,hv',rfl⟩))
  · exact fun v hv' => key _ (Or.inr ⟨v,hv',rfl⟩)

/-- The Goursat data package is derived from the Cᵏ regularity (k ≥ 2) and corner agreement. -/
lemma gt10_goursatData {u₀ u₁ v₀ v₁ : ℝ} {XB XL : ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) {k : ℕ} (hk : 2 ≤ k)
    (hXB : ContDiffOn ℝ k XB (uIcc u₀ u₁)) (hXL : ContDiffOn ℝ k XL (uIcc v₀ v₁))
    (hcorner : XB u₀ = XL v₀) :
    GoursatData u₀ u₁ v₀ v₁ XB (derivWithin XB (uIcc u₀ u₁))
      XL (derivWithin XL (uIcc v₀ v₁)) (gt10DataNorm u₀ u₁ v₀ v₁ XB XL) := by
  have hk1 : (1 : WithTop ℕ∞) + 1 ≤ (k : WithTop ℕ∞) := by exact_mod_cast (by omega : 1 + 1 ≤ k)
  have hk1' : (k : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hdB := hXB.derivWithin (uniqueDiffOn_uIcc_of_ne hu) hk1
  have hdL := hXL.derivWithin (uniqueDiffOn_uIcc_of_ne hv) hk1
  obtain ⟨-,-,f2,-,-⟩ := gt10DataNorm_facts hu hv hk hXB hXL
  exact ⟨fun u hu' => ((hXB.differentiableOn hk1' u hu').hasDerivWithinAt),
    fun v hv' => ((hXL.differentiableOn hk1' v hv').hasDerivWithinAt),
    hdB.continuousOn,hdL.continuousOn,hcorner,f2⟩

end CriticalCollapse.Gt10Fix169
