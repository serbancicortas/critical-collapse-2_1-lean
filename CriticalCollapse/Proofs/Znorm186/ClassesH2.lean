module

public import CriticalCollapse.Proofs.Znorm186.H2FixedPoint
public import CriticalCollapse.Proofs.Znorm186.JetNorm

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 Loc4 Loc4b Flat GtCt14
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3X-H2: exact-order classical
within-domain derivatives are continuous on the closed domain. -/
theorem flatWord_continuousOn {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (w : List Bool) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ w.length f D) :
    ContinuousOn (flatWordDerivative D w f) D := by
  induction w generalizing f with
  | nil => exact hf.continuousOn
  | cons b w ih =>
    have hf' : ContDiffOn ℝ (w.length+1 : ℕ) f D := by simpa using hf
    have ht := ih (GC3.pd_contDiffOn hD hf' b)
    cases b <;> exact ht

/-- Graph node C3X-H2: on a compact classical
domain, a finite top Z seminorm gives membership of every top word in Z. -/
theorem word_mem_zClass_of_zTop {D : Set (ℝ × ℝ)} (hcompact : IsCompact D)
    (hD : UniqueDiffOn ℝ D) {α : ℝ} (w : List Bool) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ w.length f D) (hz : zTop w.length α D f < ⊤) :
    flatWordDerivative D w f ∈ zClassSet α D := by
  have hc := flatWord_continuousOn hD w hf
  obtain ⟨M,hM⟩ := hcompact.exists_bound_of_continuousOn hc
  have hs : supNorm D (flatWordDerivative D w f) < ⊤ := by
    apply lt_of_le_of_lt (supNorm_le_ofReal (fun p hp => by simpa only [Real.norm_eq_abs] using hM p hp))
    exact ENNReal.ofReal_lt_top
  exact ⟨hc, ENNReal.add_lt_top.mpr ⟨hs,(word_zSemi_le_zTop D α w f).trans_lt hz⟩⟩

/-- Graph node C3X-H2: every actual solution
has its radius order-three and lapse order-two derivatives in the exact Z class,
and its scalar lies in the classical X-alpha carrier on the translated domain. -/
theorem c3xH2_classes {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 2 F (Icc t₀ (t₀+δ))) < ⊤)
    (hwidth : δ ≤ deltaH2 Λ α (kappa2 t₀ δ F))
    (hX : X ∈ classUJ Λ F t₀ δ) :
    (∀ w : List Bool, w.length = 3 → flatWordDerivative (deltaJ t₀ δ) w X.1 ∈ zClassSet α (deltaJ t₀ δ)) ∧
    (∀ w : List Bool, w.length = 2 → flatWordDerivative (deltaJ t₀ δ) w X.2.1 ∈ zClassSet α (deltaJ t₀ δ)) ∧
    ContDiffOn ℝ 2 X.2.2 (deltaJ t₀ δ) ∧
    BddAbove (fieldCkSet 2 (deltaJ t₀ δ) X.2.2) ∧
    BddAbove (fieldHolderSet 2 (α-1/2) (deltaJ t₀ δ) X.2.2) ∧
    BddAbove (fieldWeightedSet 2 α (deltaJ t₀ δ) X.2.2) := by
  let D := deltaJ t₀ δ
  let C := z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
  have hc := isCompact_deltaJ t₀ δ
  have hu := uniqueDiffOn_deltaJ t₀ hδ
  have hZ := c3xH2_solutionBound hΛ hα hα1 hδ hF hFH hwidth hX
  have hfin : zTwo α D X < ⊤ := lt_of_le_of_lt hZ ENNReal.ofReal_lt_top
  have hr : zTop 3 α D X.1 < ⊤ := (le_self_add.trans le_self_add).trans_lt hfin
  have hω : zTop 2 α D X.2.1 < ⊤ := (le_add_self.trans le_self_add).trans_lt hfin
  have hφ : zTop 2 α D X.2.2 ≤ ENNReal.ofReal C := le_add_self.trans hZ
  have hκ0 : 0 ≤ kappa2 t₀ δ F := le_trans zero_le_one (le_max_left _ _)
  have hη0 : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
  have hlower0 : 0 ≤ smallL2 Λ (kappa2 t₀ δ F) := (smallL2_pos _ _).le
  have hC0 : 0 ≤ C := by
    have hCA : 0 ≤ cA α := by dsimp [cA]; positivity
    dsimp [C,z2Star]
    positivity
  have hsem := fieldSemis_le_zTop hu hX.2.2.1 hC0 hφ
  refine ⟨?_,?_,hX.2.2.1,Loc4Tame157.bddAbove_fieldCkSet hc hu hX.2.2.1,hsem.1,hsem.2.1⟩
  · intro w hw
    apply word_mem_zClass_of_zTop hc hu w
    · simpa [hw] using hX.1
    · simpa only [hw] using hr
  · intro w hw
    apply word_mem_zClass_of_zTop hc hu w
    · simpa [hw] using hX.2.1
    · simpa only [hw] using hω

end CriticalCollapse.Znorm186
