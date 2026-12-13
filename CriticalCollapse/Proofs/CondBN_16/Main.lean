module

public import CriticalCollapse.Proofs.B0ChainC.BackgroundSource
public import CriticalCollapse.Proofs.Skel.BN_05e
public import CriticalCollapse.Proofs.Skel.BN_10
public import CriticalCollapse.Proofs.Skel.BN_16

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.Cond

open Set

set_option linter.unusedVariables false in
/-- The audited BN-16 inputs already supply the common-radius estimate, endpoint
margins, and background regularity. The predecessor arguments record the graph
interface. The same constant works after restriction of the within-interval jets. -/
theorem BN_16_of_skel (h_BN_05e : Skel.BN_05e) (h_BN_10 : Skel.BN_10) : Skel.BN_16 := by
  unfold Skel.BN_16
  intro n _ Λ _ CE _ κ₁ uIn _ V₀ _ V₆ _ Ωb rb φb VSharp rIn I J φ₀
    hRadius hBackgroundEnd hBackgroundSmooth εFam _ K r φ T X Jε d hFamily hEstimate
  have hBackgroundDatum : RiiEps.backgroundConeData n uIn V₀ rb φb = φ₀ := rfl
  obtain ⟨C, hC, hBound⟩ := hEstimate
  rw [hBackgroundDatum] at hBound
  refine ⟨C, hC, ?_⟩
  intro ε hε i hi ρ hρ
  obtain ⟨hFamilyEnd, hFamilySmooth⟩ := hFamily ε hε
  have hSubFamily : I ⊆ Jε ε := Icc_subset_Icc_right hFamilyEnd.le
  have hSubBackground : I ⊆ J := Icc_subset_Icc_right hBackgroundEnd.le
  have hUnique : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hRadius
  have hi3 : (i : WithTop ℕ∞) ≤ 3 := by
    exact_mod_cast hi.trans (by decide : 2 ≤ 3)
  simp only [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hSubFamily hUnique (uniqueDiffOn_Icc (hRadius.trans hFamilyEnd))
      (hFamilySmooth.of_le hi3) hρ,
    iteratedFDerivWithin_subset hSubBackground hUnique
      (uniqueDiffOn_Icc (hRadius.trans hBackgroundEnd)) (hBackgroundSmooth.of_le hi3) hρ]
  exact (hBound ε hε).2 ρ (hSubFamily hρ) i hi

end CriticalCollapse.Cond
