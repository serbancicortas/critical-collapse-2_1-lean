module

public import CriticalCollapse.Proofs.NonColl.IncomingEqualRadius

@[expose] public section

namespace CriticalCollapse.NonColl

open Set

/-- The lower-chart partner clause of Proposition 6.2 (Frz6, M4).
With increasing area radius and a regular centre on both cones, every
point on the closed lower perturbed cone has a unique partner in the
negative part of the background cone precisely when the lower
perturbed endpoint lies strictly below the background zero-ray radius. -/
theorem mainNoncollapsingProposition_lowerInteriorPartners_iff
    {a s a₀ : ℝ} {R R₀ : ℝ → ℝ}
    (has : a ≤ s) (ha₀ : a₀ < 0)
    (hR : MonotoneOn R (Icc a s)) (hRa : R a = 0)
    (hR₀ : StrictMonoOn R₀ (Icc a₀ 0))
    (hR₀continuity : ContinuousOn R₀ (Icc a₀ 0)) (hR₀a : R₀ a₀ = 0) :
    (∀ v ∈ Icc a s, ∃! V, V ∈ Ico a₀ 0 ∧ R v = R₀ V) ↔ R s < R₀ 0 := by
  have hs : s ∈ Icc a s := ⟨has,le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc a₀ 0 := ⟨ha₀.le,le_rfl⟩
  constructor
  · intro h
    obtain ⟨V,⟨hV,hEq⟩,_⟩ := h s hs
    exact hEq.trans_lt (hR₀ ⟨hV.1,hV.2.le⟩ h0 hV.2)
  · intro hEnd v hv
    have hLo : 0 ≤ R v := hRa ▸ hR ⟨le_rfl,has⟩ hv hv.1
    have hHi : R v < R₀ 0 := (hR hv hs hv.2).trans_lt hEnd
    have hImage : R₀ '' Icc a₀ 0 = Icc 0 (R₀ 0) := by
      rw [hR₀continuity.image_Icc_of_monotoneOn ha₀.le hR₀.monotoneOn, hR₀a]
    obtain ⟨V,hV,hEq⟩ := hImage.symm ▸ (show R v ∈ Icc 0 (R₀ 0) from ⟨hLo,hHi.le⟩)
    have hVneg : V < 0 := lt_of_le_of_ne hV.2 (fun h => hHi.ne (hEq.symm.trans (congrArg R₀ h)))
    exact ⟨V,⟨⟨hV.1,hVneg⟩,hEq.symm⟩,
      fun W hW => hR₀.injOn ⟨hW.1.1,hW.1.2.le⟩ hV (hW.2.symm.trans hEq.symm)⟩

end CriticalCollapse.NonColl
