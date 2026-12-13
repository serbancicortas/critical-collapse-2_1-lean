module

public import CriticalCollapse.Proofs.Skel.O2_C2w
public import CriticalCollapse.Proofs.Skel.RR_64_C2w
import CriticalCollapse.Proofs.FrontierW82.FirstStripEnergy
import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract

@[expose] public section

namespace CriticalCollapse.Cond

set_option autoImplicit false

/-- Use the O2 cutoffs and the supplied weak estimates, bounding the
common-chart minimum by its first weight. -/
theorem RR_64_C2w_of_skel (h_O2_C2w : Skel.O2_C2w) : Skel.RR_64_C2w := by
  intro n hn Λ hΛ c α
  obtain ⟨η₀, hη₀, hη₀max, hcutoffs⟩ := h_O2_C2w n hn Λ hΛ
  refine ⟨η₀, hη₀, hη₀max, ?_⟩
  intro η hη θ B hB Cb₁ hCb₁ Cb₂ hCb₂ Cw hCw
  obtain ⟨_, _, U, hU, E, hE, hEmax, _⟩ :=
    hcutoffs η hη B hB 1 zero_lt_one Cb₁ hCb₁ Cb₂ hCb₂
  refine ⟨Cw, hCw, U, hU, E, hE, hEmax, ?_⟩
  have hθ : 0 < θ := div_pos hη.1 (by positivity)
  intro uIn _ V₀ _ Ωb rb φb _ _ ε hε d m S D Ω r De Ωe re φe _ _
    γ γe dv dve Φ X Y lapseWeight _ _ hweak p hp
  obtain ⟨hlapse, hradius⟩ := hweak p hp
  have hεpos : 0 < ε := hε.1
  have hscale : 0 ≤ Cw * θ⁻¹ * ε * (X p.1 + Y p.2) := by positivity
  exact ⟨hlapse, hradius.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hscale)⟩

end CriticalCollapse.Cond
