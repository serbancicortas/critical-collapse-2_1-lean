module

public import CriticalCollapse.Proofs.B03265.CornerRadiusClass
public import CriticalCollapse.Proofs.B03265.CornerOrderTwoActual

@[expose] public section
namespace CriticalCollapse.B03265
open Defs146

/-- Graph node BNC09-03, common transport width: one positive width depending on the bootstrap size
`K₁` suffices for both the corrected order-one Lemma K cutoff
and the actual AXC2b order-two cutoff, uniformly for `N≤4K₁`. -/
theorem bnc0903_uniformTransportWidth (K : ℝ) (hK : 0 ≤ K) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℝ, 0 ≤ N → N ≤ 4*K →
      4*N*η ≤ 27/1000 ∧ η ≤ axc2bEta2 (1/2) (2*N) := by
  let η := min ((27/1000:ℝ)/(16*K+1)) (axc2bEta2 (1/2) (8*K))
  have hden : 0 < 16*K+1 := by positivity
  have hη : 0 < η := by
    dsimp only [η,axc2bEta2]
    apply lt_min (div_pos (by norm_num) hden)
    positivity
  refine ⟨η,hη,?_⟩
  intro N hN hNK
  exact ⟨bnc0903_orderOne_uniformCutoff hK hN hNK hη.le (min_le_left _ _),
    bnc0903_orderTwo_uniformCutoff hK hN hNK (min_le_right _ _)⟩

end CriticalCollapse.B03265
