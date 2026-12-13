module

public import CriticalCollapse.Proofs.B0ChainA.StationaryRows

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 Elem

/-- Graph nodes B0-HYP51, B0-JET and B0-SOL (BRANCH-ZERO L.197-220):
continuous REG41 extensions of the SAME interior field agree on the entire
Region II union cone, including the initial endpoint. This identifies the
witnesses selected independently by source consumers. -/
theorem reg41_extension_unique {n : ℕ} (hn : 1 ≤ n) {Λ uIn : ℝ} (hΛ : Λ < 0)
    {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn))
    (hg : ContinuousOn g (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn))
    (he : EqOn f g (toUV n '' B0.regionII n Λ uIn)) :
    EqOn f g (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) := by
  intro p hp
  rcases hp with hp | hp
  · exact he hp
  · rcases p with ⟨u,V⟩
    obtain ⟨hu,hu0,hV⟩ := hp
    change V = 0 at hV
    subst V
    have htF := hyp51_slice_tendsto hn hΛ ⟨hu,hu0⟩ hf
    have htG := hyp51_slice_tendsto hn hΛ ⟨hu,hu0⟩ hg
    have heV : (fun V => f (u,V)) =ᶠ[𝓝[<] 0] (fun V => g (u,V)) := by
      filter_upwards [(eventually_gt_nhds (b0Vchart_neg (b0vC_neg n hΛ hu0))).filter_mono
        nhdsWithin_le_nhds,self_mem_nhdsWithin] with V hV hV0
      exact he ((reg41_region_iff hn hΛ).2 ⟨hu,hu0,hV.le,hV0⟩)
    exact tendsto_nhds_unique htF (htG.congr' heV.symm)

end CriticalCollapse.B0ChainA
