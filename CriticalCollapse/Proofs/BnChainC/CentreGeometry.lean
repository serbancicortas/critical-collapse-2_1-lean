module

public import Mathlib
public import CriticalCollapse.Model.DomainOfDependence

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainC

open Set

/-- Graph node BN-21, cutoff estimate: the C0 radius difference and the fixed background gap
give W0 < 2 r_in after the epsilon threshold is reduced. -/
theorem bn21_cutoff_margin {rE rBg rIn gap error : ℝ}
    (hgap : rBg+gap ≤ rIn) (hdiff : |rE-rBg| ≤ error)
    (hsmall : error < gap) : 2*rE < 2*rIn := by
  have he := (abs_le.mp hdiff).2
  linarith

/-- Graph node BN-21, model-gauge centre classification
: the increasing radial map orders
Wc and W0, every later centre point is in the forward region, and
the ingoing rays from the exterior cone reach exactly Gamma3,
including the top vertex. This is the complete geometric argument
from the actual monotonicity, radius margin and C0-error inputs. -/
theorem bn21_centre_classification {uIn uEps x₀ xSharp rIn : ℝ}
    {G : ℝ → ℝ}
    (hu : uIn < uEps) (hzero : uEps < x₀) (hsharp : x₀ < xSharp)
    (hG : StrictMonoOn G (Icc uIn xSharp))
    (hcont : ContinuousOn G (Icc uIn xSharp))
    (hvertex : G uIn=0) (hmargin : G x₀ < 2*rIn)
    (hreach : 2*rIn ≤ G xSharp) :
    (0 < G uEps ∧ G uEps < G x₀ ∧ G x₀ < 2*rIn) ∧
      (∀ t ∈ Icc 0 (2*rIn), G uEps < t →
        (t,t) ∈ {p : ℝ × ℝ | G uEps ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ G xSharp}) ∧
      {p : ℝ × ℝ | ∃ t ∈ Icc 0 (2*rIn), p=(t,t) ∧
          ∃ ξ ∈ Icc x₀ xSharp, G ξ=t} =
        {p : ℝ × ℝ | p.1=p.2 ∧ G x₀ ≤ p.1 ∧ p.1 ≤ 2*rIn} := by
  have hUs : uIn < xSharp := hu.trans (hzero.trans hsharp)
  have hU : uEps ∈ Icc uIn xSharp := ⟨hu.le,(hzero.trans hsharp).le⟩
  have h0 : x₀ ∈ Icc uIn xSharp := ⟨(hu.trans hzero).le,hsharp.le⟩
  have hS : xSharp ∈ Icc uIn xSharp := ⟨hUs.le,le_rfl⟩
  have hWc : 0 < G uEps := by
    rw [← hvertex]
    exact hG ⟨le_rfl,hUs.le⟩ hU hu
  have hW0 : G uEps < G x₀ := hG hU h0 hzero
  refine ⟨⟨hWc,hW0,hmargin⟩, ?_, ?_⟩
  · intro t ht htc
    exact ⟨htc.le,le_rfl,ht.2.trans hreach⟩
  · ext p
    constructor
    · rintro ⟨t,ht,rfl,ξ,hξ,he⟩
      refine ⟨rfl,?_,ht.2⟩
      rw [← he]
      exact hG.monotoneOn h0 ⟨h0.1.trans hξ.1,hξ.2⟩ hξ.1
    · intro hp
      have ht0 : 0 ≤ p.1 := (hWc.trans hW0).le.trans hp.2.1
      have hξ := intermediate_value_Icc hsharp.le
        (hcont.mono (Icc_subset_Icc h0.1 le_rfl))
        (show p.1 ∈ Icc (G x₀) (G xSharp) from ⟨hp.2.1,hp.2.2.trans hreach⟩)
      obtain ⟨ξ,hξ,he⟩ := hξ
      exact ⟨p.1,⟨ht0,hp.2.2⟩,Prod.ext rfl hp.1.symm,ξ,hξ,he⟩

end CriticalCollapse.BnChainC
