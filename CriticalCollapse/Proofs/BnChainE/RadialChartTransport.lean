module

public import CriticalCollapse.Proofs.BnChainE.MovingCone

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainE

open Set Filter Topology

/-- Graph node BND-THMp, identification
of the area-radius datum under a change of outgoing coordinate.
Each inverse is taken on its own source segment. The common range
may include endpoints of either segment. -/
theorem bndThmp_radial_datum_reparam
    {I J A : Set ℝ} {χ rI rJ φI φJ : ℝ → ℝ}
    (hχ : MapsTo χ I J) (hrI : SurjOn rI I A) (hrJ : InjOn rJ J)
    (hr : EqOn (rJ ∘ χ) rI I) (hφ : EqOn (φJ ∘ χ) φI I) :
    EqOn (φJ ∘ Function.invFunOn rJ J) (φI ∘ Function.invFunOn rI I) A := by
  intro ρ hρ
  have hi := hrI.mapsTo_invFunOn hρ
  have hval := hrI.rightInvOn_invFunOn hρ
  have hj := hχ hi
  have hρJ : rJ (χ (Function.invFunOn rI I ρ)) = ρ := (hr hi).trans hval
  obtain ⟨hj', hval'⟩ := Function.invFunOn_pos ⟨_,hj,hρJ⟩
  have he := hrJ hj' hj (hval'.trans hρJ.symm)
  exact (congrArg φJ he).trans (hφ hi)

/-- Graph node BND-THMp, local chart
transport for the parameter-limit conclusion. A chart comparison on
the common radial interval at the reference parameter and eventually
along the family suffices to transfer the C² norm limit, including
the within-domain derivatives at the endpoints. -/
theorem bndThmp_congr_radial_limit {R ε₀ : ℝ} {L : Filter ℝ}
    {d d' : ℝ → ℝ → ℝ}
    (href : EqOn (d ε₀) (d' ε₀) (Icc 0 R))
    (hdata : ∀ᶠ ε in L, EqOn (d ε) (d' ε) (Icc 0 R))
    (hlim : Tendsto (fun ε => YClass.ckNorm 2 R (d ε - d ε₀)) L (𝓝 0)) :
    Tendsto (fun ε => YClass.ckNorm 2 R (d' ε - d' ε₀)) L (𝓝 0) := by
  apply hlim.congr'
  filter_upwards [hdata] with ε hε
  apply bnc07_ckNorm_congr
  intro ρ hρ
  exact congrArg₂ (· - ·) (hε hρ) (href hρ)

end CriticalCollapse.BnChainE
