module

public import CriticalCollapse.Proofs.Bpx292.Bar
public import CriticalCollapse.Proofs.BpChainB.Smallness

@[expose] public section
namespace CriticalCollapse.BpChainC

/--: the background cutoff epsilon_5,
with the corner lapse evaluated on the actual background bar fields. -/
noncomputable def sourceEps5 (Λ vStar : ℝ) (r0 Ω0 : ℝ × ℝ → ℝ) : ℝ :=
  BpChainB.backgroundEps5 (-Λ) (Bpx292.barO r0 vStar Ω0 (-vStar,0))

/--: the source background width v_0,
where vGamma is the fixed outgoing-cone continuity width. -/
noncomputable def sourceV0 (Λ R vStar : ℝ) (r0 Ω0 : ℝ × ℝ → ℝ) (vGamma : ℝ) : ℝ :=
  BpChainB.backgroundV0 (-Λ) vStar (Bpx292.barO r0 vStar Ω0 (-vStar,0)) (2*R-vStar) vGamma

/--, (5.3): the exact perturbation width,
formed before lambda and independent of lambda and the perturbed development. -/
noncomputable def sourceV0Prime (Λ R vStar : ℝ) (r0 Ω0 : ℝ × ℝ → ℝ) (vGamma : ℝ) : ℝ :=
  BpChainB.v0Prime 5 (-Λ) vStar (Bpx292.barO r0 vStar Ω0 (-vStar,0))
    (sourceV0 Λ R vStar r0 Ω0 vGamma)

end CriticalCollapse.BpChainC
