module

public import CriticalCollapse.Proofs.BpChainC.GeneralCurveAnalysis
public import CriticalCollapse.Proofs.Bpx292.Family
public import CriticalCollapse.Proofs.BpChainC.CurveBackground

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Bpx292

/--: the source affine family for integer p,
with cutoff rhoStar = vStar/2 and the landed integral profile. -/
noncomputable def phiLam (p : ℕ) (φ₀ : ℝ → ℝ) (vStar lam x : ℝ) : ℝ :=
  φ₀ x + lam * Chi.profile p (vStar/2) x

/--: the source region on the actual bar fields,
with all three defining inequalities and the general integer exponent p. -/
noncomputable def perturbedRegion (p : ℕ) (Λ : ℝ) (r0 : ℝ × ℝ → ℝ) (vStar : ℝ)
    (D₀ : Set (ℝ × ℝ)) (Ω0 : ℝ × ℝ → ℝ) (lam epsPrime v0Prime : ℝ) : Set (ℝ × ℝ) :=
  BpChainB.perturbationRegion p (-vStar) lam epsPrime v0Prime
    (fun u => barB Λ r0 vStar D₀ Ω0 r0 (u,0))
    (fun u => barG r0 vStar D₀ Ω0 r0 (u,0)) (barS Λ r0 vStar D₀ Ω0 r0)

/--: the positive p-th root defining vSharp,
evaluated on the actual background bar lapse and blueshift. -/
noncomputable def sourceVSharp (p : ℕ) (Λ : ℝ) (r0 : ℝ × ℝ → ℝ) (vStar : ℝ)
    (D₀ : Set (ℝ × ℝ)) (Ω0 : ℝ × ℝ → ℝ) (lam : ℝ) : ℝ → ℝ :=
  curveHeight p lam (fun u => barB Λ r0 vStar D₀ Ω0 r0 (u,0))
    (fun u => barG r0 vStar D₀ Ω0 r0 (u,0))

end CriticalCollapse.BpChainC.General
