module

public import CriticalCollapse.Proofs.BpChainB.BackgroundSource

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BpChainB
open Set Filter Topology Model2 Bpx292 Geom MeasureTheory

/-- Graph node BP-PLAM,: the source region
is a relative past set and lies in P; its definition has no perturbed-domain
argument. The complete blueshift conclusion is proved internally. -/
theorem bpPlam_source {p : ℕ} (hp : 2 ≤ p) {Λ RSource vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*RSource)) {datum : ℝ → ℝ}
    {DBase : Set (ℝ × ℝ)} {OBase rBase phiBase : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ RSource datum DBase OBase rBase phiBase)
    (hD0 : DBase = {q ∈ domainOfDependence RSource | q.1 < vStar})
    (hNotrap : ∀ q ∈ DBase, 0 < partialV DBase rBase q)
    (hBlowup : Tendsto (fun t => phiBase (t,t)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun t => hawkingMass Λ DBase OBase rBase (t,vStar))
      (𝓝[<] vStar) (𝓝 1))
    {lam epsPrime vp v0 : ℝ} (hlam : lam ≠ 0)
    (heps0 : 0 < epsPrime)
    (heps : epsPrime ≤ backgroundEps5 (-Λ) (barO rBase vStar OBase (-vStar,0)))
    (hvp0 : 0 < vp) (hvp : vp ≤ v0) (hv01 : v0 ≤ 1) :
    let E := Ico (-vStar) 0 ×ˢ Icc 0 (2*RSource-vStar)
    let O := barO rBase vStar OBase
    let r := barPull rBase vStar rBase
    let A := O (-vStar,0)
    let L := -Λ
    let u0 := -vStar
    let gamma := fun u => Model2.renormLapse E O r (u,0)
    let b := fun u => coneB L u0 E O r (u,0)
    let s := coneS L u0 E O r
    let x := coneX u0 E O r
    (∀ q ∈ perturbationRegion p u0 lam epsPrime vp b gamma s,
      ∀ t : ℝ × ℝ, u0 ≤ t.1 → t.1 ≤ q.1 → 0 ≤ t.2 → t.2 ≤ q.2 →
        t ∈ perturbationRegion p u0 lam epsPrime vp b gamma s) ∧
    perturbationRegion p u0 lam epsPrime vp b gamma s ⊆
      backgroundRegion u0 v0 (backgroundEps5 L A) s := by
  exact bpPlam_of_inputs hp hlam heps0 heps hvp0 hvp hv01
    (barO rBase vStar OBase) (barPull rBase vStar rBase)
    (bpBs_full_source hΛ hvStar hm0 hD0 hNotrap hBlowup hMass)

end CriticalCollapse.BpChainB
