module

public import CriticalCollapse.Proofs.BpChainB.BackgroundSource
public import CriticalCollapse.Proofs.BpChainB.LandedEdge

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BpChainB
open Set Filter Topology Model2 Bpx292 Geom MeasureTheory

/-- Graph node BP-PERT-a#edge-identities,:
all K1-K4, G0' and E0 on the actual chart, with every predecessor instantiated. -/
theorem bpPertA_edgeIdentities_source {p : ℕ} (hp : 2 ≤ p) {Λ RSource vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*RSource)) {datum : ℝ → ℝ}
    {DBase : Set (ℝ × ℝ)} {OBase rBase phiBase : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ RSource datum DBase OBase rBase phiBase)
    (hD0 : DBase = {q ∈ domainOfDependence RSource | q.1 < vStar})
    (hNotrap : ∀ q ∈ DBase, 0 < partialV DBase rBase q)
    (hBlowup : Tendsto (fun t => phiBase (t,t)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun t => hawkingMass Λ DBase OBase rBase (t,vStar))
      (𝓝[<] vStar) (𝓝 1)) :
    ∀ {lam : ℝ} {DActual : Set (ℝ × ℝ)}
      {OActual rActual phiActual : ℝ × ℝ → ℝ}
      (hm : IsMaximalDevelopment 3 Λ RSource
        (BpChainC.General.phiLam p datum vStar lam) DActual OActual rActual phiActual),
    ∀
    {uTop vTop: ℝ}
    (huTop : uTop ∈ Ico (-vStar) 0)
    (hvTop : 0 ≤ vTop)
    (hv1 : vTop ≤ (2*RSource-vStar))
    (hRD : Icc (-vStar) uTop ×ˢ Icc 0 vTop ⊆ (barD rBase vStar (DActual ∩ {q | q.1 < vStar})))
    (hH1 : ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 vTop, 0 < partialV (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rActual) q)
    (hH2 : ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 vTop,
      (∫ t in (0 : ℝ)..q.2, (renormDvPhi (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rActual) (barPull rBase vStar phiActual) (q.1,t) - renormDvPhi (Ico (-vStar) 0 ×ˢ Icc 0 (2*RSource-vStar)) (barPull rBase vStar rBase) (barPull rBase vStar phiBase) (q.1,t)) ^ 2) ≤
        100 * lam ^ 2 * q.2 ^ (2 * p + 1) * Real.exp (2 * coneB (-Λ) (-vStar) (Ico (-vStar) 0 ×ˢ Icc 0 (2*RSource-vStar)) (barO rBase vStar OBase) (barPull rBase vStar rBase) (q.1,0))),
    let E := Ico (-vStar) 0 ×ˢ Icc 0 (2*RSource-vStar)
    let R := Icc (-vStar) uTop ×ˢ Icc 0 vTop
    let g0 := renormLapse E (barO rBase vStar OBase) (barPull rBase vStar rBase)
    let gl := renormLapse (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barO rBase vStar OActual) (barPull rBase vStar rActual)
    let theta0 := renormDvPhi E (barPull rBase vStar rBase) (barPull rBase vStar phiBase)
    let thetal := renormDvPhi (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rActual) (barPull rBase vStar phiActual)
    let gamma := fun u => g0 (u,0)
    let b := fun u => coneB (-Λ) (-vStar) E (barO rBase vStar OBase) (barPull rBase vStar rBase) (u,0)
    let bl := coneB (-Λ) (-vStar) (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barO rBase vStar OActual) (barPull rBase vStar rActual)
    let s := coneS (-Λ) (-vStar) E (barO rBase vStar OBase) (barPull rBase vStar rBase)
    ∀ q ∈ R,
      (b q.1 ≤ bl q ∧ b q.1 ≤ coneB (-Λ) (-vStar) E (barO rBase vStar OBase) (barPull rBase vStar rBase) q) ∧
      |q.1| / 2 ≤ (barPull rBase vStar rActual) q ∧ gamma q.1 ≤ gl q ∧
      (∫ t in (0 : ℝ)..q.2, |thetal (q.1,t) - theta0 (q.1,t)|) ≤
        10 * |lam| * q.2 ^ (p + 1) * Real.exp (b q.1) ∧
      (partialV (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rActual) q = (1 / 2) * Real.exp (-bl q) ∧
        partialV (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rActual) q ≤ (1 / 2) * Real.exp (-b q.1)) ∧
      partialU (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rActual) (q.1,0) = partialU E (barPull rBase vStar rBase) (q.1,0) := by
  have hbs := bpBs_full_source hΛ hvStar hm0 hD0 hNotrap hBlowup hMass
  intro lam DActual OActual rActual phiActual hm
  dsimp only
  intro uTop vTop huTop hvTop hv1 hRD hH1 hH2
  exact bpPertA_edgeIdentities_landed_of_inputs hp hΛ hvStar hm0 hD0 hm
    huTop hvTop hv1 hRD hH1 hH2 hbs

end CriticalCollapse.BpChainB
