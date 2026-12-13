module

public import CriticalCollapse.Proofs.BpChainB.BackgroundSource
public import CriticalCollapse.Proofs.BpChainB.LandedRefined

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BpChainB
open Set Filter Topology Model2 Bpx292 Geom MeasureTheory

/-- Graph node BP-PERT-a: complete
source conclusion with all predecessors proved internally. The source corner
width is chosen from the standing background before lambda and its maximal
development. The source constants retain their explicit parameter scope. -/
theorem bpPertA_source {Λ RSource vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*RSource)) {datum : ℝ → ℝ}
    {DBase : Set (ℝ × ℝ)} {OBase rBase phiBase : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ RSource datum DBase OBase rBase phiBase)
    (hD0 : DBase = {q ∈ domainOfDependence RSource | q.1 < vStar})
    (hNotrap : ∀ q ∈ DBase, 0 < partialV DBase rBase q)
    (hBlowup : Tendsto (fun t => phiBase (t,t)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun t => hawkingMass Λ DBase OBase rBase (t,vStar))
      (𝓝[<] vStar) (𝓝 1)) :
    ∃ vGamma : ℝ, 0 < vGamma ∧
    ∀ {p : ℕ} (hp : 2 ≤ p) {lam : ℝ} {DActual : Set (ℝ × ℝ)}
      {OActual rActual phiActual : ℝ × ℝ → ℝ}
      (hm : IsMaximalDevelopment 3 Λ RSource
        (BpChainC.General.phiLam p datum vStar lam) DActual OActual rActual phiActual),
    ∀
    {uTop vTop epsPrime vp: ℝ}
    (huTop : uTop ∈ Ico (-vStar) 0)
    (hvTop : 0 ≤ vTop)
    (hv1 : vTop ≤ (2*RSource-vStar))
    (hvp : vp ≤ (BpChainC.sourceV0 Λ RSource vStar rBase OBase vGamma))
    (heps : epsPrime ∈ Icc 0 1)
    (heps5 : epsPrime ≤ backgroundEps5 (-Λ) (barO rBase vStar OBase (-vStar,0)))
    (hS8 : 330000*(-Λ)*(barO rBase vStar OBase (-vStar,0))*|(-vStar)| *vp ≤ 1)
    (hRD : Icc (-vStar) uTop ×ˢ Icc 0 vTop ⊆ (barD rBase vStar (DActual ∩ {q | q.1 < vStar}))),
    let E := Ico (-vStar) 0 ×ˢ Icc 0 (2*RSource-vStar)
    let R := Icc (-vStar) uTop ×ˢ Icc 0 vTop
    let U := |(-vStar)|
    let g0 := renormLapse E (barO rBase vStar OBase) (barPull rBase vStar rBase)
    let gl := renormLapse (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barO rBase vStar OActual) (barPull rBase vStar rActual)
    let theta0 := renormDvPhi E (barPull rBase vStar rBase) (barPull rBase vStar phiBase)
    let thetal := renormDvPhi (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rActual) (barPull rBase vStar phiActual)
    let gamma := fun u => g0 (u,0)
    let b := fun u => coneB (-Λ) (-vStar) E (barO rBase vStar OBase) (barPull rBase vStar rBase) (u,0)
    let bl := coneB (-Λ) (-vStar) (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barO rBase vStar OActual) (barPull rBase vStar rActual)
    let s := coneS (-Λ) (-vStar) E (barO rBase vStar OBase) (barPull rBase vStar rBase)
    let x := coneX (-vStar) E (barO rBase vStar OBase) (barPull rBase vStar rBase)
    let Theta := thetaIntegralDifference E (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rBase) (barPull rBase vStar phiBase) (barPull rBase vStar rActual) (barPull rBase vStar phiActual)
    let P := backgroundRegion (-vStar) (BpChainC.sourceV0 Λ RSource vStar rBase OBase vGamma) (backgroundEps5 (-Λ) (barO rBase vStar OBase (-vStar,0))) s
    let Pl := perturbationRegion p (-vStar) lam epsPrime vp b gamma s
    ∀ (hRPl : R ⊆ Pl)
      (hH1 : ∀ q ∈ R, 0 < partialV (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rActual) q)
      (hH2 : ∀ q ∈ R, (∫ t in (0 : ℝ)..q.2, (thetal (q.1,t)-theta0 (q.1,t))^2) ≤
        100*lam^2*q.2^(2*p+1)*Real.exp (2*b q.1))
      (hH3 : ∀ q ∈ R, gl q ≤ 2*gamma q.1 ∧ |partialU (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rActual) q| ≤ 1),
    ∀ q ∈ R,
      |partialV (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rActual) q - partialV E (barPull rBase vStar rBase) q| ≤
        M1 (-Λ) * |lam| * q.2 ^ (p + 1) * Real.exp (-b q.1) * x q.1 + 200 * lam ^ 2 * q.2 ^ (2 * p + 1) ∧
      (|gl q - g0 q| ≤ 2 * gamma q.1 * Theta q ∧
        Theta q ≤ 2100 * Real.sqrt (-Λ) * |lam| * q.2 ^ (p + 1) * Real.sqrt (|q.1| * gamma q.1) +
          100 * lam ^ 2 * q.2 ^ (2 * p + 1) * Real.exp (b q.1)) ∧
      |(barPull rBase vStar rActual) q - (barPull rBase vStar rBase) q| ≤
        M1 (-Λ) * |lam| * q.2 ^ (p + 2) * Real.exp (-b q.1) * x q.1 + 200 * lam ^ 2 * q.2 ^ (2 * p + 2) ∧
      |partialU (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar rActual) q - partialU E (barPull rBase vStar rBase) q| ≤
        K41 (-Λ) U (barO rBase vStar OBase (-vStar,0)) * |lam| * q.2 ^ (p + 1) * Real.exp (-b q.1 / 2) * |q.1| ^ (1 / 2 : ℝ) * gamma q.1 +
          K42 (-Λ) U * lam ^ 2 * q.2 ^ (2 * p + 1) * gamma q.1 ∧
      |Real.sqrt ((barPull rBase vStar rActual) q) * partialU (barD rBase vStar (DActual ∩ {q | q.1 < vStar})) (barPull rBase vStar phiActual) q - Real.sqrt ((barPull rBase vStar rBase) q) * partialU E (barPull rBase vStar phiBase) q| ≤
        K5 (-Λ) U (barO rBase vStar OBase (-vStar,0)) * |lam| * |q.1|⁻¹ * q.2 ^ (p + 1) ∧
      Real.exp (-b q.1) * |(barPull rBase vStar rActual) q * gl q - (barPull rBase vStar rBase) q * g0 q| ≤
        2 * M1 (-Λ) * |lam| * q.2 ^ (p + 2) * gamma q.1 * Real.exp (-2 * b q.1) * x q.1 +
        400 * lam ^ 2 * q.2 ^ (2 * p + 2) * gamma q.1 * Real.exp (-b q.1) +
        4200 * Real.sqrt (-Λ) * |lam| * q.2 ^ (p + 1) * Real.exp (-b q.1) *
          (|q.1| * gamma q.1) ^ (3 / 2 : ℝ) +
        200 * lam ^ 2 * q.2 ^ (2 * p + 1) * |q.1| * gamma q.1 := by
  have hbs := bpBs_full_source hΛ hvStar hm0 hD0 hNotrap hBlowup hMass
  obtain ⟨vGamma,hvGamma,hbg⟩ :=
    bpBg_full_source hΛ hvStar hm0 hD0 hNotrap hBlowup hMass
  refine ⟨vGamma,hvGamma,?_⟩
  intro p hp lam DActual OActual rActual phiActual hm
  dsimp only
  intro uTop vTop epsPrime vp huTop hvTop hv1 hvp heps heps5 hS8 hRD hRPl hH1 hH2 hH3
  have hv01 : BpChainC.sourceV0 Λ RSource vStar rBase OBase vGamma ≤ 1 := min_le_left _ _
  have hv0U : BpChainC.sourceV0 Λ RSource vStar rBase OBase vGamma ≤ |(-vStar)|/2000 := by
    dsimp only [BpChainC.sourceV0,backgroundV0]
    rw [abs_neg,abs_of_pos hvStar.1]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  exact bpPertA_landed_of_inputs hp hΛ hvStar hm0 hD0 hm huTop hvTop hv1 hvp hv01 hv0U
    heps heps5 hS8 hRD hRPl hH1 hH2 hH3 hbs hbg

end CriticalCollapse.BpChainB
