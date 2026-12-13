module

public import CriticalCollapse.Proofs.BpChainC.RootEnergyAssembly
public import CriticalCollapse.Proofs.BpChainC.ModelCurve

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology Geom Bpx292 Model2

/-- (5.3): the general-p source perturbation
width on the actual background, chosen before lambda. -/
noncomputable def sourceV0PrimeP (p : ℕ) (Λ R vStar : ℝ)
    (r0 Ω0 : ℝ × ℝ → ℝ) (vGamma : ℝ) : ℝ :=
  BpChainB.v0Prime p (-Λ) vStar (barO r0 vStar Ω0 (-vStar,0))
    (sourceV0 Λ R vStar r0 Ω0 vGamma)

/-- Graph node BP-CURVE, every p>=2,
under the approved abstract source background. The full BP-BS predecessor
is proved internally from the background and landed reduction/cone/uniqueness
results. Both source cutoffs are fixed before lambda; the curve cutoff is
chosen after lambda. All source curve clauses are stated directly. -/
theorem bpCurve_background {p : ℕ} (hp : 2 ≤ p)
    {Λ R vStar : ℝ} (hΛ : Λ < 0) (hvStar : vStar ∈ Ioo 0 (2*R))
    {φ₀ : ℝ → ℝ} {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (hNotrap : ∀ q ∈ D₀, 0 < partialV D₀ r0 q)
    (hBlowup : Tendsto (fun s => φ0Dev (s,s)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u,vStar)) (𝓝[<] vStar) (𝓝 1))
    (vGamma : ℝ) (hvGamma : 0 < vGamma) {lam : ℝ} (hlam : lam ≠ 0) :
    let E0 := barD r0 vStar D₀
    let ΩBg := barO r0 vStar Ω0
    let rBg := barPull r0 vStar r0
    let gamma := renormLapse E0 ΩBg rBg
    let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u,0)
    let s := barS Λ r0 vStar D₀ Ω0 r0
    let epsPrime := min 1 (sourceEps5 Λ vStar r0 Ω0)
    let vp := sourceV0PrimeP p Λ R vStar r0 Ω0 vGamma
    let vSharp := General.curveHeight p lam b (fun u => gamma (u,0))
    ContinuousOn vSharp (Ico (-vStar) 0) ∧
    (∀ u ∈ Ico (-vStar) 0, 0 < vSharp u ∧
      |lam| *(vSharp u)^p = Real.exp (-b u)*|u|^(1/2-1/(10*p) : ℝ)*Real.sqrt (gamma (u,0))) ∧
    Tendsto vSharp (𝓝[<] 0) (𝓝 0) ∧
    ∃ uC ∈ Ioo (-vStar) 0, ∀ u ∈ Ico uC 0,
      (u,vSharp u) ∈ BpChainB.perturbationRegion p (-vStar) lam epsPrime vp b (fun u => gamma (u,0)) s := by
  dsimp only
  have hd0 : phiLam φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar 0) D₀ Ω0 r0 φ0Dev := hd0.symm ▸ hm0
  have hcone0 := bpCone_reduced hΛ hvStar hD₀Dom hm0 hNotrap hBlowup hMass 0 hm00
  have hbs := BpChainA.bpBs_of_inputs hΛ hvStar hm0.1 hD₀Dom
    (maximal_background_unique hm0) hNotrap hcone0
  have hnorm := bpGauge_coneNormalizations hΛ hvStar hD₀Dom hm0 hBlowup 0 hm00
  have hA := hnorm.2.2
  have hsmall := BpChainB.bpPert_smallness_source hp (neg_pos.mpr hΛ) hvStar.1 hA
    (show 0 < 2*R-vStar by linarith [hvStar.2]) hvGamma
  exact bpCurve_model_of_inputs hp hΛ hvStar hm0 hD₀Dom hsmall.1 hsmall.2.2.2.1 hlam hbs

end CriticalCollapse.BpChainC
