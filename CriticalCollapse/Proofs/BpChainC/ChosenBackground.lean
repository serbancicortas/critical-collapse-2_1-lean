module

public import CriticalCollapse.Proofs.BpChainC.BackgroundBlueshift
public import CriticalCollapse.Proofs.BpChainA.SourceBackground

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology MeasureTheory Geom Bpx292 Model2

/-- Graph node BP-BG: choose the source
corner width before lambda and instantiate every BG0-BG4 clause from the
landed background theorem. No predecessor conclusion is an additional input. -/
theorem bpBg_background {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (hNotrap : ∀ q ∈ D₀, 0 < partialV D₀ r0 q)
    (hBlowup : Tendsto (fun s => φ0Dev (s,s)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u,vStar)) (𝓝[<] vStar) (𝓝 1)) :
    ∃ vGamma : ℝ, 0 < vGamma ∧
    let E0 := barD r0 vStar D₀
    let rBg := barPull r0 vStar r0
    let ΩBg := barO r0 vStar Ω0
    let γ0 := barG r0 vStar D₀ Ω0 r0
    let θ0 := barTheta r0 vStar D₀ r0 φ0Dev
    let bBg := barB Λ r0 vStar D₀ Ω0 r0
    let b := fun u => bBg (u,0)
    let mBg := hawkingMass Λ E0 ΩBg rBg
    let P0 := BpChainB.backgroundRegion (-vStar)
      (sourceV0 Λ R vStar r0 Ω0 vGamma) (sourceEps5 Λ vStar r0 Ω0) (barS Λ r0 vStar D₀ Ω0 r0)
    ∀ q ∈ P0,
      (|q.1|/2 ≤ rBg q ∧ rBg q ≤ |q.1|) ∧
      ((1/2 : ℝ) ≤ |partialU E0 rBg q| ∧ |partialU E0 rBg q| ≤ 1) ∧
      |bBg q-b q.1| ≤ Real.log 2 ∧
      (Real.exp (-b q.1)/4 ≤ partialV E0 rBg q ∧ partialV E0 rBg q ≤ Real.exp (-b q.1)) ∧
      ((mBg q-mBg (q.1,0))/((-Λ)*rBg q^2) ≤ rBg q/rBg (q.1,0)-1 ∧
        rBg q/rBg (q.1,0)-1 ≤ 200*q.2*|q.1|/(-vStar)^2) ∧
      (γ0 (q.1,0) ≤ γ0 q ∧ γ0 q ≤ Real.exp (1/2)*γ0 (q.1,0)) ∧
      (∫ t in (0 : ℝ)..q.2, (θ0 (q.1,t))^2 * partialV E0 rBg (q.1,t)) ≤
        10000*(-Λ)*q.2*|q.1| *Real.exp (-b q.1)*γ0 (q.1,0) ∧
      (∫ t in (0 : ℝ)..q.2, (θ0 (q.1,t))^2) ≤ 40000*(-Λ)*q.2*|q.1| *γ0 (q.1,0) ∧
      (∫ t in q.1..(0 : ℝ), |t| * (γ0 (t,0))⁻¹ *
        P0.indicator (fun q => |partialU E0 (barPull r0 vStar φ0Dev) q|^2) (t,q.2)) ≤ 50*(-Λ)*q.1^2 := by
  have hd0 : Bpx292.phiLam φ₀ vStar 0 = φ₀ := by
    funext x
    simp [Bpx292.phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (Bpx292.phiLam φ₀ vStar 0) D₀ Ω0 r0 φ0Dev :=
    hd0.symm ▸ hm0
  have hcone := Bpx292.bpCone_reduced hΛ hvStar hD₀Dom hm0 hNotrap hBlowup hMass 0 hm00
  obtain ⟨vGamma,hvGamma,hEdge,heps,hwidth,hbg⟩ :=
    BpChainA.bpBg_choose_constants_of_inputs hΛ hvStar hm0.1 hD₀Dom
      (maximal_background_unique hm0) hNotrap hcone
  refine ⟨vGamma,hvGamma,?_⟩
  dsimp only at hbg ⊢
  have hP : BpChainA.backgroundRegion (-vStar)
      (BpChainA.bgWidth (-Λ) (barO r0 vStar Ω0 (-vStar,0)) (-vStar) (2*R-vStar) vGamma)
      (BpChainA.bgEpsilon (-Λ) (barO r0 vStar Ω0 (-vStar,0))) (BpChainA.stripS (-Λ) (-vStar) (barD r0 vStar D₀) (barO r0 vStar Ω0) (barPull r0 vStar r0)) =
      BpChainB.backgroundRegion (-vStar) (sourceV0 Λ R vStar r0 Ω0 vGamma)
        (sourceEps5 Λ vStar r0 Ω0) (barS Λ r0 vStar D₀ Ω0 r0) := by
    simp only [BpChainA.backgroundRegion,BpChainB.backgroundRegion,sourceV0,sourceEps5,
      BpChainA.bgWidth,BpChainA.bgEpsilon,BpChainB.backgroundV0,BpChainB.backgroundEps5,
      abs_neg,abs_of_pos hvStar.1,Real.sqrt_eq_rpow,BpChainA.stripS,barS,barG]
  rw [hP] at hbg
  intro q hq
  obtain ⟨⟨hr,hdu,hb,hdvl,hdvu⟩,hm,hg,⟨henergy,henergy2⟩,hflux⟩ := hbg q hq
  refine ⟨hr,hdu,hb,⟨hdvl,hdvu⟩,hm,hg,henergy,henergy2,?_⟩
  convert hflux using 1
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [Set.indicator, Set.mem_ofPred_eq, sq_abs, barG]
  split_ifs <;> simp

end CriticalCollapse.BpChainC.General
