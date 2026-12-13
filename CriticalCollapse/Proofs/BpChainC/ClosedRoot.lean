module

public import CriticalCollapse.Proofs.BpChainC.ChosenBackground
public import CriticalCollapse.Proofs.BpChainC.ErrorActual
public import CriticalCollapse.Proofs.BpChainC.LocalSource
public import CriticalCollapse.Proofs.BpChainC.RootBootstrapAssembly

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology MeasureTheory Model2 Bpx292 Geom

/-- Graph node BP-ROOT: the complete source conclusion under the approved
abstract background. The full error estimate and local-order predecessor
are constructed internally; all source constants retain their scope. -/
theorem bpRoot_closed (Λ : ℝ) (hΛ : Λ < 0) (rIn vStar : ℝ) (hvStar : vStar ∈ Set.Ioo 0 (2 * rIn))
    (φ₀ : ℝ → ℝ) (hφ₀ : ContDiffOn ℝ 3 φ₀ (Set.Icc 0 rIn))
    (D₀ : Set (ℝ × ℝ)) (Ω0 r0 φ0Dev : ℝ × ℝ → ℝ)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence rIn | p.1 < vStar})
    (hD₀Max : IsMaximalDevelopment 3 Λ rIn φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Notrap : ∀ p ∈ D₀, 0 < partialV D₀ r0 p)
    (hD₀Blowup : Tendsto (fun s => φ0Dev (s, s)) (𝓝[<] vStar) atTop)
    (hD₀Mass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u, vStar)) (𝓝[<] vStar) (𝓝 1))
    :
    let T := domainOfDependence rIn
    let ρStar := vStar / 2
    let χ : ℝ → ℝ := fun r =>
      if ρStar ≤ r then
        (2 : ℝ) ^ 5 * ∫ s in ρStar..r, (s - ρStar) ^ 5 / Real.sqrt s
      else 0
    let φLam : ℝ → ℝ → ℝ := fun lam r => φ₀ r + lam * χ r
    let isFirstSingularPoint (D : Set (ℝ × ℝ)) (x : ℝ × ℝ) : Prop :=
      x ∈ T \ D ∧ {y ∈ T | y.1 ≤ x.1 ∧ y.2 ≤ x.2} \ {x} ⊆ D
    ∀ lam : ℝ, 0 < lam →
      (∃ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (φLam lam) D Ω2 r φ ∧
        ∀ (D' : Set (ℝ × ℝ)) (Ω2' r' φ' : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φLam lam) D' Ω2' r' φ' →
          D' = D ∧ Set.EqOn Ω2' Ω2 D ∧ Set.EqOn r' r D ∧ Set.EqOn φ' φ D) ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (φLam lam) D Ω2 r φ →
          HasTrappedCircle D r ∧
          (vStar, vStar) ∈ closure {p ∈ D | partialV D r p < 0} ∧
          FormsSingularity rIn D ∧
          centerEndpoint D = {(vStar, vStar)} ∧
          isFirstSingularPoint D (vStar, vStar) ∧
          centralSingularBoundary D = ∅ ∧
          (singularBoundary rIn D).Nonempty := by
  obtain ⟨vGamma,hvGamma,hbg⟩ := General.bpBg_background hΛ hvStar hD₀Max hD₀Dom
    hD₀Notrap hD₀Blowup hD₀Mass
  apply bpRoot_bootstrap_of_inputs Λ hΛ rIn vStar hvStar φ₀ hφ₀ D₀ Ω0 r0 φ0Dev
    hD₀Dom hD₀Max hD₀Notrap hD₀Blowup hD₀Mass vGamma hvGamma hbg

  · intro lam hlam D Ω2 r φ hm uTop w huTop hw hKP hKD hBootstrap _hGammaDu
    have hmP : IsMaximalDevelopment 3 Λ rIn (General.phiLam 5 φ₀ vStar lam) D Ω2 r φ := by
      have hfamily : General.phiLam 5 φ₀ vStar lam = Bpx292.phiLam φ₀ vStar lam := by
        funext x
        simp only [General.phiLam,Bpx292.phiLam]
      rw [hfamily]
      exact hm
    have herr := General.bpPertB_error_background_of_inputs (by norm_num : 2 ≤ (5 : ℕ))
      hΛ hvStar hD₀Max hD₀Dom hD₀Notrap hD₀Blowup hD₀Mass lam hlam hmP
      vGamma hvGamma uTop w huTop hw hbg
    norm_num only [Nat.cast_ofNat] at herr
    have hKPgen : Icc (-vStar) uTop ×ˢ Icc 0 w ⊆
        General.perturbedRegion 5 Λ r0 vStar D₀ Ω0 lam (min 1 (sourceEps5 Λ vStar r0 Ω0))
          (sourceV0PrimeP 5 Λ rIn vStar r0 Ω0 vGamma) := by
      simpa only [General.perturbedRegion,Bpx292.perturbedRegion,BpChainB.perturbationRegion,
        sourceV0PrimeP,sourceV0Prime,Nat.cast_ofNat,show (10 : ℝ)*5 = 50 by norm_num] using hKP
    simpa only [show (10+3/2 : ℝ) = 23/2 by norm_num] using herr hKPgen hKD hBootstrap
  · intro lam hlam D Ω2 r φ hm
    have hmP : IsMaximalDevelopment 3 Λ rIn (General.phiLam 5 φ₀ vStar lam) D Ω2 r φ := by
      have hfamily : General.phiLam 5 φ₀ vStar lam = Bpx292.phiLam φ₀ vStar lam := by
        funext x
        simp only [General.phiLam,Bpx292.phiLam]
      rw [hfamily]
      exact hm
    have hlocal := General.bpPertLoc_background (by norm_num : 2 ≤ (5 : ℕ)) hΛ hvStar hD₀Max hD₀Dom
      hD₀Notrap hD₀Blowup hD₀Mass lam hlam hmP
    norm_num only [Nat.cast_ofNat] at hlocal
    exact hlocal

end CriticalCollapse.BpChainC
