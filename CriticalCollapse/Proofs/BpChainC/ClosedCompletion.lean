module

public import CriticalCollapse.Proofs.BpChainC.ChosenBackground
public import CriticalCollapse.Proofs.BpChainC.ErrorActual
public import CriticalCollapse.Proofs.BpChainC.LocalSource
public import CriticalCollapse.Proofs.BpChainC.BackgroundCompletion

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology MeasureTheory Model2 Bpx292 Geom

/-- Graph node BP-PERT#openness-closedness-existence: the complete source conclusion under the approved
abstract background. The full error estimate and local-order predecessor
are constructed internally; all source constants retain their scope. -/
theorem bpPert_bootstrap_completion_closed {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (hNotrap : ∀ q ∈ D₀, 0 < partialV D₀ r0 q)
    (hBlowup : Tendsto (fun s => φ0Dev (s,s)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u,vStar)) (𝓝[<] vStar) (𝓝 1)) :
    ∃ vGamma : ℝ, 0 < vGamma ∧
    ∀ (lam : ℝ) (_hlam : lam ≠ 0) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar lam) D Ω2 r φ),
    let epsPrime := min 1 (sourceEps5 Λ vStar r0 Ω0)
    let v0Prime := sourceV0PrimeP p Λ R vStar r0 Ω0 vGamma
    let DB := barD r0 vStar D
    let rB := barPull r0 vStar r
    let ΩB := barO r0 vStar Ω2
    let γ0 := barG r0 vStar D₀ Ω0 r0
    let γL := barG r0 vStar D Ω2 r
    let θ0 := barTheta r0 vStar D₀ r0 φ0Dev
    let θL := barTheta r0 vStar D r φ
    let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u,0)
    let P := perturbedRegion p Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime
    let E0 := barD r0 vStar D₀
    let rBg := barPull r0 vStar r0
    let ΩBg := barO r0 vStar Ω0
    let W := fun z : ℝ × ℝ => bootstrapHeights p (-Λ) (-vStar) z.1 z.2 lam
      E0 DB ΩBg rBg (barPull r0 vStar φ0Dev) ΩB rB (barPull r0 vStar φ)
    ∀ z ∈ P,
      IsOpen {h : Ioc (0 : ℝ) z.2 | h.1 ∈ W z} ∧
      IsClosed {h : Ioc (0 : ℝ) z.2 | h.1 ∈ W z} ∧
      (∀ heights : ℕ → ℝ, Monotone heights → (∀ n, heights n ∈ W z) →
        ∀ w ∈ Ioc (0 : ℝ) z.2, Tendsto heights atTop (𝓝 w) →
          Icc (-vStar) z.1 ×ˢ Icc 0 w ⊆ DB) ∧
      W z = Ioc (0 : ℝ) z.2 ∧
      z ∈ DB ∧ 0 < partialV DB rB z ∧
      partialV DB rB z ≤ 10*Real.exp (-b z.1) ∧
      |γL z-γ0 (z.1,0)| ≤ 100*Real.exp (-b z.1)*z.2^(1/4 : ℝ)*|z.1| * (γ0 (z.1,0))^2 ∧
      (∫ t in (0 : ℝ)..z.2, |θL (z.1,t)-θ0 (z.1,t)|^2) ≤
        100*lam^2*z.2^(2*p+1)*Real.exp (2*b z.1) := by
  obtain ⟨vGamma,hvGamma,hbg⟩ := bpBg_background hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass
  refine ⟨vGamma,hvGamma,?_⟩
  intro lam _hlam D Ω2 r φ hm
  apply bpPert_bootstrap_completion_background_of_inputs hpExp hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass lam _hlam hm
    vGamma hvGamma hbg

  · intro uTop w huTop hw hKP hKD hBootstrap _hGammaDu
    exact bpPertB_error_background_of_inputs hpExp hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass
      lam _hlam hm vGamma hvGamma uTop w huTop hw hbg hKP hKD hBootstrap
  · exact bpPertLoc_background hpExp hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass lam _hlam hm

end CriticalCollapse.BpChainC.General
