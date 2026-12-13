module

public import CriticalCollapse.Proofs.BpChainC.ChosenBackground
public import CriticalCollapse.Proofs.BpChainC.ErrorActual
public import CriticalCollapse.Proofs.BpChainC.LocalSource
public import CriticalCollapse.Proofs.BpChainC.BackgroundEtaDelta

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology MeasureTheory Model2 Bpx292 Geom

/-- Graph node BP-INST#eta-delta-estimates: the complete source conclusion under the approved
abstract background. The full error estimate and local-order predecessor
are constructed internally; all source constants retain their scope. -/
theorem bpInst_eta_delta_closed {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (hNotrap : ∀ q ∈ D₀, 0 < partialV D₀ r0 q)
    (hBlowup : Tendsto (fun s => φ0Dev (s,s)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u,vStar)) (𝓝[<] vStar) (𝓝 1)) :
    ∀ (lam : ℝ) (_hlam : lam ≠ 0) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar lam) D Ω2 r φ),
    let DB := barD r0 vStar D
    let rB := barPull r0 vStar r
    let γ0 := barG r0 vStar D₀ Ω0 r0
    let γL := barG r0 vStar D Ω2 r
    let θL := barTheta r0 vStar D r φ
    let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u, 0)
    let vSharp := sourceVSharp p Λ r0 vStar D₀ Ω0 lam
    let c1 := 1 / (8 * Real.exp 2 * (2*p+1 : ℝ))
    let ΩB := barO r0 vStar Ω2
    let mL := hawkingMass Λ DB ΩB rB
    let ηL := fun u => (mL (u, vSharp u) - mL (u, 0)) / ((-Λ) * (rB (u, vSharp u))^2)
    let δL := fun u => rB (u, vSharp u) / rB (u, 0) - 1
    ∃ uC ∈ Ioo (-vStar) 0, ∃ uPrime > 0, ∀ u ∈ Ico uC 0, |u| ≤ uPrime →
      partialV DB mL (u, vSharp u) =
        4 * |partialU DB rB (u, vSharp u)| * (γL (u, vSharp u))⁻¹ *
          (θL (u, vSharp u))^2 * partialV DB rB (u, vSharp u) ∧
      (θL (u, vSharp u))^2 * Real.exp (-b u) / (6 * γ0 (u, 0)) ≤ partialV DB mL (u, vSharp u) ∧
      (c1 / (6 * (-Λ))) * vSharp u * Real.exp (-b u) * |u| ^ (-1 - 1 / (5*p) : ℝ) ≤ ηL u ∧
      0 < δL u ∧ δL u ≤ 20 * vSharp u * Real.exp (-b u) * |u|⁻¹ ∧
      20 * vSharp u * Real.exp (-b u) * |u|⁻¹ ≤ 20 * vSharp u * |u| / vStar^2 := by
  obtain ⟨vGamma,hvGamma,hbg⟩ := bpBg_background hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass
  intro lam _hlam D Ω2 r φ hm
  apply bpInst_eta_delta_background_of_inputs hpExp hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass lam _hlam hm
    vGamma hvGamma hbg

  · intro uTop w huTop hw hKP hKD hBootstrap _hGammaDu
    exact bpPertB_error_background_of_inputs hpExp hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass
      lam _hlam hm vGamma hvGamma uTop w huTop hw hbg hKP hKD hBootstrap
  · exact bpPertLoc_background hpExp hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass lam _hlam hm

end CriticalCollapse.BpChainC.General
