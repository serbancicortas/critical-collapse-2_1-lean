module

public import CriticalCollapse.Proofs.BpChainC.ChosenBackground
public import CriticalCollapse.Proofs.BpChainC.ErrorActual
public import CriticalCollapse.Proofs.BpChainC.LocalSource
public import CriticalCollapse.Proofs.BpChainC.BackgroundThetaLower

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology MeasureTheory Model2 Bpx292 Geom

/-- Graph node BP-INST#theta-integral-lower-bound: the complete source conclusion under the approved
abstract background. The full error estimate and local-order predecessor
are constructed internally; all source constants retain their scope. -/
theorem bpInst_theta_lower_closed {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (hNotrap : ∀ q ∈ D₀, 0 < partialV D₀ r0 q)
    (hBlowup : Tendsto (fun s => φ0Dev (s,s)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u,vStar)) (𝓝[<] vStar) (𝓝 1)) :
    ∀ (lam : ℝ) (_hlam : lam ≠ 0) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar lam) D Ω2 r φ),
    let θL := barTheta r0 vStar D r φ
    let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u, 0)
    let vSharp := sourceVSharp p Λ r0 vStar D₀ Ω0 lam
    let c1 := 1 / (8 * Real.exp 2 * (2*p+1 : ℝ))
    ∃ uC ∈ Ioo (-vStar) 0, ∀ u ∈ Ico uC 0,
      |u| ≤ min 1 ((c1 / (40000 * (-Λ) + 1 / 2))^(5*p)) →
      lam^2 * (vSharp u)^(2*p+1) * Real.exp (2 * b u) *
        (1 / (4 * Real.exp 2 * (2*p+1 : ℝ)) - 4 * 10^4 * (-Λ) * |u| ^ (1 / (5*p) : ℝ) -
          (vSharp u) ^ (1 / 3 : ℝ) / 2) ≤
        ∫ t in (0 : ℝ)..(vSharp u), (θL (u, t))^2 ∧
      c1 * lam^2 * (vSharp u)^(2*p+1) * Real.exp (2 * b u) ≤
        lam^2 * (vSharp u)^(2*p+1) * Real.exp (2 * b u) *
          (1 / (4 * Real.exp 2 * (2*p+1 : ℝ)) - 4 * 10^4 * (-Λ) * |u| ^ (1 / (5*p) : ℝ) -
            (vSharp u) ^ (1 / 3 : ℝ) / 2) := by
  obtain ⟨vGamma,hvGamma,hbg⟩ := bpBg_background hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass
  intro lam _hlam D Ω2 r φ hm
  apply bpInst_theta_lower_background_of_inputs hpExp hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass lam _hlam hm
    vGamma hvGamma hbg

  · intro uTop w huTop hw hKP hKD hBootstrap _hGammaDu
    exact bpPertB_error_background_of_inputs hpExp hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass
      lam _hlam hm vGamma hvGamma uTop w huTop hw hbg hKP hKD hBootstrap
  · exact bpPertLoc_background hpExp hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass lam _hlam hm

end CriticalCollapse.BpChainC.General
