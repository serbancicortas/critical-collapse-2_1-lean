module

public import CriticalCollapse.Proofs.BpChainC.ChosenBackground
public import CriticalCollapse.Proofs.BpChainC.ErrorActual
public import CriticalCollapse.Proofs.BpChainC.LocalSource
public import CriticalCollapse.Proofs.BpChainC.BackgroundInstability

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology MeasureTheory Model2 Bpx292 Geom

/-- Graph node BP-INST: the complete source conclusion under the approved
abstract background. The full error estimate and local-order predecessor
are constructed internally; all source constants retain their scope. -/
theorem bpInst_closed {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (hNotrap : ∀ q ∈ D₀, 0 < partialV D₀ r0 q)
    (hBlowup : Tendsto (fun s => φ0Dev (s,s)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u,vStar)) (𝓝[<] vStar) (𝓝 1)) :
    ∀ (lam : ℝ) (_hlam : lam ≠ 0) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar lam) D Ω2 r φ),
    let vSharp := sourceVSharp p Λ r0 vStar D₀ Ω0 lam
    (∃ uDprime ∈ Ioo (-vStar) 0, ∀ uBar ∈ Ico uDprime 0,
      ∃ q ∈ D, uBar ≤ incomingGauge r0 vStar q.1 ∧ incomingGauge r0 vStar q.1 < 0 ∧
        0 ≤ q.2 - vStar ∧ q.2 - vStar ≤ vSharp uBar ∧ partialV D r q < 0) ∧
    (vStar, vStar) ∈ closure {p ∈ D | partialV D r p < 0} := by
  obtain ⟨vGamma,hvGamma,hbg⟩ := bpBg_background hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass
  intro lam _hlam D Ω2 r φ hm
  apply bpInst_background_of_inputs hpExp hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass lam _hlam hm
    vGamma hvGamma hbg

  · intro uTop w huTop hw hKP hKD hBootstrap _hGammaDu
    exact bpPertB_error_background_of_inputs hpExp hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass
      lam _hlam hm vGamma hvGamma uTop w huTop hw hbg hKP hKD hBootstrap
  · exact bpPertLoc_background hpExp hΛ hvStar hm0 hD₀Dom hNotrap hBlowup hMass lam _hlam hm

end CriticalCollapse.BpChainC.General
