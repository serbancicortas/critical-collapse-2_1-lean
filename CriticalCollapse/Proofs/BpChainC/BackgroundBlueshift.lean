module

public import CriticalCollapse.Proofs.BpChainC.BackgroundReduction
public import CriticalCollapse.Proofs.BpChainC.CurveBackground

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology Geom Bpx292 Model2

/-- Graph node BP-BS: instantiate the
landed six-clause blueshift theorem on the approved maximal background.
The background cone and uniqueness inputs are proved internally. -/
theorem bpBs_background {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (hNotrap : ∀ q ∈ D₀, 0 < partialV D₀ r0 q)
    (hBlowup : Tendsto (fun s => φ0Dev (s,s)) (𝓝[<] vStar) atTop)
    (hMass : Tendsto (fun u => hawkingMass Λ D₀ Ω0 r0 (u,vStar)) (𝓝[<] vStar) (𝓝 1)) :
    let E0 := barD r0 vStar D₀
    let ΩBg := barO r0 vStar Ω0
    let rBg := barPull r0 vStar r0
    let γ0 := barG r0 vStar D₀ Ω0 r0
    let bBg := barB Λ r0 vStar D₀ Ω0 r0
    let b := fun u => bBg (u,0)
    let s := barS Λ r0 vStar D₀ Ω0 r0
    let A := ΩBg (-vStar,0)
    (∀ q ∈ E0, 1 ≤ hawkingMass Λ E0 ΩBg rBg q ∧ hawkingMass Λ E0 ΩBg rBg q ≤ 1+(-Λ)*rBg q^2) ∧
    (∀ u ∈ Ico (-vStar) 0, 8/((-Λ)*u^2) ≤ γ0 (u,0)) ∧
    (∀ q ∈ E0, partialV E0 rBg q = (1/2)*Real.exp (-bBg q)) ∧
    (AntitoneOn (fun u => ΩBg (u,0)) (Ico (-vStar) 0) ∧
      ∀ u ∈ Ico (-vStar) 0, Real.exp (-b u)*γ0 (u,0)=2*ΩBg (u,0) ∧
        Real.exp (-b u)*γ0 (u,0) ≤ 2*A) ∧
    ((∀ u ∈ Ico (-vStar) 0, 2*Real.log ((-vStar)/u) ≤ b u) ∧
      Tendsto b (𝓝[<] 0) atTop ∧ ∀ u ∈ Ico (-vStar) 0, Real.exp (-b u) ≤ (u/(-vStar))^2) ∧
    ((∀ u ∈ Ico (-vStar) 0, s u ≤ (|(-vStar)|/4)*b u) ∧
      MonotoneOn s (Ico (-vStar) 0) ∧ MonotoneOn b (Ico (-vStar) 0) ∧
      ∀ u ∈ Ico (-vStar) 0, (∫ t in (-vStar)..u, |t| *γ0 (t,0)*Real.exp (b t)) =
        (4/(-Λ))*(Real.exp (b u)-1)) := by
  have hd0 : Bpx292.phiLam φ₀ vStar 0 = φ₀ := by
    funext x
    simp [Bpx292.phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (Bpx292.phiLam φ₀ vStar 0) D₀ Ω0 r0 φ0Dev :=
    hd0.symm ▸ hm0
  have hcone := Bpx292.bpCone_reduced hΛ hvStar hD₀Dom hm0 hNotrap hBlowup hMass 0 hm00
  exact BpChainA.bpBs_of_inputs hΛ hvStar hm0.1 hD₀Dom
    (maximal_background_unique hm0) hNotrap hcone

end CriticalCollapse.BpChainC.General
