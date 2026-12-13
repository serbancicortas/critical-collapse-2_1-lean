module

public import CriticalCollapse.Proofs.BpChainC.GeneralData

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology Geom Bpx292 Model2 BpChainA

/-- Graph node BP-CURVE, general-p source
interface using exactly sourceVSharp and perturbedRegion, so downstream
model consumers can apply it without a separate field-identification step. -/
theorem bpCurve_source_of_inputs {p : ℕ} (hpExp : 2 ≤ p)
    {Λ R vStar : ℝ} (hΛ : Λ < 0) (hvStar : vStar ∈ Ioo 0 (2 * R))
    {φ₀ : ℝ → ℝ} {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    {epsPrime v0Prime lam : ℝ} (heps : 0 < epsPrime) (hv0 : 0 < v0Prime)
    (hlam : lam ≠ 0) :
    let D := barD r0 vStar D₀
    let Ω2 := barO r0 vStar Ω0
    let r := barPull r0 vStar r0
    let gamma := renormLapse D Ω2 r
    let b := stripB (-Λ) (-vStar) D Ω2 r
    let s := stripS (-Λ) (-vStar) D Ω2 r
    ∀ (BP_BS : (∀ q ∈ D, 1 ≤ hawkingMass Λ D Ω2 r q ∧ hawkingMass Λ D Ω2 r q ≤ 1 + (-Λ) * r q ^ 2) ∧
    (∀ u ∈ Ico (-vStar) 0, 8 / ((-Λ) * u ^ 2) ≤ gamma (u, 0)) ∧
    (∀ q ∈ D, partialV D r q = (1 / 2) * Real.exp (-b q)) ∧
    (AntitoneOn (fun u => Ω2 (u, 0)) (Ico (-vStar) 0) ∧
      ∀ u ∈ Ico (-vStar) 0, Real.exp (-b (u, 0)) * gamma (u, 0) = 2 * Ω2 (u, 0) ∧
        Real.exp (-b (u, 0)) * gamma (u, 0) ≤ 2 * Ω2 ((-vStar), 0)) ∧
    ((∀ u ∈ Ico (-vStar) 0, 2 * Real.log ((-vStar) / u) ≤ b (u, 0)) ∧
      Tendsto (fun u => b (u, 0)) (𝓝[<] 0) atTop ∧
      ∀ u ∈ Ico (-vStar) 0, Real.exp (-b (u, 0)) ≤ (u / (-vStar)) ^ 2) ∧
    ((∀ u ∈ Ico (-vStar) 0, s u ≤ (|(-vStar)| / 4) * b (u, 0)) ∧
      MonotoneOn s (Ico (-vStar) 0) ∧ MonotoneOn (fun u => b (u, 0)) (Ico (-vStar) 0) ∧
      ∀ u ∈ Ico (-vStar) 0,
        (∫ t in (-vStar)..u, |t| * gamma (t, 0) * Real.exp (b (t, 0))) =
          (4 / (-Λ)) * (Real.exp (b (u, 0)) - 1))),
    let b0 := fun u => b (u,0)
    let g0 := fun u => gamma (u,0)
    let vSharp := sourceVSharp p Λ r0 vStar D₀ Ω0 lam
    ContinuousOn vSharp (Ico (-vStar) 0) ∧
    (∀ u ∈ Ico (-vStar) 0, 0 < vSharp u ∧
      |lam| * vSharp u ^ p = Real.exp (-b0 u) *
        |u| ^ (1/2 - 1/(10*p) : ℝ) * Real.sqrt (g0 u)) ∧
    Tendsto vSharp (𝓝[<] 0) (𝓝 0) ∧
    ∃ uC ∈ Ioo (-vStar) 0, ∀ u ∈ Ico uC 0,
      (u, vSharp u) ∈ perturbedRegion p Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime := by
  have hh := bpCurve_model_of_inputs hpExp hΛ hvStar hm0 hD₀Dom heps hv0 hlam
  dsimp only at hh ⊢
  intro BP_BS
  exact hh BP_BS
end CriticalCollapse.BpChainC.General
