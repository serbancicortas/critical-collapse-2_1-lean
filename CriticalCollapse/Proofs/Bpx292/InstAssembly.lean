module

public import CriticalCollapse.Proofs.Bpx292.Bar
public import CriticalCollapse.Proofs.Bpx292.Instability
public import CriticalCollapse.Proofs.Bpx292.Family
public import CriticalCollapse.Model.IsMaximalDevelopment

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology

/-- Graph node BP-INST, conditional on
all six open graph predecessors. The barred fields, the region and curve are
the source-defined objects, and each predecessor's conclusions are written
directly. Constants are chosen after the fixed background and parameter;
there is no smallness assumption on lambda. -/
theorem bpInst_of_inputs {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hd0 : IsDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (lam : ℝ) (_hlam : lam ≠ 0) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (_hm : IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar lam) D Ω2 r φ)
    (epsPrime v0Prime uC uPrime uDprime : ℝ) :
    let DB := barD r0 vStar D
    let rB := barPull r0 vStar r
    let ΩB := barO r0 vStar Ω2
    let γ0 := barG r0 vStar D₀ Ω0 r0
    let γL := barG r0 vStar D Ω2 r
    let θ0 := barTheta r0 vStar D₀ r0 φ0Dev
    let θL := barTheta r0 vStar D r φ
    let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u, 0)
    let bL := barB Λ r0 vStar D Ω2 r
    let P := perturbedRegion Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime
    let vSharp := sourceVSharp Λ r0 vStar D₀ Ω0 lam
    let mL := hawkingMass Λ DB ΩB rB
    let ηL := fun u => (mL (u, vSharp u) - mL (u, 0)) / ((-Λ) * (rB (u, vSharp u))^2)
    let δL := fun u => rB (u, vSharp u) / rB (u, 0) - 1
    let c1 := 1 / (8 * Real.exp 2 * (11 : ℝ))
    ∀ (BP_PERT : P ⊆ DB ∧ ∀ q ∈ P,
      0 < partialV DB rB q ∧
      (partialV DB rB q ≤ 10 * Real.exp (-b q.1) ∧
        |bL q - b q.1| ≤ q.2 ^ (1 / 4 : ℝ) ∧
        partialV DB rB q = (1 / 2) * Real.exp (-bL q)) ∧
      |γL q - γ0 (q.1, 0)| ≤
        100 * Real.exp (-b q.1) * q.2 ^ (1 / 4 : ℝ) * |q.1| * (γ0 (q.1, 0))^2 ∧
      (∫ t in (0 : ℝ)..q.2, |θL (q.1, t) - θ0 (q.1, t)|^2) ≤
        100 * lam^2 * q.2^11 * Real.exp (2 * b q.1) ∧
      (∫ t in (0 : ℝ)..q.2,
        |θL (q.1, t) - θ0 (q.1, t) - Real.exp (bL (q.1, t)) *
          (θL (-vStar, t) - θ0 (-vStar, t))|^2) ≤
        lam^2 * q.2 ^ (10 + 4 / 3 : ℝ) * Real.exp (2 * b q.1) ∧
      (|q.1| / 2 ≤ rB q ∧ rB q ≤ |q.1|) ∧
      (γ0 (q.1, 0) ≤ γL q ∧ γL q ≤ 2 * γ0 (q.1, 0)) ∧
      ((1 / 2 : ℝ) ≤ |partialU DB rB q| ∧ |partialU DB rB q| ≤ 1) ∧
      Real.exp (-b q.1) / 6 ≤ partialV DB rB q),
    ∀ (BP_CURVE : ContinuousOn vSharp (Ico (-vStar) 0) ∧
      (∀ u ∈ Ico (-vStar) 0, 0 < vSharp u ∧
        |lam| * (vSharp u)^5 = Real.exp (-b u) * |u| ^ (1 / 2 - 1 / 50 : ℝ) * Real.sqrt (γ0 (u, 0))) ∧
      Tendsto vSharp (𝓝[<] 0) (𝓝 0) ∧ uC ∈ Ioo (-vStar) 0 ∧
      ∀ u ∈ Ico uC 0, (u, vSharp u) ∈ P),
    ∀ (BP_INST_theta_integral_lower_bound : ∀ u ∈ Ico uC 0, |u| ≤ uPrime →
      lam^2 * (vSharp u)^11 * Real.exp (2 * b u) *
        (1 / (4 * Real.exp 2 * (11 : ℝ)) - 4 * 10^4 * (-Λ) * |u| ^ (1 / 25 : ℝ) -
          (vSharp u) ^ (1 / 3 : ℝ) / 2) ≤
        ∫ t in (0 : ℝ)..(vSharp u), (θL (u, t))^2 ∧
      c1 * lam^2 * (vSharp u)^11 * Real.exp (2 * b u) ≤
        lam^2 * (vSharp u)^11 * Real.exp (2 * b u) *
          (1 / (4 * Real.exp 2 * (11 : ℝ)) - 4 * 10^4 * (-Λ) * |u| ^ (1 / 25 : ℝ) -
            (vSharp u) ^ (1 / 3 : ℝ) / 2)),
    ∀ (BP_INST_eta_delta_estimates : ∀ u ∈ Ico uC 0, |u| ≤ uPrime →
      partialV DB mL (u, vSharp u) =
        4 * |partialU DB rB (u, vSharp u)| * (γL (u, vSharp u))⁻¹ *
          (θL (u, vSharp u))^2 * partialV DB rB (u, vSharp u) ∧
      (θL (u, vSharp u))^2 * Real.exp (-b u) / (6 * γ0 (u, 0)) ≤ partialV DB mL (u, vSharp u) ∧
      (c1 / (6 * (-Λ))) * vSharp u * Real.exp (-b u) * |u| ^ (-1 - 1 / 25 : ℝ) ≤ ηL u ∧
      0 < δL u ∧ δL u ≤ 20 * vSharp u * Real.exp (-b u) * |u|⁻¹ ∧
      20 * vSharp u * Real.exp (-b u) * |u|⁻¹ ≤ 20 * vSharp u * |u| / vStar^2),
    ∀ (BP_INST_choice_u_dprime : uDprime ∈ Ioo (-vStar) 0 ∧ uC ≤ uDprime ∧ -uPrime ≤ uDprime ∧
      (∀ u ∈ Ico uDprime 0, (c1 / (120 * (-Λ))) * |u| ^ (-1 / 25 : ℝ) ≤ ηL u / δL u ∧
        1 < (c1 / (120 * (-Λ))) * |u| ^ (-1 / 25 : ℝ) ∧ δL u ≤ 1 / 10) ∧
      (∀ u ∈ Ico uC 0, |u| < (c1 / (120 * (-Λ)))^25 →
        1 < (c1 / (120 * (-Λ))) * |u| ^ (-1 / 25 : ℝ)) ∧
      (∀ u ∈ Ico uC 0, |u| ≤ uPrime → vSharp u * |u| ≤ vStar^2 / 200 → δL u ≤ 1 / 10)),
    ∀ (BP_INST_apply_TSC : ∀ uBar ∈ Ico uDprime 0,
      ∃ q ∈ D, incomingInverse r0 vStar uBar ≤ q.1 ∧ q.1 < vStar ∧
        vStar ≤ q.2 ∧ q.2 ≤ vStar + vSharp uBar ∧ partialV D r q < 0),
    (∃ uDprime ∈ Ioo (-vStar) 0, ∀ uBar ∈ Ico uDprime 0,
      ∃ q ∈ D, uBar ≤ incomingGauge r0 vStar q.1 ∧ incomingGauge r0 vStar q.1 < 0 ∧
        0 ≤ q.2 - vStar ∧ q.2 - vStar ≤ vSharp uBar ∧ partialV D r q < 0) ∧
    (vStar, vStar) ∈ closure {p ∈ D | partialV D r p < 0} := by
  dsimp only
  intro BP_PERT BP_CURVE BP_INST_theta_integral_lower_bound BP_INST_eta_delta_estimates
    BP_INST_choice_u_dprime BP_INST_apply_TSC
  clear BP_PERT BP_INST_theta_integral_lower_bound BP_INST_eta_delta_estimates
  exact bpInst_from_applyTSC hΛ hvStar.1 hvStar.2 hd0 hD₀Dom
    BP_INST_choice_u_dprime.1 (sourceVSharp Λ r0 vStar D₀ Ω0 lam) BP_CURVE.2.2.1 BP_INST_apply_TSC

end CriticalCollapse.Bpx292
