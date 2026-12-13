module

public import CriticalCollapse.Proofs.Bpx292.ChoiceSource
public import CriticalCollapse.Proofs.Bpx292.Family
public import CriticalCollapse.Model.IsMaximalDevelopment

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology Bpx292

/-- Selected-tail analytic helper for BP-INST#choice-u-dprime,
used after the source witnesses have been selected internally. The complete
existential source interface is in SourceCutoffs.lean. The phrase
"for |ubar| small" in the eta/delta predecessor means a positive cutoff
chosen before ubar; no extra estimate or rate is assumed. -/
theorem bpInst_choice_of_inputs {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 : ℝ × ℝ → ℝ}
    (lam : ℝ) (_hlam : lam ≠ 0) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (_hm : IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar lam) D Ω2 r φ)
    (epsPrime v0Prime uC : ℝ) :
    let DB := barD r0 vStar D
    let rB := barPull r0 vStar r
    let ΩB := barO r0 vStar Ω2
    let γ0 := barG r0 vStar D₀ Ω0 r0
    let γL := barG r0 vStar D Ω2 r
    let θL := barTheta r0 vStar D r φ
    let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u, 0)
    let P := perturbedRegion Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime
    let vSharp := sourceVSharp Λ r0 vStar D₀ Ω0 lam
    let mL := hawkingMass Λ DB ΩB rB
    let ηL := fun u => (mL (u, vSharp u) - mL (u, 0)) / ((-Λ) * (rB (u, vSharp u))^2)
    let δL := fun u => rB (u, vSharp u) / rB (u, 0) - 1
    let c1 := 1 / (8 * Real.exp 2 * (11 : ℝ))
    ∀ (hCurveTail : ContinuousOn vSharp (Ico (-vStar) 0) ∧
      (∀ u ∈ Ico (-vStar) 0, 0 < vSharp u ∧
        |lam| * (vSharp u)^5 = Real.exp (-b u) * |u| ^ (1 / 2 - 1 / 50 : ℝ) * Real.sqrt (γ0 (u, 0))) ∧
      Tendsto vSharp (𝓝[<] 0) (𝓝 0) ∧ uC ∈ Ioo (-vStar) 0 ∧
      ∀ u ∈ Ico uC 0, (u, vSharp u) ∈ P),
    ∀ (hEtaTail : ∃ uPrime > 0, ∀ u ∈ Ico uC 0, |u| ≤ uPrime →
      partialV DB mL (u, vSharp u) =
        4 * |partialU DB rB (u, vSharp u)| * (γL (u, vSharp u))⁻¹ *
          (θL (u, vSharp u))^2 * partialV DB rB (u, vSharp u) ∧
      (θL (u, vSharp u))^2 * Real.exp (-b u) / (6 * γ0 (u, 0)) ≤ partialV DB mL (u, vSharp u) ∧
      (c1 / (6 * (-Λ))) * vSharp u * Real.exp (-b u) * |u| ^ (-1 - 1 / 25 : ℝ) ≤ ηL u ∧
      0 < δL u ∧ δL u ≤ 20 * vSharp u * Real.exp (-b u) * |u|⁻¹ ∧
      20 * vSharp u * Real.exp (-b u) * |u|⁻¹ ≤ 20 * vSharp u * |u| / vStar^2),
    ∃ uPrime > 0, ∃ uDprime ∈ Ioo (-vStar) 0,
      uC ≤ uDprime ∧ -uPrime ≤ uDprime ∧
      (∀ u ∈ Ico uDprime 0,
        (c1 / (120 * (-Λ))) * |u| ^ (-1 / 25 : ℝ) ≤ ηL u / δL u ∧
        1 < (c1 / (120 * (-Λ))) * |u| ^ (-1 / 25 : ℝ) ∧ δL u ≤ 1 / 10) ∧
      (∀ u ∈ Ico uC 0, |u| < (c1 / (120 * (-Λ)))^25 →
        1 < (c1 / (120 * (-Λ))) * |u| ^ (-1 / 25 : ℝ)) ∧
      (∀ u ∈ Ico uC 0, |u| ≤ uPrime → vSharp u * |u| ≤ vStar^2 / 200 → δL u ≤ 1 / 10) := by
  exact Bpx292.bpInst_choice_of_inputs hΛ hvStar lam _hlam _hm epsPrime v0Prime uC

end CriticalCollapse.BpChainC
