module

public import CriticalCollapse.Proofs.Bpx292.Choice
public import CriticalCollapse.Proofs.Bpx292.Family
public import CriticalCollapse.Model.IsMaximalDevelopment

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology

/-- Graph node BP-INST#choice-u-dprime,
conditional on both open graph predecessors, stated directly. The phrase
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
    ∀ (BP_CURVE : ContinuousOn vSharp (Ico (-vStar) 0) ∧
      (∀ u ∈ Ico (-vStar) 0, 0 < vSharp u ∧
        |lam| * (vSharp u)^5 = Real.exp (-b u) * |u| ^ (1 / 2 - 1 / 50 : ℝ) * Real.sqrt (γ0 (u, 0))) ∧
      Tendsto vSharp (𝓝[<] 0) (𝓝 0) ∧ uC ∈ Ioo (-vStar) 0 ∧
      ∀ u ∈ Ico uC 0, (u, vSharp u) ∈ P),
    ∀ (BP_INST_eta_delta_estimates : ∃ uPrime > 0, ∀ u ∈ Ico uC 0, |u| ≤ uPrime →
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
  dsimp only
  intro BP_CURVE BP_INST_eta_delta_estimates
  obtain ⟨uPrime, huPrime, hest⟩ := BP_INST_eta_delta_estimates
  have hc : (0 : ℝ) < 1 / (8 * Real.exp 2 * (11 : ℝ)) := by positivity
  have hL : 0 < -Λ := neg_pos.mpr hΛ
  have hpos : ∀ u ∈ Ico uC 0, 0 < sourceVSharp Λ r0 vStar D₀ Ω0 lam u := by
    intro u hu
    exact (BP_CURVE.2.1 u ⟨BP_CURVE.2.2.2.1.1.le.trans hu.1, hu.2⟩).1
  have hbds := fun u hu hsmall => hest u hu hsmall
  obtain ⟨uDprime, huDprime, huC, huP, htests⟩ :=
    bpInst_choice_cutoff BP_CURVE.2.2.2.1 huPrime hL hc
      (sourceVSharp Λ r0 vStar D₀ Ω0 lam)
      (fun u => barB Λ r0 vStar D₀ Ω0 r0 (u, 0)) _ _ BP_CURVE.2.2.1 hpos
      (fun u hu hs => ⟨(hbds u hu hs).2.2.1, (hbds u hu hs).2.2.2.1,
        (hbds u hu hs).2.2.2.2.1,
        by simpa only [neg_sq] using (hbds u hu hs).2.2.2.2.1.trans (hbds u hu hs).2.2.2.2.2⟩)
  refine ⟨uPrime, huPrime, uDprime, huDprime, huC, huP, htests, ?_, ?_⟩
  · intro u hu hsmall
    exact bpInst_choice_firstThreshold (by positivity) hu.2 hsmall
  · intro u hu hs hsmall
    exact bpInst_choice_secondThreshold (neg_ne_zero.mp (ne_of_lt (neg_neg_of_pos hvStar.1)))
      ((hbds u hu hs).2.2.2.2.1.trans (hbds u hu hs).2.2.2.2.2) hsmall

end CriticalCollapse.Bpx292
