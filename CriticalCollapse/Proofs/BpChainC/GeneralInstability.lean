module

public import CriticalCollapse.Proofs.BpChainC.Choice
public import CriticalCollapse.Proofs.BpChainC.GeneralCriterion

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology Geom Bpx292

/-- Selected-tail analytic helper for BP-INST, every p>=2.
Choice of the negative cutoff and application of the trapped-surface criterion
are proved internally from already selected curve and energy tails. The
source interface with internal witnesses is in InstabilityAssembly.lean.
The cutoff is chosen after lambda and
its maximal development. No parameter smallness is assumed. -/
theorem bpInst_of_inputs {p : ℕ} (hpExp : 2 ≤ p) {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (lam : ℝ) (_hlam : lam ≠ 0) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar lam) D Ω2 r φ)
    (epsPrime v0Prime uC : ℝ) (hepsPrime : 0 ≤ epsPrime) :
    let DB := barD r0 vStar D
    let rB := barPull r0 vStar r
    let ΩB := barO r0 vStar Ω2
    let γ0 := barG r0 vStar D₀ Ω0 r0
    let γL := barG r0 vStar D Ω2 r
    let θ0 := barTheta r0 vStar D₀ r0 φ0Dev
    let θL := barTheta r0 vStar D r φ
    let b := fun u => barB Λ r0 vStar D₀ Ω0 r0 (u, 0)
    let bL := barB Λ r0 vStar D Ω2 r
    let P := perturbedRegion p Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime
    let vSharp := sourceVSharp p Λ r0 vStar D₀ Ω0 lam
    let mL := hawkingMass Λ DB ΩB rB
    let ηL := fun u => (mL (u, vSharp u) - mL (u, 0)) / ((-Λ) * (rB (u, vSharp u))^2)
    let δL := fun u => rB (u, vSharp u) / rB (u, 0) - 1
    let c1 := 1 / (8 * Real.exp 2 * (2*p+1 : ℝ))
    ∀ (BP_RED :
    (D ∩ domainOfDependence (vStar / 2) =
      domainOfDependence (vStar / 2) \ {(vStar, vStar)} ∧
      EqOn Ω2 Ω0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) ∧
      EqOn r r0 (domainOfDependence (vStar / 2) \ {(vStar, vStar)}) ∧
      EqOn φ φ0Dev (domainOfDependence (vStar / 2) \ {(vStar, vStar)})) ∧
    ((vStar, vStar) ∉ D ∧
      D ∩ centerLine = {p | 0 ≤ p.1 ∧ p.1 < vStar ∧ p.1 = p.2} ∧
      centerEndpoint D = {(vStar, vStar)} ∧
      IsFirstSingularPoint R D (vStar, vStar) ∧ FormsSingularity R D) ∧
    (∀ p ∈ D, p.1 < vStar) ∧
    (∀ u ∈ Ico 0 vStar, (u, vStar) ∈ D ∧
      Ω2 (u, vStar) = Ω0 (u, vStar) ∧ r (u, vStar) = r0 (u, vStar) ∧
      φ (u, vStar) = φ0Dev (u, vStar))),
    ∀ (BP_CONE :
      ((∀ u ∈ Ico 0 vStar, 0 < r (u, vStar) ∧ r (u, vStar) ≤ (vStar - u) / 2) ∧
        Tendsto (fun u => r (u, vStar)) (𝓝[<] vStar) (𝓝 0)) ∧
      (∀ u ∈ Ico 0 vStar, partialU D r (u, vStar) < 0 ∧ 0 < partialV D r (u, vStar)) ∧
      (∀ u ∈ Ico 0 vStar, 1 ≤ hawkingMass Λ D Ω2 r (u, vStar)) ∧
      (∀ u ∈ Ico 0 vStar, hawkingMass Λ D Ω2 r (u, vStar) < 1 + (-Λ) * r (u, vStar)^2)),
    ∀ (BP_PERT : P ⊆ DB ∧ ∀ q ∈ P,
      0 < partialV DB rB q ∧
      (partialV DB rB q ≤ 10 * Real.exp (-b q.1) ∧
        |bL q - b q.1| ≤ q.2 ^ (1 / 4 : ℝ) ∧
        partialV DB rB q = (1 / 2) * Real.exp (-bL q)) ∧
      |γL q - γ0 (q.1, 0)| ≤
        100 * Real.exp (-b q.1) * q.2 ^ (1 / 4 : ℝ) * |q.1| * (γ0 (q.1, 0))^2 ∧
      (∫ t in (0 : ℝ)..q.2, |θL (q.1, t) - θ0 (q.1, t)|^2) ≤
        100 * lam^2 * q.2^(2*p+1) * Real.exp (2 * b q.1) ∧
      (∫ t in (0 : ℝ)..q.2,
        |θL (q.1, t) - θ0 (q.1, t) - Real.exp (bL (q.1, t)) *
          (θL (-vStar, t) - θ0 (-vStar, t))|^2) ≤
        lam^2 * q.2 ^ (2*p + 4 / 3 : ℝ) * Real.exp (2 * b q.1) ∧
      (|q.1| / 2 ≤ rB q ∧ rB q ≤ |q.1|) ∧
      (γ0 (q.1, 0) ≤ γL q ∧ γL q ≤ 2 * γ0 (q.1, 0)) ∧
      ((1 / 2 : ℝ) ≤ |partialU DB rB q| ∧ |partialU DB rB q| ≤ 1) ∧
      Real.exp (-b q.1) / 6 ≤ partialV DB rB q),
    ∀ (hCurveTail : ContinuousOn vSharp (Ico (-vStar) 0) ∧
      (∀ u ∈ Ico (-vStar) 0, 0 < vSharp u ∧
        |lam| * (vSharp u)^p = Real.exp (-b u) * |u| ^ (1 / 2 - 1 / (10*p) : ℝ) * Real.sqrt (γ0 (u, 0))) ∧
      Tendsto vSharp (𝓝[<] 0) (𝓝 0) ∧ uC ∈ Ioo (-vStar) 0 ∧
      ∀ u ∈ Ico uC 0, (u, vSharp u) ∈ P),
    ∀ (hThetaTail : ∀ u ∈ Ico uC 0,
      |u| ≤ min 1 ((c1 / (40000 * (-Λ) + 1 / 2))^(5*p)) →
      lam^2 * (vSharp u)^(2*p+1) * Real.exp (2 * b u) *
        (1 / (4 * Real.exp 2 * (2*p+1 : ℝ)) - 4 * 10^4 * (-Λ) * |u| ^ (1 / (5*p) : ℝ) -
          (vSharp u) ^ (1 / 3 : ℝ) / 2) ≤
        ∫ t in (0 : ℝ)..(vSharp u), (θL (u, t))^2 ∧
      c1 * lam^2 * (vSharp u)^(2*p+1) * Real.exp (2 * b u) ≤
        lam^2 * (vSharp u)^(2*p+1) * Real.exp (2 * b u) *
          (1 / (4 * Real.exp 2 * (2*p+1 : ℝ)) - 4 * 10^4 * (-Λ) * |u| ^ (1 / (5*p) : ℝ) -
            (vSharp u) ^ (1 / 3 : ℝ) / 2)),
    ∀ (hEtaTail : ∃ uPrime > 0, ∀ u ∈ Ico uC 0, |u| ≤ uPrime →
      partialV DB mL (u, vSharp u) =
        4 * |partialU DB rB (u, vSharp u)| * (γL (u, vSharp u))⁻¹ *
          (θL (u, vSharp u))^2 * partialV DB rB (u, vSharp u) ∧
      (θL (u, vSharp u))^2 * Real.exp (-b u) / (6 * γ0 (u, 0)) ≤ partialV DB mL (u, vSharp u) ∧
      (c1 / (6 * (-Λ))) * vSharp u * Real.exp (-b u) * |u| ^ (-1 - 1 / (5*p) : ℝ) ≤ ηL u ∧
      0 < δL u ∧ δL u ≤ 20 * vSharp u * Real.exp (-b u) * |u|⁻¹ ∧
      20 * vSharp u * Real.exp (-b u) * |u|⁻¹ ≤ 20 * vSharp u * |u| / vStar^2),
    (∃ uDprime ∈ Ioo (-vStar) 0, ∀ uBar ∈ Ico uDprime 0,
      ∃ q ∈ D, uBar ≤ incomingGauge r0 vStar q.1 ∧ incomingGauge r0 vStar q.1 < 0 ∧
        0 ≤ q.2 - vStar ∧ q.2 - vStar ≤ vSharp uBar ∧ partialV D r q < 0) ∧
    (vStar, vStar) ∈ closure {p ∈ D | partialV D r p < 0} := by
  have hL : 0 < -Λ := neg_pos.mpr hΛ
  dsimp only
  intro BP_RED BP_CONE BP_PERT hCurveTail hThetaTail
    hEtaTail
  obtain ⟨uPrime0, huPrime0, hest⟩ := hEtaTail
  have hchoiceFull : ∃ uDprime ∈ Ioo (-vStar) 0,
      uC ≤ uDprime ∧ -uPrime0 ≤ uDprime ∧
      (∀ u ∈ Ico uDprime 0,
        ((1 / (8 * Real.exp 2 * (2*p+1 : ℝ))) / (120 * (-Λ))) * |u| ^ (-1 / (5*p) : ℝ) ≤
          ((hawkingMass Λ (barD r0 vStar D) (barO r0 vStar Ω2) (barPull r0 vStar r)
              (u, sourceVSharp p Λ r0 vStar D₀ Ω0 lam u) -
            hawkingMass Λ (barD r0 vStar D) (barO r0 vStar Ω2) (barPull r0 vStar r) (u, 0)) /
              ((-Λ) * barPull r0 vStar r (u, sourceVSharp p Λ r0 vStar D₀ Ω0 lam u)^2)) /
            (barPull r0 vStar r (u, sourceVSharp p Λ r0 vStar D₀ Ω0 lam u) /
              barPull r0 vStar r (u, 0) - 1) ∧
        1 < ((1 / (8 * Real.exp 2 * (2*p+1 : ℝ))) / (120 * (-Λ))) * |u| ^ (-1 / (5*p) : ℝ) ∧
        barPull r0 vStar r (u, sourceVSharp p Λ r0 vStar D₀ Ω0 lam u) /
          barPull r0 vStar r (u, 0) - 1 ≤ 1 / 10) := by
    apply bpInst_choice_cutoff hpExp hCurveTail.2.2.2.1 huPrime0 (neg_pos.mpr hΛ)
      (show (0 : ℝ) < 1 / (8 * Real.exp 2 * (2*p+1 : ℝ)) by positivity)
      (sourceVSharp p Λ r0 vStar D₀ Ω0 lam)
      (fun u => barB Λ r0 vStar D₀ Ω0 r0 (u, 0)) _ _ hCurveTail.2.2.1
    · intro u hu
      exact (hCurveTail.2.1 u ⟨hCurveTail.2.2.2.1.1.le.trans hu.1, hu.2⟩).1
    · intro u hu hs
      obtain ⟨-, -, he, hd, hd1, hd2⟩ := hest u hu hs
      exact ⟨he, hd, hd1, by simpa only [neg_sq] using hd1.trans hd2⟩
  obtain ⟨uD, huD, huCD, huPD, htests⟩ := hchoiceFull
  have hTSC := bpInst_applyTSC_of_inputs hpExp hΛ hvStar hm0 hD₀Dom lam _hlam hm
    epsPrime v0Prime uC uPrime0 uD hepsPrime BP_RED BP_CONE BP_PERT hCurveTail hest
    ⟨huD, huCD, huPD, htests,
      (by intro u hu hs; exact bpInst_choice_firstThreshold hpExp (by positivity) hu.2 hs),
      (by
        intro u hu hs hsmall
        exact Bpx292.bpInst_choice_secondThreshold hvStar.1.ne'
          ((hest u hu hs).2.2.2.2.1.trans (hest u hu hs).2.2.2.2.2) hsmall)⟩
  exact Bpx292.bpInst_from_applyTSC hΛ hvStar.1 hvStar.2 hm0.1 hD₀Dom
    huD (sourceVSharp p Λ r0 vStar D₀ Ω0 lam) hCurveTail.2.2.1 hTSC

end CriticalCollapse.BpChainC.General
