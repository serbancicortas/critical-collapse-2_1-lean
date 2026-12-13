module

public import CriticalCollapse.Proofs.Bpx292.InstAssembly
public import CriticalCollapse.Proofs.Bpx292.GaugeCovariance
public import CriticalCollapse.Proofs.Tsc228.Criterion

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology Bpx292 Geom

/-- BP-INST step 6: a barred point in the
exterior image has the expected inverse point in the original development. -/
theorem barPoint_mem {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ D : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hDom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (hDu : ∀ p ∈ D, p.1 < vStar) (hDsub : D ⊆ domainOfDependence R) {u v : ℝ}
    (hq : (u, v) ∈ barD r0 vStar D) :
    (incomingInverse r0 vStar u, v + vStar) ∈ D ∧
      barMap r0 vStar (incomingInverse r0 vStar u, v + vStar) = (u, v) := by
  obtain ⟨hf, -⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hDom
  obtain ⟨p, hp, he⟩ := hq
  have hp0 : 0 ≤ p.1 := (hDsub hp.1).1
  have hi := hf.leftInvOn (show p.1 ∈ Ico 0 vStar from ⟨hp0, hDu p hp.1⟩)
  have h1 : incomingGauge r0 vStar p.1 = u := congrArg Prod.fst he
  have h2 : p.2 - vStar = v := congrArg Prod.snd he
  have heq : (incomingInverse r0 vStar u, v + vStar) = p := by
    apply Prod.ext
    · rw [← h1]; exact hi
    · dsimp; linarith
  exact ⟨heq ▸ hp.1, by rw [heq]; exact he⟩

/-- BP-INST step 6 (L.768): each vertical segment below a point of P_λ
is contained in P_λ. The zero endpoint is included. -/
theorem perturbedRegion_vertical {Λ vStar lam epsPrime v0Prime : ℝ}
    {r0 : ℝ × ℝ → ℝ} {D₀ : Set (ℝ × ℝ)} {Ω0 : ℝ × ℝ → ℝ}
    (heps : 0 ≤ epsPrime) {u v t : ℝ}
    (hq : (u, v) ∈ perturbedRegion Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime)
    (ht : t ∈ Icc 0 v) :
    (u, t) ∈ perturbedRegion Λ r0 vStar D₀ Ω0 lam epsPrime v0Prime := by
  obtain ⟨hu, hv, hmax, hweight, hs⟩ := hq
  refine ⟨hu, ht.1, ht.2.trans hmax, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.1 ht.2 (by norm_num : (0 : ℝ) ≤ 5 + 1 / 4))
      (abs_nonneg lam)).trans hweight
  · by_cases hs0 : 0 ≤ barS Λ r0 vStar D₀ Ω0 r0 u
    · exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow ht.1 ht.2 (by norm_num : (0 : ℝ) ≤ 1 / 50)) hs0).trans hs
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ht.1 _) (le_of_not_ge hs0)).trans heps

/-- Selected-tail analytic helper for BP-INST#apply-TSC, p=5.
This helper takes already selected curve, energy and choice tails. The full
existential source interface is in SourceCutoffs.lean. The actual source inverse
and covariance theorem discharge the criterion's five hypotheses. -/
theorem bpInst_applyTSC_of_inputs {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (lam : ℝ) (_hlam : lam ≠ 0) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar lam) D Ω2 r φ)
    (epsPrime v0Prime uC uPrime uDprime : ℝ) (hepsPrime : 0 ≤ epsPrime) :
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
        100 * lam^2 * q.2^11 * Real.exp (2 * b q.1) ∧
      (∫ t in (0 : ℝ)..q.2,
        |θL (q.1, t) - θ0 (q.1, t) - Real.exp (bL (q.1, t)) *
          (θL (-vStar, t) - θ0 (-vStar, t))|^2) ≤
        lam^2 * q.2 ^ (10 + 4 / 3 : ℝ) * Real.exp (2 * b q.1) ∧
      (|q.1| / 2 ≤ rB q ∧ rB q ≤ |q.1|) ∧
      (γ0 (q.1, 0) ≤ γL q ∧ γL q ≤ 2 * γ0 (q.1, 0)) ∧
      ((1 / 2 : ℝ) ≤ |partialU DB rB q| ∧ |partialU DB rB q| ≤ 1) ∧
      Real.exp (-b q.1) / 6 ≤ partialV DB rB q),
    ∀ (hCurveTail : ContinuousOn vSharp (Ico (-vStar) 0) ∧
      (∀ u ∈ Ico (-vStar) 0, 0 < vSharp u ∧
        |lam| * (vSharp u)^5 = Real.exp (-b u) * |u| ^ (1 / 2 - 1 / 50 : ℝ) * Real.sqrt (γ0 (u, 0))) ∧
      Tendsto vSharp (𝓝[<] 0) (𝓝 0) ∧ uC ∈ Ioo (-vStar) 0 ∧
      ∀ u ∈ Ico uC 0, (u, vSharp u) ∈ P),
    ∀ (hEtaTail : ∀ u ∈ Ico uC 0, |u| ≤ uPrime →
      partialV DB mL (u, vSharp u) =
        4 * |partialU DB rB (u, vSharp u)| * (γL (u, vSharp u))⁻¹ *
          (θL (u, vSharp u))^2 * partialV DB rB (u, vSharp u) ∧
      (θL (u, vSharp u))^2 * Real.exp (-b u) / (6 * γ0 (u, 0)) ≤ partialV DB mL (u, vSharp u) ∧
      (c1 / (6 * (-Λ))) * vSharp u * Real.exp (-b u) * |u| ^ (-1 - 1 / 25 : ℝ) ≤ ηL u ∧
      0 < δL u ∧ δL u ≤ 20 * vSharp u * Real.exp (-b u) * |u|⁻¹ ∧
      20 * vSharp u * Real.exp (-b u) * |u|⁻¹ ≤ 20 * vSharp u * |u| / vStar^2),
    ∀ (hChoiceTail : uDprime ∈ Ioo (-vStar) 0 ∧ uC ≤ uDprime ∧ -uPrime ≤ uDprime ∧
      (∀ u ∈ Ico uDprime 0, (c1 / (120 * (-Λ))) * |u| ^ (-1 / 25 : ℝ) ≤ ηL u / δL u ∧
        1 < (c1 / (120 * (-Λ))) * |u| ^ (-1 / 25 : ℝ) ∧ δL u ≤ 1 / 10) ∧
      (∀ u ∈ Ico uC 0, |u| < (c1 / (120 * (-Λ)))^25 →
        1 < (c1 / (120 * (-Λ))) * |u| ^ (-1 / 25 : ℝ)) ∧
      (∀ u ∈ Ico uC 0, |u| ≤ uPrime → vSharp u * |u| ≤ vStar^2 / 200 → δL u ≤ 1 / 10)),
    ∀ uBar ∈ Ico uDprime 0,
      ∃ q ∈ D, incomingInverse r0 vStar uBar ≤ q.1 ∧ q.1 < vStar ∧
        vStar ≤ q.2 ∧ q.2 ≤ vStar + vSharp uBar ∧ partialV D r q < 0 := by
  dsimp only
  intro BP_RED BP_CONE BP_PERT hCurveTail
    hEtaTail hChoiceTail u hu
  obtain ⟨hf, -⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hD₀Dom
  have hui : u ∈ Ico (-vStar) 0 :=
    ⟨hChoiceTail.1.1.le.trans hu.1, hu.2⟩
  have huC : u ∈ Ico uC 0 := ⟨hChoiceTail.2.1.trans hu.1, hu.2⟩
  have hcurve := hCurveTail.2.1 u hui
  have hqP := hCurveTail.2.2.2.2 u huC
  have hua := hf.mapsTo_inv hui
  have hqD := BP_PERT.1 hqP
  have hDu := BP_RED.2.2.1
  have hcov := (bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 lam hm hDu).2
  have hpoint := barPoint_mem hΛ hvStar hm0 hD₀Dom hDu hm.1.2.1 hqD
  have hline := BP_RED.2.2.2
  have hzero := hline (incomingInverse r0 vStar u) hua
  have hmap0 : barMap r0 vStar (incomingInverse r0 vStar u, vStar) = (u, 0) := by
    simp only [barMap, hf.rightInvOn hui, sub_self]
  have hmass0 := (hcov _ hzero.1 le_rfl).1
  have hmassv := (hcov _ hpoint.1 (by linarith [hcurve.1])).1
  rw [hmap0] at hmass0
  rw [hpoint.2] at hmassv
  have hdelta := (hEtaTail u huC (by
    rw [abs_of_neg hu.2]; linarith [hChoiceTail.2.2.1, hu.1])).2.2.2.1
  have hchoice := hChoiceTail.2.2.2.1 u hu
  have heta :
      (barPull r0 vStar r (u, sourceVSharp Λ r0 vStar D₀ Ω0 lam u) /
        barPull r0 vStar r (u, 0) - 1) <
      (hawkingMass Λ (barD r0 vStar D) (barO r0 vStar Ω2) (barPull r0 vStar r)
          (u, sourceVSharp Λ r0 vStar D₀ Ω0 lam u) -
       hawkingMass Λ (barD r0 vStar D) (barO r0 vStar Ω2) (barPull r0 vStar r) (u, 0)) /
        ((-Λ) * barPull r0 vStar r (u, sourceVSharp Λ r0 vStar D₀ Ω0 lam u)^2) := by
    have hh := hchoice.2.1.trans_le hchoice.1
    have hh' := (lt_div_iff₀ hdelta).mp hh
    simpa only [one_mul] using hh'
  have hcriterion := Tsc228.bpTsc hm hΛ hua.2 le_rfl
    (show vStar < vStar + sourceVSharp Λ r0 vStar D₀ Ω0 lam u by linarith [hcurve.1])
    (show vStar + sourceVSharp Λ r0 vStar D₀ Ω0 lam u ≤ 2 * R by
      have := (hm.1.2.1 hpoint.1).2.2; simpa [add_comm] using this)
    (fun t ht => (hline t ⟨hua.1.trans ht.1, ht.2⟩).1)
    (by simpa [add_comm] using hpoint.1) BP_CONE.1.2
    (fun t ht => BP_CONE.2.2.1 t ⟨hua.1.trans ht.1, ht.2⟩)
    (by
      intro v hv
      have htP := perturbedRegion_vertical hepsPrime hqP
        (show v - vStar ∈ Icc 0 (sourceVSharp Λ r0 vStar D₀ Ω0 lam u) by
          constructor <;> linarith [hv.1, hv.2])
      have htD := barPoint_mem hΛ hvStar hm0 hD₀Dom hDu hm.1.2.1 (BP_PERT.1 htP)
      have he := (hcov (incomingInverse r0 vStar u, v) (by simpa using htD.1) hv.1).2.2.1
      have hmap : barMap r0 vStar (incomingInverse r0 vStar u, v) = (u, v - vStar) := by
        simp only [barMap, hf.rightInvOn hui]
      rw [hmap] at he
      exact he ▸ (BP_PERT.2 _ htP).1)
    (by
      dsimp only [BpTsc.relativeWidth, BpTsc.eta, BpTsc.massDifference]
      rw [abs_of_neg hΛ]
      have hδ := hchoice.2.2
      dsimp only [barPull] at hdelta hδ heta
      rw [zero_add] at hdelta hδ heta
      rw [hmassv, hmass0] at heta
      simpa only [add_comm] using And.intro hdelta (And.intro hδ heta))
  obtain ⟨q, hq, ht⟩ := hcriterion.2
  exact ⟨q, hq.1, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2, ht⟩

end CriticalCollapse.BpChainC
