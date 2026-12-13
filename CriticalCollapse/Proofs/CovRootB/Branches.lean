module

public import CriticalCollapse.Proofs.Gt21Fix188.Main
public import CriticalCollapse.Model.IsLocallyNaked
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set

/-- Graph node COV-ROOT#exist-maximal (COVERING L.341): split the parameter
into its three branches; apply the landed GT-21 to the explicit BP development. -/
theorem covRoot_existMaximal_of_inputs {Λ rIn eps : ℝ} {phi : ℝ → ℝ → ℝ}
    (hB0_MAIN : ∃ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (phi 0) D O r psi)
    (hBN13 : ∀ lam ∈ Ioo (-eps) 0,
      (∃ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phi lam) D O r psi) ∧
      ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phi lam) D O r psi → D = domainOfDependence rIn)
    (hBP_EXIST_lam : ∀ lam ∈ Ioo 0 eps,
      ∃ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsDevelopment 3 Λ rIn (phi lam) D O r psi) :
    ∀ lam ∈ Ioo (-eps) eps,
      ∃ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phi lam) D O r psi := by
  intro lam hlam
  rcases lt_trichotomy lam 0 with hn | hz | hp
  · exact (hBN13 lam ⟨hlam.1, hn⟩).1
  · simpa only [hz] using hB0_MAIN
  · have hm := (GtChain176.gt21 (hBP_EXIST_lam lam ⟨hp, hlam.2⟩)).2.1
    exact ⟨_, _, _, _, hm.1⟩

/-- Graph node COV-ROOT#locally-naked (COVERING L.342): B0-MAIN's
positive outgoing expansion and B0-BDRY's full boundary segment realize the
frozen predicate, with the strict outer-cutoff inequality from COV-CUT0. -/
theorem covRoot_locallyNaked_of_inputs {rIn vStar : ℝ} {D : Set (ℝ × ℝ)}
    {r : ℝ × ℝ → ℝ}
    (hB0_MAIN : D ≠ domainOfDependence rIn ∧ ∀ p ∈ D, 0 < partialV D r p)
    (hCOV_CUT0 : vStar < 2 * rIn)
    (hB0_BDRY : (vStar, vStar) ∈ centerEndpoint D ∧
      closure D \ D = {vStar} ×ˢ Icc vStar (2 * rIn)) :
    IsLocallyNaked rIn D r := by
  refine ⟨hB0_MAIN.1, ?_, (vStar, vStar), hB0_BDRY.1, hCOV_CUT0, ?_⟩
  · rintro ⟨p, hp, ht⟩
    exact (hB0_MAIN.2 p hp).not_gt ht
  · intro v hv
    rw [hB0_BDRY.2]
    exact ⟨rfl, hv.1.le, hv.2⟩

/-- Graph node COV-ROOT#non-collapse (COVERING L.343): BN-13 gives the
entire domain of dependence for every maximal negative-parameter development. -/
theorem covRoot_nonCollapse_of_inputs {Λ rIn eps : ℝ} {phi : ℝ → ℝ → ℝ}
    (hBN13 : ∀ lam ∈ Ioo (-eps) 0,
      (∃ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phi lam) D O r psi) ∧
      ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phi lam) D O r psi → D = domainOfDependence rIn) :
    ∀ lam ∈ Ioo (-eps) 0, ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (phi lam) D O r psi → ¬ FormsSingularity rIn D := by
  intro lam hlam D O r psi hm
  exact fun hs => hs ((hBN13 lam hlam).2 D O r psi hm)

/-- Graph node COV-ROOT#centre-profile (COVERING L.165–173, L.345):
transfer the constructed centre profile to every maximal development. Equality
of fields is required only on the development; the interval integral ignores
its endpoint, which need not belong to that domain. -/
theorem covRoot_centreProfile_of_inputs {n : ℕ} {Λ rIn vStar : ℝ} {phiZero : ℝ → ℝ}
    {D0 : Set (ℝ × ℝ)} {O0 r0 psi0 : ℝ × ℝ → ℝ}
    (hCOV_GAUGE : D0 = domainOfDependence rIn ∩ {p | p.1 < vStar} ∧
      ∀ s : ℝ, (s, s) ∈ D0 →
        psi0 (s, s) = -Real.sqrt ((2 * n - 1) / (2 * n)) *
          Real.log (∫ σ in s..vStar, Real.sqrt (O0 (σ, σ))))
    (hB0_BDRY : (vStar, vStar) ∈ centerEndpoint D0)
    (hCOV_CUT0 : vStar < 2 * rIn)
    (hB0_ALLMAX : ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn phiZero D O r psi →
      D = D0 ∧ EqOn O O0 D0 ∧ EqOn r r0 D0 ∧ EqOn psi psi0 D0) :
    ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn phiZero D O r psi →
      ∃ b ∈ centerEndpoint D, ∀ s : ℝ, (s, s) ∈ D →
        psi (s, s) = -Real.sqrt ((2 * n - 1) / (2 * n)) *
          Real.log (∫ σ in s..b.1, Real.sqrt (O (σ, σ))) := by
  intro D O r psi hm
  obtain ⟨hD, hO, _, hpsi⟩ := hB0_ALLMAX D O r psi hm
  subst D
  refine ⟨(vStar, vStar), hB0_BDRY, ?_⟩
  intro s hs
  have hs' := hs
  rw [hCOV_GAUGE.1] at hs'
  have hslt : s < vStar := hs'.2
  have hint : (∫ σ in s..vStar, Real.sqrt (O (σ, σ))) =
      ∫ σ in s..vStar, Real.sqrt (O0 (σ, σ)) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hslt.le
    intro σ hσ
    apply congrArg Real.sqrt
    apply hO
    rw [hCOV_GAUGE.1]
    exact ⟨⟨le_trans hs'.1.1 hσ.1.le, le_rfl, hσ.2.le.trans hCOV_CUT0.le⟩, hσ.2⟩
  rw [hpsi hs, hCOV_GAUGE.2 s hs]
  change _ = _ * Real.log (∫ σ in s..vStar, Real.sqrt (O (σ, σ)))
  rw [hint]

end CriticalCollapse.CovRootB
