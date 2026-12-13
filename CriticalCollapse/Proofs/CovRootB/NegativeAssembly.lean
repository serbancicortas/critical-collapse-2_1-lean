module

public import CriticalCollapse.Proofs.CovRootB.MaximalTransfer

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set

/-- Graph node COV-ROOT#non-collapse (BRANCH-NEGATIVE L.359–381): a
development on the entire finite triangle is already maximal, since every
development is contained in that same triangle by its frozen definition. -/
theorem covRoot_fullDomainMaximal {k : ℕ} {Λ rIn : ℝ} {phi : ℝ → ℝ}
    {O r psi : ℝ × ℝ → ℝ}
    (h : IsDevelopment k Λ rIn phi (domainOfDependence rIn) O r psi) :
    IsMaximalDevelopment k Λ rIn phi (domainOfDependence rIn) O r psi := by
  refine ⟨h, ?_⟩
  intro D O' r' psi' hd hsub _ _ _
  exact Subset.antisymm hd.2.1 hsub

/-- Graph node COV-ROOT#non-collapse (BRANCH-NEGATIVE L.377–381):
prove the consumed BN-13 conclusion from the exact full-triangle
development conclusion of BN-12 and landed maximal uniqueness. -/
theorem covRoot_bn13_of_developments {Λ rIn eps : ℝ} {phi : ℝ → ℝ → ℝ}
    (hBN12 : ∀ lam ∈ Ioo (-eps) 0, ∃ O r psi : ℝ × ℝ → ℝ,
      IsDevelopment 3 Λ rIn (phi lam) (domainOfDependence rIn) O r psi) :
    ∀ lam ∈ Ioo (-eps) 0,
      (∃ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phi lam) D O r psi) ∧
      ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phi lam) D O r psi →
        D = domainOfDependence rIn := by
  intro lam hlam
  obtain ⟨O, r, psi, hd⟩ := hBN12 lam hlam
  have hm := covRoot_fullDomainMaximal hd
  exact ⟨⟨_, O, r, psi, hm⟩, fun D O' r' psi' hm' =>
    (covRoot_maximalAgreement hm D O' r' psi' hm').1⟩

/-- Graph node COV-ROOT#non-collapse (COVERING L.343): all maximal
negative members have no singularity once BN-12 constructs a classical C3
development on the entire triangle. No separate BN-13 premise remains. -/
theorem covRoot_nonCollapse_fromDevelopment_of_inputs
    {Λ rIn eps : ℝ} {phi : ℝ → ℝ → ℝ}
    (hBN12 : ∀ lam ∈ Ioo (-eps) 0, ∃ O r psi : ℝ × ℝ → ℝ,
      IsDevelopment 3 Λ rIn (phi lam) (domainOfDependence rIn) O r psi) :
    ∀ lam ∈ Ioo (-eps) 0, ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (phi lam) D O r psi → ¬ FormsSingularity rIn D := by
  exact covRoot_nonCollapse_of_inputs (covRoot_bn13_of_developments hBN12)

/-- Graph node COV-ROOT#exist-maximal (COVERING L.341): maximalize
the three constructed developments using landed GT-21; the negative member
is supplied by BN-12 on the full finite triangle. -/
theorem covRoot_existMaximal_fromDevelopments_of_inputs
    {Λ rIn eps : ℝ} {phi : ℝ → ℝ → ℝ}
    (hB0_MAIN : ∃ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (phi 0) D O r psi)
    (hBN12 : ∀ lam ∈ Ioo (-eps) 0, ∃ O r psi : ℝ × ℝ → ℝ,
      IsDevelopment 3 Λ rIn (phi lam) (domainOfDependence rIn) O r psi)
    (hBP_EXIST_lam : ∀ lam ∈ Ioo 0 eps,
      ∃ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsDevelopment 3 Λ rIn (phi lam) D O r psi) :
    ∀ lam ∈ Ioo (-eps) eps,
      ∃ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phi lam) D O r psi := by
  exact covRoot_existMaximal_of_inputs hB0_MAIN
    (covRoot_bn13_of_developments hBN12) hBP_EXIST_lam

end CriticalCollapse.CovRootB
