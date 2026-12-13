module

public import CriticalCollapse.Proofs.CovRootB.Branches

@[expose] public section

namespace CriticalCollapse.Skel

open Set

set_option autoImplicit false

/-- The non-collapse conjunct for the negative members at the common covering threshold. -/
def COV_ROOT_non_collapse : Prop :=
  ∀ {Λ rIn eps : ℝ} {phi : ℝ → ℝ → ℝ},
    (∀ lam ∈ Ioo (-eps) 0,
      (∃ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phi lam) D O r psi) ∧
      ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phi lam) D O r psi →
        D = domainOfDependence rIn) →
    ∀ lam ∈ Ioo (-eps) 0, ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (phi lam) D O r psi → ¬ FormsSingularity rIn D

end CriticalCollapse.Skel
