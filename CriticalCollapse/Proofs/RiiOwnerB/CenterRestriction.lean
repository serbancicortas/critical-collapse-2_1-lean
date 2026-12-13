module

public import CriticalCollapse.Proofs.Rii283.SourceRestriction
public import CriticalCollapse.Section2.HasCenterData

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set

/-- Graph node P:main-proposition-region-ii#bootstrap-closure-II and its
source consumers: restriction of the full frozen centre datum preserves
every normal jet, using unique within-domain derivatives. -/
theorem centerData_restrict {D S : Set (ℝ × ℝ)} {Λ : ℝ}
    {O R Φ : ℝ × ℝ → ℝ} {a : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D O R Φ) (hS : UniqueDiffOn ℝ S) (hSD : S ⊆ D)
    (hdata : HasCenterData D a O R Φ) : HasCenterData S a O R Φ := by
  have hO := hsol.2.2.1.differentiableOn (by norm_num)
  have hR := hsol.2.2.2.1.differentiableOn (by norm_num)
  have hΦ := hsol.2.2.2.2.1.differentiableOn (by norm_num)
  refine ⟨fun p hp => hdata.1 p (hSD hp), ?_⟩
  intro p hp he
  rw [Model2.partialV_subset hSD hS hp (hR p (hSD hp)),
    Model2.partialU_subset hSD hS hp (hΦ p (hSD hp)),
    Model2.partialV_subset hSD hS hp (hΦ p (hSD hp)),
    Model2.partialU_subset hSD hS hp (hO p (hSD hp)),
    Model2.partialV_subset hSD hS hp (hO p (hSD hp))]
  exact hdata.2 p (hSD hp) he

end CriticalCollapse.RiiOwnerB
