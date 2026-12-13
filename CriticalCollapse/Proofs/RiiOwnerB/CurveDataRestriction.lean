module

public import CriticalCollapse.Proofs.Rii283.XiData
public import CriticalCollapse.Proofs.RiiOwnerB.GlobalBootstrapData

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set

/-- Graph node RII-DVPHI-B and its source consumers: restriction preserves
all eight clauses of the original source curve datum, with derivatives taken
within the target carrier. -/
theorem curveData_restrict {c Λ uIn A : ℝ} {D S : Set (ℝ × ℝ)}
    {O R Φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D O R Φ) (hS : UniqueDiffOn ℝ S)
    (hSD : S ⊆ D) (hCS : curveC c Λ uIn ⊆ S)
    (hdata : HasCurveCData c Λ uIn D A O R Φ) : HasCurveCData c Λ uIn S A O R Φ := by
  intro p hp
  have hpS := hCS hp
  have hR := hsol.2.2.2.1.differentiableOn (by norm_num)
  have hΦ := hsol.2.2.2.2.1.differentiableOn (by norm_num)
  have eRu := Model2.partialU_subset hSD hS hpS (hR p (hSD hpS))
  have eRv := Model2.partialV_subset hSD hS hpS (hR p (hSD hpS))
  have eΦu := Model2.partialU_subset hSD hS hpS (hΦ p (hSD hpS))
  have eΦv := Model2.partialV_subset hSD hS hpS (hΦ p (hSD hpS))
  simpa only [eRu,eRv,eΦu,eΦv] using hdata p hp

end CriticalCollapse.RiiOwnerB
