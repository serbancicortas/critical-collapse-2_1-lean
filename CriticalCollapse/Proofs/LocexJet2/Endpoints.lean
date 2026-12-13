module

public import CriticalCollapse.Proofs.LocexJet2.GeneralK

@[expose] public section

namespace CriticalCollapse.LocexJet2

open Set

/-- Graph node LOCEX-JET: each trace identity extends
to the closed centre segment wherever its two sides are continuous up to the endpoints.
This also applies to the complete finite jet formulas, treating each side as a trace. -/
theorem locexJet_identity_closed_extension {I : Set ℝ} {f g : ℝ → ℝ}
    (h : EqOn f g I) (hf : ContinuousOn f (closure I))
    (hg : ContinuousOn g (closure I)) : EqOn f g (closure I) :=
  h.of_subset_closure hf hg subset_closure (Subset.refl _)

/-- Graph node LOCEX-JET: the physical
restriction leaves every regular local half-domain unchanged. Thus all the new
general-K conclusions use exactly the original within-domain derivatives on such K. -/
theorem locexJet_radialDomain_halfDomain (U : Set (ℝ × ℝ)) :
    radialDomain (halfDomain U) = halfDomain U := by
  ext p
  simp only [radialDomain,halfDomain,mem_inter_iff,and_self_left]

end CriticalCollapse.LocexJet2
