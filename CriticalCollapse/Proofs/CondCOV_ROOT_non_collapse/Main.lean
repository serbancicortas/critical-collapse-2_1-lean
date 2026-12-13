module

public import CriticalCollapse.Proofs.Skel.BN_13
public import CriticalCollapse.Proofs.Skel.BN_THM
public import CriticalCollapse.Proofs.Skel.COV_CUTm
public import CriticalCollapse.Proofs.Skel.COV_EPS
public import CriticalCollapse.Proofs.Skel.COV_ROOT_non_collapse

@[expose] public section

namespace CriticalCollapse.Cond

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- The audited covering interface supplies the full-domain conclusion of BN-13
for each negative parameter. This directly excludes `FormsSingularity`. -/
theorem COV_ROOT_non_collapse_of_skel (h_BN_13 : Skel.BN_13)
    (h_BN_THM : Skel.BN_THM) (h_COV_CUTm : Skel.COV_CUTm) (h_COV_EPS : Skel.COV_EPS) :
    Skel.COV_ROOT_non_collapse := by
  intro Λ rIn eps phi hNegative lam hlam D Ω r ψ hMax hSingularity
  exact hSingularity ((hNegative lam hlam).2 D Ω r ψ hMax)

end CriticalCollapse.Cond
