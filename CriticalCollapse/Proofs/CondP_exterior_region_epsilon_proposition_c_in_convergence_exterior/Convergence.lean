module

import CriticalCollapse.Proofs.BondiConv2.Formulas
import CriticalCollapse.Proofs.P66ExtA.FinitePrescribedConsequences
import CriticalCollapse.Proofs.P66ExtA.FinitePrescribedPriority
public import CriticalCollapse.Proofs.Skel.BNASM_CINEXT
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition_bondi_c2_differences_exterior
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition_c_in_convergence_exterior

namespace CriticalCollapse.Cond

set_option linter.unusedVariables false in
/-- The fixed-cone convergence interface already gives the exterior conclusion.
The Bondi C² interface is retained in the predecessor signature. -/
public theorem P_exterior_region_epsilon_proposition_c_in_convergence_exterior_of_skel
    (h_BNASM_CINEXT : CriticalCollapse.Skel.BNASM_CINEXT)
    (h_P_exterior_region_epsilon_proposition_bondi_c2_differences_exterior :
      CriticalCollapse.Skel.P_exterior_region_epsilon_proposition_bondi_c2_differences_exterior) :
    CriticalCollapse.Skel.P_exterior_region_epsilon_proposition_c_in_convergence_exterior :=
  h_BNASM_CINEXT

end CriticalCollapse.Cond
