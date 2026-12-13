module

import CriticalCollapse.Proofs.BondiConv2.Formulas
import CriticalCollapse.Proofs.P66ExtA.FinitePrescribedConsequences
import CriticalCollapse.Proofs.P66ExtA.StandingOutgoingCone
public import CriticalCollapse.Proofs.Skel.EXT_BD2
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition_c1_differences_exterior
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition_bondi_c2_differences_exterior

public section

namespace CriticalCollapse.Cond

set_option linter.unusedVariables false in
/-- `EXT_BD2` already supplies all six comparisons with the C¹ bounds as premises.
The C¹ predecessor argument is retained for the audited dependency interface. -/
theorem P_exterior_region_epsilon_proposition_bondi_c2_differences_exterior_of_skel
    (h_EXT_BD2 : Skel.EXT_BD2)
    (h_P_exterior_region_epsilon_proposition_c1_differences_exterior :
      Skel.P_exterior_region_epsilon_proposition_c1_differences_exterior) :
    Skel.P_exterior_region_epsilon_proposition_bondi_c2_differences_exterior := by
  unfold Skel.P_exterior_region_epsilon_proposition_bondi_c2_differences_exterior
  unfold Skel.EXT_BD2 at h_EXT_BD2
  exact h_EXT_BD2

end CriticalCollapse.Cond
