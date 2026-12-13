module

public import CriticalCollapse.Proofs.BondiConv2.Formulas
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_2_proposition_bondi_differences_strip
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_2_proposition_c_in_convergence
public import CriticalCollapse.Proofs.Skel.RIIE2_CIN

public section

namespace CriticalCollapse.Cond

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- `RIIE2_CIN` supplies the full conclusion at the audited cutoffs.
The strip-difference parameter belongs to the fixed interface. -/
theorem P_region_ii_epsilon_part_2_proposition_c_in_convergence_of_skel
    (h_P_region_ii_epsilon_part_2_proposition_bondi_differences_strip :
      Skel.P_region_ii_epsilon_part_2_proposition_bondi_differences_strip)
    (h_RIIE2_CIN : Skel.RIIE2_CIN) :
    Skel.P_region_ii_epsilon_part_2_proposition_c_in_convergence :=
  h_RIIE2_CIN

end CriticalCollapse.Cond
