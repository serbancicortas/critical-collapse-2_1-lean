module

public import CriticalCollapse.Proofs.NonColl.IntegralFullWidthSource
public import CriticalCollapse.Proofs.Skel.BN_05d
public import CriticalCollapse.Proofs.Skel.BN_05e
public import CriticalCollapse.Proofs.Skel.P_r_double_null_difference_on_c0
public import CriticalCollapse.Proofs.Skel.P_main_noncollapsing_proposition_convergence_on_c_in
public import CriticalCollapse.Proofs.Skel.BN_15
public import CriticalCollapse.Proofs.Skel.BN_16
public import CriticalCollapse.Proofs.Skel.BN_19
public import CriticalCollapse.Proofs.Skel.BN_REG
public import CriticalCollapse.Proofs.Skel.BN_THM
public import CriticalCollapse.Proofs.Skel.COV_V6
public import CriticalCollapse.Proofs.Skel.COV_CUTm
public import CriticalCollapse.Proofs.Skel.COV_EPS
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition
public import CriticalCollapse.Proofs.Skel.COV_NEGFAM
import CriticalCollapse.Proofs.CondCOV_ROOT.NegativeFamilyStability

@[expose] public section

namespace CriticalCollapse.Cond

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- COV-NEGFAM with the predecessor list. Proposition 6.4 supplies the
first-strip comparison at zero. Stability gives continuity of the same
retained family at each strictly negative parameter. -/
theorem COV_NEGFAM_of_skel
    (h_P_main_noncollapsing_proposition_existence_single_solution :
      type_of% @NonColl.mainNoncollapsingProposition_integralFullWidth)
    (h_BN_05d : Skel.BN_05d)
    (h_BN_05e : Skel.BN_05e)
    (h_P_r_double_null_difference_on_c0 : Skel.P_r_double_null_difference_on_c0)
    (h_P_main_noncollapsing_proposition_convergence_on_c_in :
      Skel.P_main_noncollapsing_proposition_convergence_on_c_in)
    (h_BN_15 : Skel.BN_15)
    (h_BN_16 : Skel.BN_16)
    (h_BN_19 : Skel.BN_19)
    (h_BN_REG : Skel.BN_REG)
    (h_BN_THM : Skel.BN_THM)
    (h_COV_V6 : Skel.COV_V6)
    (h_COV_CUTm : Skel.COV_CUTm)
    (h_COV_EPS : Skel.COV_EPS)
    (h_P64 : Skel.P_region_ii_epsilon_part_1_proposition) : Skel.COV_NEGFAM :=
  COV_ROOT_negative_family_of_stability h_COV_V6 h_BN_05e h_BN_THM h_P64

end CriticalCollapse.Cond
