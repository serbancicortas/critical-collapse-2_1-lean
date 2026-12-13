module

public import CriticalCollapse.Proofs.Skel.P_r_double_null_difference_on_c0
public import CriticalCollapse.Proofs.Skel.P_r_double_null_difference_on_c0_transport_chain
public import CriticalCollapse.Proofs.Skel.RM61

public section

namespace CriticalCollapse.Cond

set_option autoImplicit false

set_option linter.unusedVariables false in
/-- RM61 gives all four bounds in Remark 6.1. The transport-chain parameter records
the other predecessor in the audited interface. -/
theorem P_r_double_null_difference_on_c0_of_skel
    (h_P_r_double_null_difference_on_c0_transport_chain :
      Skel.P_r_double_null_difference_on_c0_transport_chain)
    (h_RM61 : Skel.RM61) : Skel.P_r_double_null_difference_on_c0 :=
  h_RM61

end CriticalCollapse.Cond
