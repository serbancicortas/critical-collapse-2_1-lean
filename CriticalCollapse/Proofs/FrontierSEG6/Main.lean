module

public import CriticalCollapse.Proofs.FrontierSEG6.FirstStrip
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition_difference_bootstrap_ext
public import CriticalCollapse.Proofs.Skel.EXT_D2
public import CriticalCollapse.Proofs.Skel.P_r_double_null_difference_on_c0_transport_chain
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_2_proposition_c_in_convergence
public import CriticalCollapse.Proofs.Skel.EXT_BD2
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition_c1_differences_exterior
public import CriticalCollapse.Proofs.Skel.P_r_double_null_difference_on_c0
public import CriticalCollapse.Proofs.Skel.BN_05d
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition_bondi_c2_differences_exterior

import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition_difference_bootstrap_ext.Main
import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition_c1_differences_exterior.Main
import CriticalCollapse.Proofs.CondEXT_D2.Main
import CriticalCollapse.Proofs.CondP_r_double_null_difference_on_c0_transport_chain.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition_c_in_convergence.Convergence
import CriticalCollapse.Proofs.CondEXT_BD2.Main
import CriticalCollapse.Proofs.CondP_r_double_null_difference_on_c0.Main
import CriticalCollapse.Proofs.CondBN_05d.Main
import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition_bondi_c2_differences_exterior.Main

import CriticalCollapse.Proofs.B0ChainC.BackgroundSource
import CriticalCollapse.Proofs.BnChainB.SharedBackwardRadius
import CriticalCollapse.Proofs.BnChainB.StandingBackwardRadius
import CriticalCollapse.Proofs.BondiConv2.Formulas
import CriticalCollapse.Proofs.FrontierCut.Cutoffs
import CriticalCollapse.Proofs.FrontierSEG2.Main
import CriticalCollapse.Proofs.FrontierSEG5.Main
import CriticalCollapse.Proofs.Model2.Displays
import CriticalCollapse.Proofs.Mono.Monotone
import CriticalCollapse.Proofs.NCData.CentreDatum
import CriticalCollapse.Proofs.NcAsym.Core
import CriticalCollapse.Proofs.P66ExtA.FinitePrescribedConsequences
import CriticalCollapse.Proofs.P66ExtA.FinitePrescribedPriority
import CriticalCollapse.Proofs.P66ExtA.StandingOutgoingCone
import CriticalCollapse.Proofs.P66ExtB.ActualTransferSource
import CriticalCollapse.Proofs.P66ExtB.PhysicalActualTransfer
import CriticalCollapse.Proofs.P66ExtB.PhysicalJacobian
import CriticalCollapse.Proofs.P66ExtB.PhysicalWholeConeTrace
import CriticalCollapse.Proofs.P66ExtB.SourceBackgroundJacobian
import CriticalCollapse.Proofs.Remainder.B3FinitePrescribedSource
import CriticalCollapse.Proofs.Remainder.B3PrescribedSource
import CriticalCollapse.Proofs.RiEps.BondiRestrictedClosed
import CriticalCollapse.Proofs.RrChainD.PrescribedFiniteEstimates

@[expose] public section

namespace CriticalCollapse.FrontierSEG6

/-- Graph node P:exterior-region-epsilon-proposition#difference-bootstrap-ext (L2819–2826).
The four exterior difference bootstrap bounds hold on the common rectangle. -/
theorem exteriorRegionEpsilonProposition_differenceBootstrapExt :
    CriticalCollapse.Skel.P_exterior_region_epsilon_proposition_difference_bootstrap_ext :=
  Cond.P_exterior_region_epsilon_proposition_difference_bootstrap_ext_of_skel
    FrontierSEG5.extBoot FrontierSEG5.regionIIEpsilonPart2Proposition_bondiDifferencesC0Minus

/-- Graph node EXT-D2 (EXTE-CLOSE §5.1).
The second-order double-null difference estimates hold on the common exterior rectangle. -/
theorem extD2 : CriticalCollapse.Skel.EXT_D2 :=
  Cond.EXT_D2_of_skel FrontierSEG5.extBoot

/-- Graph node P:r-double-null-difference-on-c0#transport-chain (L2769).
The transport chain gives the four difference bounds on the common zero edge. -/
theorem rDoubleNullDifferenceOnC0_transportChain :
    CriticalCollapse.Skel.P_r_double_null_difference_on_c0_transport_chain :=
  Cond.P_r_double_null_difference_on_c0_transport_chain_of_skel FrontierSEG5.rm61

/-- Graph node P:region-ii-epsilon-part-2-proposition#c-in-convergence (L2760–2764).
The scalar data on the fixed incoming cone converge through two radial derivatives at equal radius. -/
theorem regionIIEpsilonPart2Proposition_cInConvergence :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_2_proposition_c_in_convergence :=
  Cond.P_region_ii_epsilon_part_2_proposition_c_in_convergence_of_skel
    FrontierSEG5.regionIIEpsilonPart2Proposition_bondiDifferencesStrip FrontierSEG5.riiE2Cin

/-- Graph node EXT-BD2 (EXTE-CLOSE §5.2).
The six exterior Bondi difference families satisfy the estimates at same-label pairs. -/
theorem extBd2 : CriticalCollapse.Skel.EXT_BD2 :=
  Cond.EXT_BD2_of_skel FrontierSEG5.extC1 extD2

/-- Graph node P:exterior-region-epsilon-proposition#c1-differences-exterior (L2828–2832).
The exterior radius and first-derivative differences satisfy the pointwise bounds. -/
theorem exteriorRegionEpsilonProposition_c1DifferencesExterior :
    CriticalCollapse.Skel.P_exterior_region_epsilon_proposition_c1_differences_exterior :=
  Cond.P_exterior_region_epsilon_proposition_c1_differences_exterior_of_skel
    FrontierSEG5.extC1 exteriorRegionEpsilonProposition_differenceBootstrapExt

/-- Graph node P:r-double-null-difference-on-c0 (Remark 6.1, L2768–2776).
The four C¹ double-null difference estimates hold on the common zero edge. -/
theorem rDoubleNullDifferenceOnC0 : CriticalCollapse.Skel.P_r_double_null_difference_on_c0 :=
  Cond.P_r_double_null_difference_on_c0_of_skel rDoubleNullDifferenceOnC0_transportChain
    FrontierSEG5.rm61

/-- Graph node BN-05d (BRANCH-NEGATIVE, L168–171).
The fixed incoming slice has uniform radial scalar bounds through order three. -/
theorem bn05d : CriticalCollapse.Skel.BN_05d :=
  Cond.BN_05d_of_skel exteriorRegionEpsilonProposition_c1DifferencesExterior FrontierSEG2.riiE1E

/-- Graph node P:exterior-region-epsilon-proposition#bondi-c2-differences-exterior (L2834–2842).
The exterior Bondi C² differences satisfy the reviewed same-label estimates. -/
theorem exteriorRegionEpsilonProposition_bondiC2DifferencesExterior :
    CriticalCollapse.Skel.P_exterior_region_epsilon_proposition_bondi_c2_differences_exterior :=
  Cond.P_exterior_region_epsilon_proposition_bondi_c2_differences_exterior_of_skel
    extBd2 exteriorRegionEpsilonProposition_c1DifferencesExterior

end CriticalCollapse.FrontierSEG6
