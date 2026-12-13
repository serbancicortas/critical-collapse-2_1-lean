module

public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps
public import CriticalCollapse.Proofs.Skel.EXT_C1
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_2_proposition
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_improve_a3_gamma
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_c_in_convergence
public import CriticalCollapse.Proofs.Skel.BNASM_CINEXT
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_improve_a4_dvr
public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition_c_in_convergence_exterior
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition
public import CriticalCollapse.Proofs.Skel.BN_05e
public import CriticalCollapse.Proofs.Skel.BN_10

import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps.Main
import CriticalCollapse.Proofs.CondEXT_C1.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_bondi_c2_differences.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_improve_a3_gamma.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_c_in_convergence.Convergence
import CriticalCollapse.Proofs.CondBNASM_CINEXT.ExteriorConvergence
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_improve_a4_dvr.A4Dvr
import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition_c_in_convergence_exterior.Convergence
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.NativeProposition
import CriticalCollapse.Proofs.CondBN_05e.Main
import CriticalCollapse.Proofs.CondBN_10.Main
import CriticalCollapse.Proofs.RIBridge.Main
import CriticalCollapse.Proofs.FrontierSEG1.Main
import CriticalCollapse.Proofs.FrontierSEG2.Main
import CriticalCollapse.Proofs.FrontierSEG4.Main
import CriticalCollapse.Proofs.FrontierSEG5.Main
import CriticalCollapse.Proofs.FrontierSEG6.Main
import CriticalCollapse.Proofs.FrontierSEG7.Main
import CriticalCollapse.Proofs.FrontierSEG8.Main
import CriticalCollapse.Proofs.FrontierSEG9.Main

@[expose] public section

namespace CriticalCollapse.FrontierSEG10

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps:
First-strip existence, regularity and corrected-chart estimates. -/
theorem regionIIEpsilonPart1Proposition_existenceAndC3UVEps :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps :=
  Cond.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps_of_skel
    RIBridge.regionI_skel FrontierSEG2.riiE1E FrontierSEG1.rrF1Ch

/-- Graph node EXT-C1 (EXTE-CLOSE §3.6):
First-order exterior difference estimates. -/
theorem extC1 : CriticalCollapse.Skel.EXT_C1 :=
  Cond.EXT_C1_of_skel FrontierSEG5.extBoot

/-- Graph node P:region-ii-epsilon-part-1-proposition#bondi-c2-differences (L.2614–2622):
Second-order Bondi differences on the first strip. -/
theorem regionIIEpsilonPart1Proposition_bondiC2Differences :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences :=
  Cond.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences_of_skel
    FrontierSEG2.regionIEpsilonProposition_bondiDifferences
    FrontierSEG4.regionIIEpsilonPart1Proposition_bondiDr2PhiTransport
    FrontierSEG4.regionIIEpsilonPart1Proposition_c1DifferenceDoubleNull
    regionIIEpsilonPart1Proposition_existenceAndC3UVEps
    FrontierSEG4.riiE1Bd FrontierSEG1.rrF1S1

/-- Graph node P:region-ii-epsilon-part-1-proposition#improve-a1-a2-energy (L.2583):
Improvement of the two first-strip difference energy bounds. -/
theorem regionIIEpsilonPart1Proposition_improveA1A2Energy :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy :=
  Cond.P_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy_of_skel
    RIBridge.regionI_skel regionIIEpsilonPart1Proposition_existenceAndC3UVEps

/-- Graph node P:region-ii-epsilon-part-2-proposition (L.2636–2765):
Proposition 6.5 on the prescribed maximal mixed development. -/
theorem regionIIEpsilonPart2Proposition :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_2_proposition :=
  FrontierSEG7.regionIIEpsilonPart2Proposition

/-- Graph node P:region-ii-epsilon-part-1-proposition#improve-a3-gamma (L.2585–2596):
Improvement of the first-strip lapse bootstrap bound. -/
theorem regionIIEpsilonPart1Proposition_improveA3Gamma :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition_improve_a3_gamma :=
  Cond.P_region_ii_epsilon_part_1_proposition_improve_a3_gamma_of_skel
    FrontierSEG8.o2A3 RIBridge.regionI_skel
    regionIIEpsilonPart1Proposition_existenceAndC3UVEps FrontierSEG9.rr64C2w

/-- Graph node P:region-ii-epsilon-part-1-proposition#c-in-convergence (L.2625–2629):
Equal-radius scalar convergence on the first-strip incoming cone. -/
theorem regionIIEpsilonPart1Proposition_cInConvergence :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition_c_in_convergence :=
  Cond.P_region_ii_epsilon_part_1_proposition_c_in_convergence_of_skel
    regionIIEpsilonPart1Proposition_bondiC2Differences FrontierSEG4.riiE1Cin FrontierSEG4.rr64D

/-- Graph node BNASM-CINEXT (BNASM-CLOSE §5.2):
Exterior incoming-cone convergence at equal radius. -/
theorem bnasmCinext : CriticalCollapse.Skel.BNASM_CINEXT :=
  Cond.BNASM_CINEXT_of_skel
    FrontierSEG6.exteriorRegionEpsilonProposition_bondiC2DifferencesExterior
    FrontierSEG6.exteriorRegionEpsilonProposition_c1DifferencesExterior
    FrontierSEG2.regionIEpsilonProposition_cInConvergence
    regionIIEpsilonPart1Proposition_cInConvergence
    FrontierSEG6.regionIIEpsilonPart2Proposition_cInConvergence

/-- Graph node P:region-ii-epsilon-part-1-proposition#improve-a4-dvr (L.2598–2605):
Improvement of the outgoing radius derivative bound. -/
theorem regionIIEpsilonPart1Proposition_improveA4Dvr :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition_improve_a4_dvr :=
  Cond.P_region_ii_epsilon_part_1_proposition_improve_a4_dvr_of_skel
    FrontierSEG8.o2M2 regionIIEpsilonPart1Proposition_improveA3Gamma FrontierSEG9.rr64C2w

/-- Graph node P:exterior-region-epsilon-proposition#c-in-convergence-exterior (L.2844–2848):
Exterior equal-radius convergence on the incoming cone. -/
theorem exteriorRegionEpsilonProposition_cInConvergenceExterior :
    CriticalCollapse.Skel.P_exterior_region_epsilon_proposition_c_in_convergence_exterior :=
  Cond.P_exterior_region_epsilon_proposition_c_in_convergence_exterior_of_skel
    bnasmCinext FrontierSEG6.exteriorRegionEpsilonProposition_bondiC2DifferencesExterior

/-- Graph node P:region-ii-epsilon-part-1-proposition#difference-bootstrap-closure (L.2574–2605):
Closure of the first-strip difference bootstrap. -/
theorem regionIIEpsilonPart1Proposition_differenceBootstrapClosure :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure :=
  Cond.P_region_ii_epsilon_part_1_proposition_difference_bootstrap_closure_of_skel
    FrontierSEG9.o2Boot regionIIEpsilonPart1Proposition_improveA1A2Energy
    regionIIEpsilonPart1Proposition_improveA3Gamma regionIIEpsilonPart1Proposition_improveA4Dvr

/-- Graph node P:region-ii-epsilon-part-1-proposition (L.2561–2630):
Proposition 6.4 on the prescribed first strip. -/
theorem regionIIEpsilonPart1Proposition :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition :=
  Cond.P_region_ii_epsilon_part_1_proposition_of_skel
    regionIIEpsilonPart1Proposition_bondiC2Differences
    regionIIEpsilonPart1Proposition_cInConvergence
    FrontierSEG4.regionIIEpsilonPart1Proposition_c1DifferenceDoubleNull
    regionIIEpsilonPart1Proposition_differenceBootstrapClosure
    regionIIEpsilonPart1Proposition_existenceAndC3UVEps FrontierSEG2.riiE1E

/-- Graph node BN-05e (BRANCH-NEGATIVE §BN-05e):
Assembly of the incoming-cone convergence estimates. -/
theorem bn05e : CriticalCollapse.Skel.BN_05e :=
  Cond.BN_05e_of_skel
    exteriorRegionEpsilonProposition_cInConvergenceExterior
    FrontierSEG6.exteriorRegionEpsilonProposition_c1DifferencesExterior
    FrontierSEG2.regionIEpsilonProposition_cInConvergence
    regionIIEpsilonPart1Proposition_cInConvergence
    FrontierSEG6.regionIIEpsilonPart2Proposition_cInConvergence

/-- Graph node BN-10 (BRANCH-NEGATIVE §BN-10):
Incoming-cone Jacobian bounds for the negative branch. -/
theorem bn10 : CriticalCollapse.Skel.BN_10 :=
  Cond.BN_10_of_skel bn05e

end CriticalCollapse.FrontierSEG10
