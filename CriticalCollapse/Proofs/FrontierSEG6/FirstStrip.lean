module

public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_improve_a3_gamma
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_c_in_convergence

import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_bondi_c2_differences.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_improve_a3_gamma.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_c_in_convergence.Convergence
import CriticalCollapse.Proofs.FrontierSEG1.Main
import CriticalCollapse.Proofs.FrontierSEG2.Main
import CriticalCollapse.Proofs.FrontierSEG3.Main
import CriticalCollapse.Proofs.FrontierSEG4.Main
import CriticalCollapse.Proofs.RIBridge.Main

@[expose] public section

namespace CriticalCollapse.FrontierSEG6

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps (L2565, ).
The identified first-strip solution has the stated C³ estimates in its double-null coordinates. -/
theorem regionIIEpsilonPart1Proposition_existenceAndC3UVEps :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps :=
  Cond.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps_of_skel
    RIBridge.regionI_skel FrontierSEG2.riiE1E FrontierSEG1.rrF1Ch

/-- Graph node P:region-ii-epsilon-part-1-proposition#bondi-c2-differences (L2614–2622).
The first-strip Bondi fields satisfy the C² differences at the paired labels. -/
theorem regionIIEpsilonPart1Proposition_bondiC2Differences :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences :=
  Cond.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences_of_skel
    FrontierSEG2.regionIEpsilonProposition_bondiDifferences
    FrontierSEG4.regionIIEpsilonPart1Proposition_bondiDr2PhiTransport
    FrontierSEG4.regionIIEpsilonPart1Proposition_c1DifferenceDoubleNull
    regionIIEpsilonPart1Proposition_existenceAndC3UVEps FrontierSEG4.riiE1Bd FrontierSEG1.rrF1S1

/-- Graph node P:region-ii-epsilon-part-1-proposition#improve-a1-a2-energy (L2583).
The first-strip difference energy bounds improve A1 and A2. -/
theorem regionIIEpsilonPart1Proposition_improveA1A2Energy :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy :=
  Cond.P_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy_of_skel
    RIBridge.regionI_skel regionIIEpsilonPart1Proposition_existenceAndC3UVEps

/-- Graph node P:region-ii-epsilon-part-1-proposition#improve-a3-gamma (L2585–2596).
The first-strip renormalized lapse difference satisfies the improved A3 bound. -/
theorem regionIIEpsilonPart1Proposition_improveA3Gamma :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition_improve_a3_gamma :=
  Cond.P_region_ii_epsilon_part_1_proposition_improve_a3_gamma_of_skel
    FrontierSEG3.o2A3 RIBridge.regionI_skel
    regionIIEpsilonPart1Proposition_existenceAndC3UVEps FrontierSEG3.rr64C2w

/-- Graph node P:region-ii-epsilon-part-1-proposition#c-in-convergence (L2625–2629).
The first-strip scalar data on the incoming cone converge through two radial derivatives. -/
theorem regionIIEpsilonPart1Proposition_cInConvergence :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition_c_in_convergence :=
  Cond.P_region_ii_epsilon_part_1_proposition_c_in_convergence_of_skel
    regionIIEpsilonPart1Proposition_bondiC2Differences FrontierSEG4.riiE1Cin FrontierSEG4.rr64D

end CriticalCollapse.FrontierSEG6
