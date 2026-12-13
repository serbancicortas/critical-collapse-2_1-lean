module

public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_2_proposition_bondi_differences_strip
public import CriticalCollapse.Proofs.Skel.BD_CONST
public import CriticalCollapse.Proofs.Skel.RR_65_7
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy
public import CriticalCollapse.Proofs.Skel.RM61_omega
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_improve_a3_gamma
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_2_proposition_bondi_differences_c0_minus
public import CriticalCollapse.Proofs.Skel.RIIE2_CIN
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_c_in_convergence
public import CriticalCollapse.Proofs.Skel.EXT_BOOT
public import CriticalCollapse.Proofs.Skel.EXT_C1
public import CriticalCollapse.Proofs.Skel.RM61
public import CriticalCollapse.Proofs.FrontierSEG5.Exterior

import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition_bondi_differences_strip.Main
import CriticalCollapse.Proofs.CondBD_CONST.Main
import CriticalCollapse.Proofs.CondRR_65_7.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_bondi_c2_differences.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy.Main
import CriticalCollapse.Proofs.CondRM61_omega.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_improve_a3_gamma.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition_bondi_differences_c0_minus.Main
import CriticalCollapse.Proofs.CondRIIE2_CIN.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_c_in_convergence.Convergence
import CriticalCollapse.Proofs.CondRM61.Main

import CriticalCollapse.Proofs.FrontierSEG1.Main
import CriticalCollapse.Proofs.FrontierSEG2.Main
import CriticalCollapse.Proofs.FrontierSEG3.Main
import CriticalCollapse.Proofs.FrontierSEG3.RegionI
import CriticalCollapse.Proofs.FrontierSEG4.Main
import CriticalCollapse.Proofs.RIBridge.Main
import CriticalCollapse.Proofs.B0ChainA.Recovery.B0ChainA.Hyp51Source
import CriticalCollapse.Proofs.BondiConv2.Formulas
import CriticalCollapse.Proofs.Boot271.Root
import CriticalCollapse.Proofs.Defs170.BondiCoordinates
import CriticalCollapse.Proofs.FrontierGT.BondiSmall
import CriticalCollapse.Proofs.FrontierNC.CharacteristicData
import CriticalCollapse.Proofs.Ident.DvLogGamma
import CriticalCollapse.Proofs.Model2.Displays
import CriticalCollapse.Proofs.NcAsym.Core
import CriticalCollapse.Proofs.P66ExtB.ActualTransferSource
import CriticalCollapse.Proofs.P66ExtB.ApplicationFromLowerRadius
import CriticalCollapse.Proofs.P66ExtB.PhysicalActualTransfer
import CriticalCollapse.Proofs.P66ExtB.PhysicalJacobian
import CriticalCollapse.Proofs.P66ExtB.PhysicalWholeConeTrace
import CriticalCollapse.Proofs.P66ExtB.SourceBackgroundJacobian
import CriticalCollapse.Proofs.Prio1.DuPhi
import CriticalCollapse.Proofs.Prio5.PhysicalLambdaZero
import CriticalCollapse.Proofs.Prio11.CornerPhysicalStrip
import CriticalCollapse.Proofs.Prio12.Strip2PrescribedSourceRun
import CriticalCollapse.Proofs.Remainder.RectPhysical
import CriticalCollapse.Proofs.RiiEps.BackgroundClosed

@[expose] public section

namespace CriticalCollapse.FrontierSEG5

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps
(L2565, ).
The first-strip solution exists with the stated class-three regularity and estimates. -/
theorem regionIIEpsilonPart1Proposition_existenceAndC3UVEps :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps :=
  Cond.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps_of_skel
    RIBridge.regionI_skel FrontierSEG2.riiE1E FrontierSEG1.rrF1Ch

/-- Graph node P:region-ii-epsilon-part-2-proposition#bondi-differences-strip (L2732–2746).
The six Bondi difference families on the thin strip satisfy the reviewed paired estimates. -/
theorem regionIIEpsilonPart2Proposition_bondiDifferencesStrip :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_2_proposition_bondi_differences_strip :=
  Cond.P_region_ii_epsilon_part_2_proposition_bondi_differences_strip_of_skel FrontierSEG4.rr656

/-- Graph node BD-CONST (P65-BONDI-DIFFS §2.7).
The Bondi constant and corrected epsilon threshold are independent of the incoming cone. -/
theorem bdConst : CriticalCollapse.Skel.BD_CONST :=
  Cond.BD_CONST_of_skel FrontierSEG4.bdGbar FrontierSEG4.bdK FrontierSEG4.bdNphi

/-- Graph node RR-65-7 (BDFAM-CLOSE §2.5).
Five Bondi difference families satisfy the zero-edge estimates at the corrected threshold. -/
theorem rr657 : CriticalCollapse.Skel.RR_65_7 :=
  Cond.RR_65_7_of_skel bdConst FrontierSEG4.bdGbar FrontierSEG4.bdK

/-- Graph node P:region-ii-epsilon-part-1-proposition#bondi-c2-differences (L2614–2622).
The first-strip Bondi differences satisfy the bounds through two radial derivatives. -/
theorem regionIIEpsilonPart1Proposition_bondiC2Differences :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences :=
  Cond.P_region_ii_epsilon_part_1_proposition_bondi_c2_differences_of_skel
    FrontierSEG2.regionIEpsilonProposition_bondiDifferences
    FrontierSEG4.regionIIEpsilonPart1Proposition_bondiDr2PhiTransport
    FrontierSEG4.regionIIEpsilonPart1Proposition_c1DifferenceDoubleNull
    regionIIEpsilonPart1Proposition_existenceAndC3UVEps FrontierSEG4.riiE1Bd FrontierSEG1.rrF1S1

/-- Graph node P:region-ii-epsilon-part-1-proposition#improve-a1-a2-energy (L2583).
The first-strip difference energies improve the A1 and A2 bootstrap bounds. -/
theorem regionIIEpsilonPart1Proposition_improveA1A2Energy :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy :=
  Cond.P_region_ii_epsilon_part_1_proposition_improve_a1_a2_energy_of_skel
    RIBridge.regionI_skel regionIIEpsilonPart1Proposition_existenceAndC3UVEps

/-- Graph node RM61-omega (EXTE-CLOSE §6.1).
The zero-edge logarithmic lapse difference has the uniform bound and exact corner cancellation. -/
theorem rm61Omega : CriticalCollapse.Skel.RM61_omega :=
  Cond.RM61_omega_of_skel FrontierSEG4.bdGbar FrontierSEG4.bdNphi

/-- Graph node P:region-ii-epsilon-part-1-proposition#improve-a3-gamma (L2585–2596).
The first-strip lapse difference improves the A3 bootstrap bound. -/
theorem regionIIEpsilonPart1Proposition_improveA3Gamma :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition_improve_a3_gamma :=
  Cond.P_region_ii_epsilon_part_1_proposition_improve_a3_gamma_of_skel
    FrontierSEG3.o2A3 RIBridge.regionI_skel
    regionIIEpsilonPart1Proposition_existenceAndC3UVEps FrontierSEG3.rr64C2w

/-- Graph node P:region-ii-epsilon-part-2-proposition#bondi-differences-c0-minus (L2747–2758).
The reviewed Bondi difference bounds hold on the zero edge of the second strip. -/
theorem regionIIEpsilonPart2Proposition_bondiDifferencesC0Minus :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_2_proposition_bondi_differences_c0_minus :=
  Cond.P_region_ii_epsilon_part_2_proposition_bondi_differences_c0_minus_of_skel
    bdConst FrontierSEG4.bdGbar FrontierSEG4.bdK FrontierSEG4.bdNphi rr657 FrontierSEG4.rrF3b

/-- Graph node RIIE2-CIN (RIIE2-CLOSE §7).
The second-strip scalar data converge through two radial derivatives at equal radius on the fixed incoming cone. -/
theorem riiE2Cin : CriticalCollapse.Skel.RIIE2_CIN :=
  Cond.RIIE2_CIN_of_skel FrontierSEG3.iifR regionIIEpsilonPart2Proposition_bondiDifferencesStrip
    FrontierSEG4.riiE1Cin

/-- Graph node P:region-ii-epsilon-part-1-proposition#c-in-convergence (L2625–2629).
The first-strip incoming scalar data converge through two radial derivatives at equal radius. -/
theorem regionIIEpsilonPart1Proposition_cInConvergence :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition_c_in_convergence :=
  Cond.P_region_ii_epsilon_part_1_proposition_c_in_convergence_of_skel
    regionIIEpsilonPart1Proposition_bondiC2Differences FrontierSEG4.riiE1Cin FrontierSEG4.rr64D

/-- Graph node EXT-BOOT (EXTE-CLOSE §3).
The four pointwise exterior difference bounds hold on the common rectangle. -/
theorem extBoot : CriticalCollapse.Skel.EXT_BOOT :=
  extBootOnRectangle

/-- Graph node EXT-C1 (EXTE-CLOSE §3.6).
The exterior radius and first-derivative differences satisfy the pointwise bounds with loss eta. -/
theorem extC1 : CriticalCollapse.Skel.EXT_C1 :=
  extC1OnRectangle

/-- Graph node RM61 (Remark 6.1, L2770–2774).
The four double-null difference bounds hold on the common zero edge. -/
theorem rm61 : CriticalCollapse.Skel.RM61 :=
  Cond.RM61_of_skel FrontierSEG4.bdGbar extBoot rm61Omega

end CriticalCollapse.FrontierSEG5
