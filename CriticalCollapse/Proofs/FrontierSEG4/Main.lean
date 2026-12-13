module

public import CriticalCollapse.Proofs.Skel.IIF_PHI
public import CriticalCollapse.Proofs.Skel.IIF_GAM
public import CriticalCollapse.Proofs.Skel.O2_D2
public import CriticalCollapse.Proofs.Skel.RIIE1_D2SHARP
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_c1_difference_double_null
public import CriticalCollapse.Proofs.Skel.P_region_ii_epsilon_part_1_proposition_bondi_dr2_phi_transport
public import CriticalCollapse.Proofs.Skel.RIIE1_BD
public import CriticalCollapse.Proofs.Skel.BD_K
public import CriticalCollapse.Proofs.Skel.RIIE1_CIN
public import CriticalCollapse.Proofs.Skel.BD_NPHI
public import CriticalCollapse.Proofs.Skel.RR_F3b
public import CriticalCollapse.Proofs.Skel.BD_GBAR
public import CriticalCollapse.Proofs.Skel.RR_64_D
public import CriticalCollapse.Proofs.Skel.RR_65_6

import CriticalCollapse.Proofs.CondIIF_PHI.Main
import CriticalCollapse.Proofs.CondIIF_GAM.Proof
import CriticalCollapse.Proofs.CondO2_D2.Main
import CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_c1_difference_double_null.Main
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_bondi_dr2_phi_transport.Main
import CriticalCollapse.Proofs.CondRIIE1_BD.Main
import CriticalCollapse.Proofs.CondBD_K.Main
import CriticalCollapse.Proofs.CondRIIE1_CIN.Main
import CriticalCollapse.Proofs.CondBD_NPHI.Main
import CriticalCollapse.Proofs.CondRR_F3b.Main
import CriticalCollapse.Proofs.CondBD_GBAR.Gammabar
import CriticalCollapse.Proofs.CondRR_64_D.Main
import CriticalCollapse.Proofs.CondRR_65_6.Main

import CriticalCollapse.Proofs.Abel2.BdMon
import CriticalCollapse.Proofs.BdBondi.Identities
import CriticalCollapse.Proofs.BdSmall2.BdSmall
import CriticalCollapse.Proofs.BondiConv2.Formulas
import CriticalCollapse.Proofs.Defs170.BondiCoordinates
import CriticalCollapse.Proofs.Energy2.UCVC
import CriticalCollapse.Proofs.FrontierGT.BackgroundCurve
import CriticalCollapse.Proofs.FrontierNC.Endpoint
import CriticalCollapse.Proofs.FrontierNC.Width
import CriticalCollapse.Proofs.FrontierRR.FirstStripWeight
import CriticalCollapse.Proofs.FrontierRR.RegionIDifferences
import CriticalCollapse.Proofs.FrontierRR.SecondStrip
import CriticalCollapse.Proofs.FrontierSEG2.Main
import CriticalCollapse.Proofs.FrontierSEG3.Main
import CriticalCollapse.Proofs.FrontierW80.StripC0
import CriticalCollapse.Proofs.FrontierW82.FirstStripEnergy
import CriticalCollapse.Proofs.FrontierW82.StripRadius
import CriticalCollapse.Proofs.FrontierW84.StripSlopes
import CriticalCollapse.Proofs.Ident.DvLogGamma
import CriticalCollapse.Proofs.MiscBGB.FirstStripBackground
import CriticalCollapse.Proofs.Model2.Displays
import CriticalCollapse.Proofs.NCData.DifferenceOperators
import CriticalCollapse.Proofs.Prio1.C0
import CriticalCollapse.Proofs.Prio1.DuPhi
import CriticalCollapse.Proofs.Prio10.UniformCanonicalDecomposition
import CriticalCollapse.Proofs.Prio14.PrescribedPairedSlopes
import CriticalCollapse.Proofs.Ria279.C2Parent
import CriticalCollapse.Proofs.Ria279.LapseRadius
import CriticalCollapse.Proofs.RiiEps.BackgroundClosed
import CriticalCollapse.Proofs.RiiOwnerB.FinalScalarBoundaryLimit
import CriticalCollapse.Proofs.RiiOwnerB.FinalScalarClosedSource
import CriticalCollapse.Proofs.RiiOwnerB.FirstScalarClosedSource
import CriticalCollapse.Proofs.RiiOwnerB.RadiusClosedSource
import CriticalCollapse.Proofs.RrChainA.ParameterSource
import CriticalCollapse.Proofs.RrChainB.ConsConstructed
import CriticalCollapse.Proofs.RrChainB.DBConstructed
import CriticalCollapse.Proofs.RrChainB.FConstructed
import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
import CriticalCollapse.Proofs.RrChainC.ComparabilityClosed

@[expose] public section

namespace CriticalCollapse.FrontierSEG4

/-- Graph node IIF-PHI (II-F-CLOSE §4).
The two first-strip scalar difference derivatives satisfy the refined II-g bounds. -/
theorem iifPhi : CriticalCollapse.Skel.IIF_PHI :=
  Cond.IIF_PHI_of_skel FrontierSEG3.iifR FrontierSEG3.o2Boot

/-- Graph node IIF-GAM (II-F-CLOSE §5).
The first-strip lapse difference derivative satisfies the weighted II-h bound. -/
theorem iifGam : CriticalCollapse.Skel.IIF_GAM :=
  Cond.IIF_GAM_of_skel iifPhi FrontierSEG3.iifR FrontierSEG3.o2Boot

/-- Graph node O2-D2 (RR-O2 §8).
The second radial scalar difference satisfies the weighted characteristic bound. -/
theorem o2D2 : CriticalCollapse.Skel.O2_D2 :=
  Cond.O2_D2_of_skel FrontierSEG3.btheta iifPhi FrontierSEG3.iifR FrontierSEG3.o2Id

/-- Graph node RIIE1-D2SHARP ( C-AQ).
The second radial scalar difference satisfies the sharpened first-strip bound. -/
theorem riiE1D2Sharp : CriticalCollapse.Skel.RIIE1_D2SHARP :=
  Cond.RIIE1_D2SHARP_of_skel FrontierSEG3.btheta iifPhi FrontierSEG3.iifR
    FrontierSEG3.o2Boot FrontierSEG3.o2Id

/-- Graph node P:region-ii-epsilon-part-1-proposition#c1-difference-double-null (L2607–2612).
The radius, scalar and lapse differences satisfy the first-strip double-null estimates. -/
theorem regionIIEpsilonPart1Proposition_c1DifferenceDoubleNull :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition_c1_difference_double_null :=
  Cond.P_region_ii_epsilon_part_1_proposition_c1_difference_double_null_of_skel
    iifGam iifPhi FrontierSEG3.iifR

/-- Graph node P:region-ii-epsilon-part-1-proposition#bondi-dr2-phi-transport (L2623).
Bondi transport gives the second radial scalar difference estimate on the first strip. -/
theorem regionIIEpsilonPart1Proposition_bondiDr2PhiTransport :
    CriticalCollapse.Skel.P_region_ii_epsilon_part_1_proposition_bondi_dr2_phi_transport :=
  Cond.P_region_ii_epsilon_part_1_proposition_bondi_dr2_phi_transport_of_skel
    o2D2 FrontierSEG2.regionIEpsilonProposition_bondiDifferences
    regionIIEpsilonPart1Proposition_c1DifferenceDoubleNull

/-- Graph node RIIE1-BD (RIIE1-CLOSE §6.2).
The six paired first-strip Bondi difference families satisfy their weighted bounds. -/
theorem riiE1Bd : CriticalCollapse.Skel.RIIE1_BD :=
  Cond.RIIE1_BD_of_skel iifPhi FrontierSEG3.iifR FrontierSEG3.o2Boot o2D2 riiE1D2Sharp

/-- Graph node BD-K (P65-BONDI-DIFFS §2.5).
The four weighted Bondi difference families satisfy their boundary estimates. -/
theorem bdK : CriticalCollapse.Skel.BD_K :=
  Cond.BD_K_of_skel riiE1Bd

/-- Graph node RIIE1-CIN (RIIE1-CLOSE §7).
The incoming scalar data converge through two radial derivatives at equal radius. -/
theorem riiE1Cin : CriticalCollapse.Skel.RIIE1_CIN :=
  Cond.RIIE1_CIN_of_skel iifPhi FrontierSEG3.iifR o2D2 riiE1Bd

/-- Graph node BD-NPHI (P65-BONDI-DIFFS §2.5).
The paired scalar normal-derivative difference satisfies the second-strip bound. -/
theorem bdNphi : CriticalCollapse.Skel.BD_NPHI :=
  Cond.BD_NPHI_of_skel riiE1Bd

/-- Graph node RR-F3b (BDFAM-CLOSE §2.5).
The scalar normal-derivative bound holds under the prescribed strip pairing. -/
theorem rrF3b : CriticalCollapse.Skel.RR_F3b :=
  Cond.RR_F3b_of_skel bdNphi

/-- Graph node BD-GBAR (P65-BONDI-DIFFS §2.5).
The paired conjugate lapse difference satisfies its strip and boundary estimates. -/
theorem bdGbar : CriticalCollapse.Skel.BD_GBAR :=
  Cond.BD_GBAR_of_skel riiE1Bd

/-- Graph node RR-64-D (RR64D-CLOSE §§3.1–3.3).
The first strip has the double-null and Bondi difference bounds and equal-radius convergence. -/
theorem rr64D : CriticalCollapse.Skel.RR_64_D :=
  Cond.RR_64_D_of_skel iifGam iifPhi FrontierSEG3.iifR o2D2 riiE1Bd riiE1Cin

/-- Graph node RR-65-6 (BDFAM-CLOSE §2.5).
All six Bondi difference families satisfy the prescribed second-strip bounds. -/
theorem rr656 : CriticalCollapse.Skel.RR_65_6 :=
  Cond.RR_65_6_of_skel bdGbar bdNphi riiE1Bd

end CriticalCollapse.FrontierSEG4
