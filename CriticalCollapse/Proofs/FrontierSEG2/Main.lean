module

public import CriticalCollapse.Proofs.Skel.RR_F1_L4
public import CriticalCollapse.Proofs.Skel.RR_F1_L4_Run
public import CriticalCollapse.Proofs.Skel.RR_F1_RI
public import CriticalCollapse.Proofs.Skel.RIIE1_E
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_existence_and_weighted_c3
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_c2_difference_bootstrap
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_gamma_difference
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_bondi_differences
public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_c_in_convergence

import CriticalCollapse.Proofs.FrontierSEG1.Main
import CriticalCollapse.Proofs.CondRR_65_N_INPUTS.Inputs
import CriticalCollapse.Proofs.CondRR_F1_L4.ReadSetObstruction
import CriticalCollapse.Proofs.CondRR_F1_L4.RunTarget
import CriticalCollapse.Proofs.CondRR_F1_RI.Main
import CriticalCollapse.Proofs.CondRIIE1_E.Main
import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_existence_and_weighted_c3.Main
import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_c2_difference_bootstrap.Main
import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_gamma_difference.Main
import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_c2_pointwise_difference_in_uv.Pointwise
import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_bondi_differences.Main
import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_c_in_convergence.Convergence

import CriticalCollapse.Proofs.Alg30.RRBDL
import CriticalCollapse.Proofs.BnChainE.EqualRadius
import CriticalCollapse.Proofs.BondiConv2.Formulas
import CriticalCollapse.Proofs.Boot271.Root
import CriticalCollapse.Proofs.Defs170.BondiCoordinates
import CriticalCollapse.Proofs.EpsChainA.Boundary
import CriticalCollapse.Proofs.FrontierGT.ContinuationData
import CriticalCollapse.Proofs.FrontierGT.ExteriorJacobian
import CriticalCollapse.Proofs.FrontierN02290.Main
import CriticalCollapse.Proofs.FrontierRR.RegionIDifferences
import CriticalCollapse.Proofs.FrontierTRERUN.SourceIndex
import CriticalCollapse.Proofs.FrontierW70.Main
import CriticalCollapse.Proofs.GarfEight.Explicit
import CriticalCollapse.Proofs.Ident.DvLogGamma
import CriticalCollapse.Proofs.Locex161.CentreJetRecursion
import CriticalCollapse.Proofs.NCData.Regions
import CriticalCollapse.Proofs.NonColl.RealContinuation
import CriticalCollapse.Proofs.NonColl.WholeConeDevelopment
import CriticalCollapse.Proofs.Prio16.GammaClosed
import CriticalCollapse.Proofs.RiEps.BondiDifferenceOnSource
import CriticalCollapse.Proofs.RiEps.BondiRestrictedClosed
import CriticalCollapse.Proofs.RiEps.OmittedOnSource
import CriticalCollapse.Proofs.RiEps.RegisteredCone
import CriticalCollapse.Proofs.Ria279.C2Parent
import CriticalCollapse.Proofs.Ria279.LapseParentFive
import CriticalCollapse.Proofs.Ria279.LapseRadius
import CriticalCollapse.Proofs.Ria279.OwnerSeven
import CriticalCollapse.Proofs.Ria279.ScalarFirst
import CriticalCollapse.Proofs.Ria279.UniformRootSeven
import CriticalCollapse.Proofs.RrChainA.CenterSource
import CriticalCollapse.Proofs.RrChainA.ClippedFullSource
import CriticalCollapse.Proofs.RrChainA.ParameterSource
import CriticalCollapse.Proofs.RrChainA.RegionIBSource
import CriticalCollapse.Proofs.RrChainA.RegionIFourthRowsSource
import CriticalCollapse.Proofs.RrChainA.SignedRegionILapseSource
import CriticalCollapse.Proofs.RrChainB.ConsConstructed
import CriticalCollapse.Proofs.RrChainB.ConstructedConsequences
import CriticalCollapse.Proofs.RrChainB.ConstructedContracts
import CriticalCollapse.Proofs.RrChainB.CurveConstructedContract
import CriticalCollapse.Proofs.RrChainB.E2Constructed
import CriticalCollapse.Proofs.RrChainB.FConstructed
import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract

@[expose] public section

namespace CriticalCollapse.FrontierSEG2

/-- Graph node RR-F1-L4.
The two prescribed strip runs use admissible seam reads and have a constant seam gauge. -/
theorem rrF1L4 : CriticalCollapse.Skel.RR_F1_L4_Run :=
  Cond.RR_F1_L4_of_skel Cond.RR_65_N_INPUTS_of_skel

/-- Graph node RR-F1-RI (RR-F1-DOWNSTREAM §2.2).
The signed lapse estimates supply the Region I consumer bounds on the common range. -/
theorem rrF1Ri : CriticalCollapse.Skel.RR_F1_RI :=
  Cond.RR_F1_RI_of_skel FrontierSEG1.rrF1Ch

/-- Graph node RIIE1-E (RIIE1-CLOSE §3.1).
The first strip exists with the corrected chart and weighted estimates on the common range. -/
theorem riiE1E : CriticalCollapse.Skel.RIIE1_E :=
  Cond.RIIE1_E_of_skel FrontierN02290.rr64b2 FrontierW70.rr64b2Seam
    FrontierSEG1.rrF1Ch FrontierSEG1.rrF1S1

/-- Graph node P:region-i-epsilon-proposition#existence-and-weighted-c3 (Proposition 6.3, L2513).
The prescribed Region I development satisfies the weighted C³ estimates. -/
theorem regionIEpsilonProposition_existenceAndWeightedC3 :
    CriticalCollapse.Skel.P_region_i_epsilon_proposition_existence_and_weighted_c3 :=
  Cond.P_region_i_epsilon_proposition_existence_and_weighted_c3_of_skel rrF1Ri

/-- Graph node P:region-i-epsilon-proposition#c2-difference-bootstrap (Proposition 6.3, L2514–2520).
The Region I bootstrap yields the clipped energy and pointwise difference bounds. -/
theorem regionIEpsilonProposition_c2DifferenceBootstrap :
    CriticalCollapse.Skel.P_region_i_epsilon_proposition_c2_difference_bootstrap :=
  Cond.P_region_i_epsilon_proposition_c2_difference_bootstrap_of_skel
    regionIEpsilonProposition_existenceAndWeightedC3

/-- Graph node P:region-i-epsilon-proposition#gamma-difference (Proposition 6.3, L2530–2534).
The gamma difference satisfies the weighted derivative estimates through order two. -/
theorem regionIEpsilonProposition_gammaDifference :
    CriticalCollapse.Skel.P_region_i_epsilon_proposition_gamma_difference :=
  Cond.P_region_i_epsilon_proposition_gamma_difference_of_skel
    regionIEpsilonProposition_c2DifferenceBootstrap

/-- Graph node P:region-i-epsilon-proposition#c2-pointwise-difference-in-uv (Proposition 6.3, L2522–2529).
The scalar and radius differences satisfy the pointwise C² bounds in double-null coordinates. -/
theorem regionIEpsilonProposition_c2PointwiseDifferenceInUv :
    CriticalCollapse.Skel.P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv :=
  Cond.P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv_of_skel
    regionIEpsilonProposition_c2DifferenceBootstrap

/-- Graph node P:region-i-epsilon-proposition#bondi-differences (Proposition 6.3, L2536–2550).
The Bondi differences at paired points satisfy the weighted estimates. -/
theorem regionIEpsilonProposition_bondiDifferences :
    CriticalCollapse.Skel.P_region_i_epsilon_proposition_bondi_differences :=
  Cond.P_region_i_epsilon_proposition_bondi_differences_of_skel
    regionIEpsilonProposition_c2PointwiseDifferenceInUv
    regionIEpsilonProposition_existenceAndWeightedC3 regionIEpsilonProposition_gammaDifference

/-- Graph node P:region-i-epsilon-proposition#c-in-convergence (Proposition 6.3, L2552–2556).
The scalar data on the fixed incoming cone converge at equal radius through order two. -/
theorem regionIEpsilonProposition_cInConvergence :
    CriticalCollapse.Skel.P_region_i_epsilon_proposition_c_in_convergence :=
  Cond.P_region_i_epsilon_proposition_c_in_convergence_of_skel
    regionIEpsilonProposition_bondiDifferences regionIEpsilonProposition_c2PointwiseDifferenceInUv
    regionIEpsilonProposition_existenceAndWeightedC3

/-- Graph node RR-F1-L4 (v1 obstruction).
On any positive inherited range, some seam-read family violates the original checker. -/
theorem rrF1L4_notAllReadFamilies {uRR epsRR : ℝ}
    (huRR : 0 < uRR) (hepsRR : 0 < epsRR) :
    ¬ (∀ readsOnN : ℝ → ℝ → Set Skel.RR65SeamRead,
      Skel.RR_F1_L4 uRR epsRR Elem.eps1 readsOnN) :=
  Cond.RR_F1_L4_not_all_read_sets_on_inherited_range huRR hepsRR

/-- Graph node RR-F1-L4 (applied seam checker).
The prescribed run footprints satisfy the original checker at the common cutoffs. -/
theorem rrF1L4_atCH : CriticalCollapse.Skel.RR65ReadClause :=
  Cond.RR_F1_L4_at_CH rrF1L4

end CriticalCollapse.FrontierSEG2
