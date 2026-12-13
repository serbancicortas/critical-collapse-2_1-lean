module

public import CriticalCollapse.Proofs.Skel.P_exterior_region_epsilon_proposition
public import CriticalCollapse.Proofs.Skel.P_main_noncollapsing_proposition
public import CriticalCollapse.Proofs.Skel.COV_V6
public import CriticalCollapse.Proofs.Skel.COV_CUTm
public import CriticalCollapse.Proofs.Skel.COV_EPS
public import CriticalCollapse.Proofs.Skel.COV_ROOT_non_collapse
public import CriticalCollapse.Proofs.Skel.COV_NEGFAM
public import CriticalCollapse.Proofs.Skel.COV_ROOT_exist_maximal
public import CriticalCollapse.Proofs.Skel.COV_ROOT_family_regularity
public import CriticalCollapse.Proofs.Skel.COV_ROOT

import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.NativeAssembly
import CriticalCollapse.Proofs.MainNCSkel.Main
import CriticalCollapse.Proofs.CondCOV_V6.Main
import CriticalCollapse.Proofs.CondCOV_CUTm.Main
import CriticalCollapse.Proofs.CondCOV_EPS.Main
import CriticalCollapse.Proofs.CondCOV_ROOT_non_collapse.Main
import CriticalCollapse.Proofs.CondCOV_NEGFAM.Main
import CriticalCollapse.Proofs.CondCOV_ROOT_exist_maximal.Main
import CriticalCollapse.Proofs.CondCOV_ROOT_family_regularity.Main
import CriticalCollapse.Proofs.CondCOV_ROOT.RetainedFamily
import CriticalCollapse.Proofs.FrontierSEG6.Main
import CriticalCollapse.Proofs.FrontierSEG10.Main
import CriticalCollapse.Proofs.FrontierSEG11.Main
import all CriticalCollapse.Proofs.FrontierSEG12.Main
import CriticalCollapse.Proofs.NonColl.IntegralFullWidthSource
import CriticalCollapse.Proofs.RIBridge.Main

@[expose] public section

namespace CriticalCollapse.FrontierSEG13

/-- Graph node P:exterior-region-epsilon-proposition (Proposition 6.6).
The exterior development has weighted third-order estimates, second-order
Bondi differences, and convergence on the incoming cone. -/
theorem exteriorRegionEpsilonProposition :
    CriticalCollapse.Skel.P_exterior_region_epsilon_proposition :=
  Cond.P_exterior_region_epsilon_proposition_native_of_skel
    FrontierSEG6.exteriorRegionEpsilonProposition_differenceBootstrapExt
    FrontierSEG6.exteriorRegionEpsilonProposition_c1DifferencesExterior

/-- Graph node P:main-noncollapsing-proposition (Proposition 6.2).
The regional estimates, common-cone convergence, and family construction
hold for the non-collapsing perturbations. -/
theorem mainNoncollapsingProposition :
    CriticalCollapse.Skel.P_main_noncollapsing_proposition :=
  Cond.mainNoncollapsingProposition_skel_of_inputs exteriorRegionEpsilonProposition
    FrontierSEG11.mainNoncollapsingProposition_convergenceOnCIn
    FrontierSEG12.existenceSingleSolution FrontierSEG12.mainNoncollapsingProposition_inParticularFamily
    RIBridge.regionI_skel FrontierSEG10.regionIIEpsilonPart1Proposition
    FrontierSEG11.regionIIEpsilonPart2Proposition

/-- Graph node COV-V6 (COVERING §0). The same admissible width works
on every restricted background cone. -/
theorem covV6 : CriticalCollapse.Skel.COV_V6 :=
  Cond.COV_V6_of_skel exteriorRegionEpsilonProposition

/-- Graph node COV-CUTm (COVERING §4.4). The retained negative-branch
cone reaches the common cutoff and has a positive radial margin. -/
theorem covCutm : CriticalCollapse.Skel.COV_CUTm :=
  Cond.COV_CUTm_of_skel FrontierSEG10.bn05e FrontierSEG10.bn10 FrontierSEG11.bn21
    covV6 FrontierSEG6.rDoubleNullDifferenceOnC0

/-- Graph node COV-EPS (COVERING §3). A positive threshold on the chosen
cone gives the negative and positive branches with a common datum at zero. -/
theorem covEps : CriticalCollapse.Skel.COV_EPS :=
  Cond.COV_EPS_of_skel FrontierSEG10.bn10 FrontierSEG11.bnDef covCutm covV6
    mainNoncollapsingProposition NonColl.mainNoncollapsingProposition_integralFullWidth
    FrontierSEG12.mainNoncollapsingProposition_inParticularFamily

/-- Graph node COV-ROOT#non-collapse (COVERING step 5). Maximal developments
of the negative-parameter data do not form a singularity. -/
theorem covRootNonCollapse : CriticalCollapse.Skel.COV_ROOT_non_collapse :=
  Cond.COV_ROOT_non_collapse_of_skel FrontierSEG11.bn13 FrontierSEG11.bnThm covCutm covEps

/-- Graph node COV-NEGFAM (COVERING §3). The retained negative
family has the endpoint comparisons, uniform bounds, continuity, and full
triangle developments. -/
theorem covNegfam : CriticalCollapse.Skel.COV_NEGFAM :=
  Cond.COV_NEGFAM_of_skel NonColl.mainNoncollapsingProposition_integralFullWidth
    FrontierSEG6.bn05d FrontierSEG10.bn05e FrontierSEG6.rDoubleNullDifferenceOnC0
    FrontierSEG11.mainNoncollapsingProposition_convergenceOnCIn FrontierSEG11.bn15
    FrontierSEG11.bn16 FrontierSEG11.bn19 FrontierSEG12.bnReg FrontierSEG11.bnThm
    covV6 covCutm covEps FrontierSEG10.regionIIEpsilonPart1Proposition

/-- Graph node COV-ROOT#exist-maximal (COVERING step 5). Each member
of the joined family has a classical maximal development. -/
theorem covRootExistMaximal : CriticalCollapse.Skel.COV_ROOT_exist_maximal :=
  Cond.COV_ROOT_exist_maximal_of_skel FrontierSEG11.bn13 covCutm covEps

/-- Graph node COV-ROOT#family-regularity (COVERING step 4). The joined
family has uniform classical third-order bounds and second-order continuity. -/
theorem covRootFamilyRegularity : CriticalCollapse.Skel.COV_ROOT_family_regularity :=
  Cond.COV_ROOT_family_regularity_of_skel FrontierSEG11.bn16 FrontierSEG11.bn19
    FrontierSEG12.bnReg covEps

/-- Graph node COV-ROOT (COVERING §5). Every radius below the
background cutoff admits the required regular family and its three branches. -/
theorem covRoot : CriticalCollapse.Skel.COV_ROOT :=
  Cond.COV_ROOT_of_negfam covNegfam

end CriticalCollapse.FrontierSEG13
