module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.Main
public import CriticalCollapse.Proofs.FrontierSEG2.Main

@[expose] public section

namespace CriticalCollapse.FrontierSEG3

open FrontierSEG2

/-- Graph node P:region-i-epsilon-proposition (Proposition 6.3, L2501–2557).
The corrected frozen proposition gives weighted Region I estimates and incoming-cone convergence. -/
theorem regionIEpsilonProposition_proof :
    type_of% (Cond.P_region_i_epsilon_proposition_of_skel
      regionIEpsilonProposition_bondiDifferences regionIEpsilonProposition_cInConvergence
      regionIEpsilonProposition_c2DifferenceBootstrap regionIEpsilonProposition_c2PointwiseDifferenceInUv
      regionIEpsilonProposition_existenceAndWeightedC3 regionIEpsilonProposition_gammaDifference) :=
  Cond.P_region_i_epsilon_proposition_of_skel
    regionIEpsilonProposition_bondiDifferences regionIEpsilonProposition_cInConvergence
    regionIEpsilonProposition_c2DifferenceBootstrap regionIEpsilonProposition_c2PointwiseDifferenceInUv
    regionIEpsilonProposition_existenceAndWeightedC3 regionIEpsilonProposition_gammaDifference

/-- Graph node P:region-i-epsilon-proposition (Proposition 6.3, L2501–2557). -/
theorem regionIEpsilonProposition_frozen : type_of% regionIEpsilonProposition_proof :=
  regionIEpsilonProposition_proof

end CriticalCollapse.FrontierSEG3
