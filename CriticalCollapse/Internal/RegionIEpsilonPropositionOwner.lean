module

public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.FrozenCarriers
import CriticalCollapse.Proofs.FrontierSEG3.RegionI

namespace CriticalCollapse.Internal

-- Infer the proof type in the body, where the private owner import is visible.
set_option linter.defProp false in
public def ownerRegionIEps :=
  CriticalCollapse.FrontierSEG3.regionIEpsilonProposition_proof

end CriticalCollapse.Internal
