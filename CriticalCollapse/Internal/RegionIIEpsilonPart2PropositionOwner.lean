module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_2_proposition.FrozenDefinitions
import CriticalCollapse.Proofs.FrontierSEG7.RegionIIEpsilonPart2

namespace CriticalCollapse.Internal

-- Infer the proof type in the body, where the private owner import is visible.
set_option linter.defProp false in
public def ownerRegionIIEpsilonPart2 :=
  CriticalCollapse.FrontierSEG7.regionIIEpsilonPart2Proposition_frozen_proof

end CriticalCollapse.Internal
