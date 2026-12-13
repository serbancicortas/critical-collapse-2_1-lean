module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.CorrectedStatement
import CriticalCollapse.Proofs.SealRII1E.Owner

namespace CriticalCollapse.Internal

-- Infer the proof type in the body, where the private owner import is visible.
set_option linter.defProp false in
public def ownerRegionIIEpsilonPart1Proposition :=
  CriticalCollapse.SealRII1E.regionIIEpsilonPart1Proposition_proof

end CriticalCollapse.Internal
