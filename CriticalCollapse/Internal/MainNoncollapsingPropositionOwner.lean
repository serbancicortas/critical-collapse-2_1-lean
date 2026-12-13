module

public import CriticalCollapse.Proofs.Skel.P_main_noncollapsing_proposition
import CriticalCollapse.Proofs.FrontierSEG13.Main

namespace CriticalCollapse.Internal

-- Infer the proof type in the body, where the private owner import is visible.
set_option linter.defProp false in
public def ownerMainNoncollapsingProposition :=
  CriticalCollapse.FrontierSEG13.mainNoncollapsingProposition

end CriticalCollapse.Internal
