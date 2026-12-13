module

public import CriticalCollapse.Proofs.Skel.RR_64_B2_SEAM
import CriticalCollapse.Proofs.RrChainB.ChartInheritedRange
import CriticalCollapse.Proofs.FrontierS5.Main
import CriticalCollapse.Proofs.FrontierSIDES.Source
import CriticalCollapse.Proofs.FrontierW70.Conditional

@[expose] public section

namespace CriticalCollapse.FrontierW70

/-- Graph node RR-64-B2-SEAM (C23 §5.5 and RR64B-CLOSE §2.5): corrected
first-strip seam continuity, signed jumps, and matching Bondi traces. -/
theorem rr64b2Seam : CriticalCollapse.Skel.RR_64_B2_SEAM :=
  rr64b2Seam_of_skel (@FrontierSIDES.rr64b2Sides_source) FrontierS5.seamC3S1

end CriticalCollapse.FrontierW70
