module

public import CriticalCollapse.Proofs.Skel.RR_F1_CH
public import CriticalCollapse.Proofs.Skel.RR_F1_FA
public import CriticalCollapse.Proofs.Skel.RR_F1_S1

import CriticalCollapse.Proofs.CondRR_F1_CH.Main
import CriticalCollapse.Proofs.CondRR_F1_FA.Main
import CriticalCollapse.Proofs.CondRR_F1_S1.Main

import CriticalCollapse.Proofs.FrontierN02290.Main
import CriticalCollapse.Proofs.RrChainA.AnomalySource
import CriticalCollapse.Proofs.RrChainA.SignedRegionILapseSource
import CriticalCollapse.Proofs.RrChainB.ChartInheritedRange
import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
import CriticalCollapse.Proofs.RrChainC.MatchingCurveClosed

@[expose] public section

namespace CriticalCollapse.FrontierSEG1

/-- Graph node RR-F1-CH (RR-F1-DOWNSTREAM §§3.2–3.4, ).
The corrected outgoing chart gives the first-strip bounds with one-sided seam qualifications. -/
theorem rrF1Ch : CriticalCollapse.Skel.RR_F1_CH :=
  Cond.RR_F1_CH_of_skel FrontierN02290.rr64b2

/-- Graph node RR-F1-FA (RR-F1-DOWNSTREAM §3.3).
The second-order bounds fail sharply in the original chart on the interior test range,
and the initial-cone estimates hold on the uniform range. -/
theorem rrF1Fa : CriticalCollapse.Skel.RR_F1_FA :=
  Cond.RR_F1_FA_of_skel FrontierN02290.rr64b rrF1Ch

/-- Graph node RR-F1-S1 (RR-F1-DOWNSTREAM §3.5).
The first-strip radial and Bondi identities transfer to the corrected chart. -/
theorem rrF1S1 : CriticalCollapse.Skel.RR_F1_S1 :=
  Cond.RR_F1_S1_of_skel rrF1Ch

end CriticalCollapse.FrontierSEG1
