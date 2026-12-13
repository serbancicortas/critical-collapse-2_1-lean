module

public import CriticalCollapse.Proofs.Skel.O2_MJ
public import CriticalCollapse.Proofs.Skel.O2_A3
public import CriticalCollapse.Proofs.Skel.O2_M2

import CriticalCollapse.Proofs.FrontierSEG3.Main
import CriticalCollapse.Proofs.FrontierW82.FirstStripEnergy
import CriticalCollapse.Proofs.Rii283.UniversalPreliminary
import CriticalCollapse.Proofs.Prio1.C0
import CriticalCollapse.Proofs.Xiode310.Main
import CriticalCollapse.Proofs.CondO2_MJ.Main
import CriticalCollapse.Proofs.CondO2_A3.Main
import CriticalCollapse.Proofs.CondO2_M2.Prescribed

@[expose] public section

namespace CriticalCollapse.FrontierSEG8

/-- Graph node O2-MJ (RR-O2 §4). The printed source difference is
summable and gives the first-strip integrating-factor bound. -/
theorem o2Mj : CriticalCollapse.Skel.O2_MJ := Cond.O2_MJ_of_skel FrontierSEG3.o2Id FrontierSEG3.o2J2

/-- Graph node O2-A3 (RR-O2 §6). The reciprocal-lapse difference
satisfies the A3 estimate and its logarithmic bootstrap improvement. -/
theorem o2A3 : CriticalCollapse.Skel.O2_A3 := Cond.O2_A3_of_skel o2Mj

/-- Graph node O2-M2 (RR-O2 §5). The prescribed perturbation satisfies
the matched-chart logarithmic slope bound and the A4 difference estimate. -/
theorem o2M2 : CriticalCollapse.Skel.O2_M2 := Cond.O2_M2_of_skel FrontierSEG3.o2Id o2Mj

end CriticalCollapse.FrontierSEG8
