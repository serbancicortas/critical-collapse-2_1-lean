module

public import CriticalCollapse.Proofs.Skel.O2_BOOT
public import CriticalCollapse.Proofs.Skel.IIF_R
public import CriticalCollapse.Proofs.Skel.O2_C2w
public import CriticalCollapse.Proofs.Skel.RR_64_C2w

import CriticalCollapse.Proofs.CondO2_BOOT.Closure
import CriticalCollapse.Proofs.CondIIF_R.Main
import CriticalCollapse.Proofs.CondO2_C2w.Main
import CriticalCollapse.Proofs.CondRR_64_C2w.Main
import CriticalCollapse.Proofs.FrontierGT.BackgroundCurve
import CriticalCollapse.Proofs.FrontierSEG8.Main
import CriticalCollapse.Proofs.FrontierW82.FirstStripEnergy
import CriticalCollapse.Proofs.Riabc272.GtCont
import CriticalCollapse.Proofs.RrChainB.ConstructedContracts
import CriticalCollapse.Proofs.MiscBGB.FirstStripBackground
import CriticalCollapse.Proofs.NCData.DifferenceOperators
import CriticalCollapse.Proofs.Model2.Displays
import CriticalCollapse.Proofs.RrChainA.RegionIFourthRowsSource
import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract

@[expose] public section

namespace CriticalCollapse.FrontierSEG9

/-- Graph node O2-BOOT (RR-O2 §6.3). The four bootstrap bounds hold on the
full first strip for the prescribed development. The closure derives the positive
outgoing radius slope from the prescribed data. -/
theorem o2Boot : CriticalCollapse.Skel.O2_BOOT := Cond.O2_BOOT_of_skel FrontierSEG8.o2A3 FrontierSEG8.o2M2

/-- Graph node IIF-R (II-F-CLOSE §3). The three radius difference bounds
and the matched mixed-radius identity hold on the first strip. -/
theorem iifR : CriticalCollapse.Skel.IIF_R := Cond.IIF_R_of_skel o2Boot

/-- Graph node O2-C2w (RR-O2 §7, RR64D-CLOSE §2.2). The global bootstrap gives
the weak reciprocal-lapse and common-chart radius difference estimates. -/
theorem o2C2w : CriticalCollapse.Skel.O2_C2w := Cond.O2_C2w_of_skel FrontierSEG8.o2A3 o2Boot FrontierSEG8.o2M2

/-- Graph node RR-64-C2w (P63-65-RERUNS §4.3, RR64D-CLOSE §2.2). The weak
A3w and A4w estimates hold with the first-strip rerun cutoffs. -/
theorem rr64C2w : CriticalCollapse.Skel.RR_64_C2w := Cond.RR_64_C2w_of_skel o2C2w

end CriticalCollapse.FrontierSEG9
