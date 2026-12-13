module

public import CriticalCollapse.Proofs.FrontierSEG3.RegionI
public import CriticalCollapse.Proofs.Skel.O2_ID
public import CriticalCollapse.Proofs.Skel.BG_CEPS_JQ
public import CriticalCollapse.Proofs.Skel.O2_J2
public import CriticalCollapse.Proofs.Skel.BTHETA
public import CriticalCollapse.Proofs.Skel.O2_MJ
public import CriticalCollapse.Proofs.Skel.O2_A3
public import CriticalCollapse.Proofs.Skel.O2_M2
public import CriticalCollapse.Proofs.Skel.O2_BOOT
public import CriticalCollapse.Proofs.Skel.IIF_R
public import CriticalCollapse.Proofs.Skel.O2_C2w
public import CriticalCollapse.Proofs.Skel.RR_64_C2w

import CriticalCollapse.Proofs.CondO2_ID.Main
import CriticalCollapse.Proofs.CondBG_CEPS_JQ.Main
import CriticalCollapse.Proofs.Prio1.DuPhi
import CriticalCollapse.Proofs.CondO2_J2.Main
import CriticalCollapse.Proofs.CondBTHETA.Estimate
import CriticalCollapse.Proofs.CondO2_MJ.Main
import CriticalCollapse.Proofs.CondO2_A3.Main
import CriticalCollapse.Proofs.CondO2_M2.Prescribed
import CriticalCollapse.Proofs.CondO2_BOOT.Closure
import CriticalCollapse.Proofs.CondIIF_R.Main
import CriticalCollapse.Proofs.CondO2_C2w.Main
import CriticalCollapse.Proofs.CondRR_64_C2w.Main

@[expose] public section

namespace CriticalCollapse.FrontierSEG3

/-- Graph node O2-ID (RR-O2 §2).
The first-strip identities hold on the closed characteristics. -/
theorem o2Id : CriticalCollapse.Skel.O2_ID :=
  Cond.o2Id_firstStripIdentities

/-- Graph node BG-CEPS-JQ (BG-CEPS §3).
The background source ratios satisfy the matching-curve bounds. -/
theorem bgCepsJq : CriticalCollapse.Skel.BG_CEPS_JQ :=
  Cond.BG_CEPS_JQ_of_skel o2Id

/-- Graph node O2-J2 (RR-O2 §3).
The difference identity holds at strict incoming times, and the estimates extend to the endpoint. -/
theorem o2J2 : CriticalCollapse.Skel.O2_J2 :=
  Cond.O2_J2_of_skel bgCepsJq o2Id

/-- Graph node BTHETA (BTHETA-RERUN §5).
The background scalar term satisfies the weighted first-strip integral bound. -/
theorem btheta : CriticalCollapse.Skel.BTHETA :=
  Cond.BTHETA_of_skel o2Id

/-- Graph node O2-MJ (RR-O2 §3).
The source-ratio differences satisfy the first-strip pointwise and integral bounds. -/
theorem o2Mj : CriticalCollapse.Skel.O2_MJ :=
  Cond.O2_MJ_of_skel o2Id o2J2

/-- Graph node O2-A3 (RR-O2 §4).
The first-strip gamma difference satisfies the A3 improvement. -/
theorem o2A3 : CriticalCollapse.Skel.O2_A3 :=
  Cond.O2_A3_of_skel o2Mj

/-- Graph node O2-M2 (RR-O2 §5).
For the prescribed perturbation data, the log-slope bound yields the A4 improvement. -/
theorem o2M2 : CriticalCollapse.Skel.O2_M2 :=
  Cond.O2_M2_of_skel o2Id o2Mj

/-- Graph node O2-BOOT (RR-O2 §6).
The four difference bounds hold on the full first strip with the reviewed constants. -/
theorem o2Boot : CriticalCollapse.Skel.O2_BOOT :=
  Cond.O2_BOOT_of_skel o2A3 o2M2

/-- Graph node IIF-R (II-F-CLOSE §3).
The radius difference and the two derivative differences satisfy the first-strip II-f estimates. -/
theorem iifR : CriticalCollapse.Skel.IIF_R :=
  Cond.IIF_R_of_skel o2Boot

/-- Graph node O2-C2w (RR-O2 §7).
The closed bootstrap gives the weak common-chart estimates. -/
theorem o2C2w : CriticalCollapse.Skel.O2_C2w :=
  Cond.O2_C2w_of_skel o2A3 o2Boot o2M2

/-- Graph node RR-64-C2w (RR64D-CLOSE §2.2).
The weak first-strip A3w and A4w estimates retain their reviewed loss and thresholds. -/
theorem rr64C2w : CriticalCollapse.Skel.RR_64_C2w :=
  Cond.RR_64_C2w_of_skel o2C2w

end CriticalCollapse.FrontierSEG3
