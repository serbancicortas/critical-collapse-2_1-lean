module

public import CriticalCollapse.Proofs.CondRIIE1_E.BondiEstimates
import CriticalCollapse.Proofs.FrontierW70.Main

@[expose] public section
namespace CriticalCollapse.Cond

open FirstStrip

/-- RIIE1-E (RIIE1-CLOSE §3.1), conditional on the audited first-strip
and Bondi chart interfaces. The real-index rerun is the landed export. -/
theorem RIIE1_E_of_skel
    (h_RR_64_B2 : Skel.RR_64_B2) (h_RR_64_B2_SEAM : Skel.RR_64_B2_SEAM)
    (h_RR_F1_CH : Skel.RR_F1_CH) (h_RR_F1_S1 : Skel.RR_F1_S1) :
    Skel.RIIE1_E := by
  have bondi := reduceBondiEstimates.close scalarOffSeam transportOnStrip
  have strip := splitStripEstimates.close higherChartEstimates bondi
  exact chooseStripParameters.close (chooseStripDevelopment.close (chooseStripCharts.close strip))
    h_RR_64_B2 h_RR_64_B2_SEAM h_RR_F1_CH h_RR_F1_S1

/-- RIIE1-E with the audited seam interface supplied by its landed proof. -/
theorem RIIE1_E_of_landed_seam
    (hB2 : Skel.RR_64_B2) (hCH : Skel.RR_F1_CH) (hS1 : Skel.RR_F1_S1) :
    Skel.RIIE1_E :=
  RIIE1_E_of_skel hB2 FrontierW70.rr64b2Seam hCH hS1

#print axioms RIIE1_E_of_skel

end CriticalCollapse.Cond
