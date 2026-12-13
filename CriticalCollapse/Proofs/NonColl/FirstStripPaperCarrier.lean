module

public import CriticalCollapse.Proofs.NonColl.FirstStripPowerHighRows
public import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Cond.FirstStripFrozen Elem EpsChainB NCData Rrx294 RrChainC

/-- Proposition 6.2, M2 (TeX L.2564–2566). The negative power chart on
the prescribed first strip has exactly the source carrier S1V. In
particular the carrier includes the matching-curve and terminal edges. -/
theorem firstStrip_powerCarrier_eq_paper
    {c Λ a eps : ℝ} (hΛ : Λ < 0) (he : 0 < eps) (hd : cEps c eps ≠ 0)
    (hd₂ : (cEps c eps)^2 < 1) :
    (fun p : ℝ × ℝ => (p.1,negativePowerChart (1-(cEps c eps)^2) p.2)) ''
        firstStrip c Λ a eps =
      (fun p : ℝ × ℝ => (p.1,coordVEpsMap c eps p.2)) '' regionIIEpsS1Set c Λ a eps := by
  have hCut : epsilonSeam c Λ eps = vCurve ((1-eps)*c) Λ (uEpsVal eps) :=
    congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps) (uEps eps)
  have hNeg : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps _ hΛ hd (uEps_neg he)
  have hStrip : firstStrip c Λ a eps = regionIIEpsS1Set c Λ a eps := by
    ext p
    simp only [firstStrip,NCData.regionIIEps,regionIIEpsS1Set,mem_ofPred_eq,
      Eps290.vCurveEps_eq_vCurve,hCut]
    exact ⟨fun hp => ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,hp.2⟩,
      fun hp => ⟨⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (hCut ▸ hNeg).le⟩,hp.2.2.2⟩⟩
  rw [← hStrip]
  apply image_congr
  intro p hp
  have hv : p.2 < 0 := hp.2.trans_lt hNeg
  have hExp : 1/(2*firstStripIndex c eps) = 1-(cEps c eps)^2 :=
    firstStripPower_exponent hd₂
  refine Prod.ext rfl ?_
  change -(-p.2)^(1-(cEps c eps)^2) = -|p.2|^(1/(2*firstStripIndex c eps))
  rw [abs_of_neg hv,hExp]

end CriticalCollapse.NonColl
