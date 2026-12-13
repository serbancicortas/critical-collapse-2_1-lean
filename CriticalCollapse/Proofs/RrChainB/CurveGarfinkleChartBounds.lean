module

public import CriticalCollapse.Proofs.RrChainB.CurvePhysicalChartJets
public import CriticalCollapse.Proofs.RrChainB.CurveHigherWeights
public import CriticalCollapse.Proofs.GarfEight.Bounds

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set GarfExact

/-- RR-64-A (C1, C4), RR-64A-CLOSE §2.3. The landed physical
Garfinkle estimates give the three real-index chart bounds
on the closed outgoing fibre. -/
theorem rr64A_garfinkleChartScalarBounds {c m N u b : ℝ}
    (hc : |c| ≤ 1) (hm : 1 ≤ m) (hmN : m ≤ N) (hub : u < b) (hb : b < 0) :
    let J := Icc (-|u|^(1/(2*m))) (-|b|^(1/(2*m)))
    let F := fun V => phi c (u,outgoingPowerInverse m V)
    ∀ V ∈ J,
      let X := |u|
      let W := -V
      |derivWithin F J V| ≤ (2*N)*X^(-1/2:ℝ)*W^(m-1) ∧
      |iteratedDerivWithin 2 F J V| ≤ 2*(2*N)^2*X^(-1/2:ℝ)*W^(m-2) ∧
      |iteratedDerivWithin 3 F J V| ≤ 5*(2*N)^3*X^(-1/2:ℝ)*W^(m-3) := by
  intro J F V hV X W
  have hM : 0 < m := by linarith only [hm]
  have hu : u < 0 := hub.trans hb
  have hW : 0 < W :=
    neg_pos.mpr (hV.2.trans_lt (neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) _)))
  have hSlice (v : ℝ) (hv : v ∈ Icc u b) : (u,v) ∈ D0 :=
    ⟨hv.1,hv.2.trans_lt hb⟩
  have hSmooth : ContDiffOn ℝ 3 (phi c) D0 :=
    (garfExact_smooth c).2.of_le (by norm_num)
  obtain ⟨_,_,hJets⟩ := rr64A_physicalChartJets hub hb hM garfExact_uniqueDiff hSmooth hSlice
  let p := (u,outgoingPowerInverse m V)
  have hp : p ∈ D0 := by
    obtain ⟨_,hMono⟩ := rrF1ChDef_powerInverseGeometry hM
    have hVneg : V < 0 := neg_pos.mp hW
    have hUL : -|u|^(1/(2*m)) < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _)
    have hU := hMono.monotoneOn hUL hVneg hV.1
    rw [rrF1ChDef_powerInverse_left hM hu] at hU
    exact ⟨hU,neg_neg_of_pos (Real.rpow_pos_of_pos hW _)⟩
  have hY : |p.2| = W^(2*m) := by
    change |-W^(2*m)| = W^(2*m)
    rw [abs_neg,abs_of_pos (Real.rpow_pos_of_pos hW _)]
  obtain ⟨_,h₁,_,h₂,_,h₃,_,_⟩ := GarfEight.garfEight_sourceBounds c hc hp
  rw [abs_mul,Real.mul_rpow (abs_nonneg p.1) (abs_nonneg p.2),hY,← Real.rpow_mul hW.le,
    show 2*m*(-(1:ℝ)/2) = m-2*m by ring] at h₁
  rw [hY,← Real.rpow_mul hW.le,show 2*m*(-(3:ℝ)/2) = m-4*m by ring] at h₂
  rw [hY,← Real.rpow_mul hW.le,show 2*m*(-(5:ℝ)/2) = m-6*m by ring] at h₃
  obtain ⟨H₁,H₂,H₃⟩ := hJets V hV
  rw [H₁,H₂,H₃]
  exact rr64A_curvePowerJetWeights hm hmN hW h₁ h₂ h₃

end CriticalCollapse.RrChainB
