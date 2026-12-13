module

public import CriticalCollapse.Proofs.RrChainA.Anomaly
public import CriticalCollapse.Proofs.RrChainB.CurvePowerJets
public import CriticalCollapse.Proofs.RrChainB.SourceAnomalyChart

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set GammaCe RrChainA RrChainB

/-- Graph node RR-F1-T2 (RR-F1-DOWNSTREAM T2, (R-I)).
On the closed right interval of the outgoing power chart, the actual
cone anomaly has the three power-chain jets with the physical h₁, h₂
and h₃ of the signed lapse estimates. -/
theorem rrF1T2_matchingConePowerAnomaly {a b eps Λ m : ℝ}
    (D : NonCollapsingSolutionData a b eps Λ) (hb : b < 0) (hm : 0 < m) :
    let I := Icc a b
    let P := fun v : ℝ => -|v|^(1/(2*m))
    let J := Icc (P a) (P b)
    let v := outgoingPowerInverse m
    let dR := fun w => partialV D.domain D.radius (a,w)
    let H := fun w => eps*(2-eps)*Real.log (2*dR w)
    let h₁ := fun w => eps*(2-eps)*
      (partialV D.domain (partialV D.domain D.radius) (a,w)/dR w)
    let h₂ := fun w => eps*(2-eps)*
      (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,w)/dR w -
        (partialV D.domain (partialV D.domain D.radius) (a,w)/dR w)^2)
    let h₃ := derivWithin h₂ I
    let E := fun V => if P a < V then H (v V) else H (v (P a))
    ContDiffOn ℝ 3 E J ∧
    ∀ V ∈ J,
      let W := -V
      let j₁ := 2*m*W^(2*m-1)
      let j₂ := -(2*m)*(2*m-1)*W^(2*m-2)
      let j₃ := 2*m*(2*m-1)*(2*m-2)*W^(2*m-3)
      derivWithin E J V = j₁*h₁ (v V) ∧
      iteratedDerivWithin 2 E J V = j₂*h₁ (v V)+j₁^2*h₂ (v V) ∧
      iteratedDerivWithin 3 E J V =
        j₃*h₁ (v V)+3*j₁*j₂*h₂ (v V)+j₁^3*h₃ (v V) := by
  intro I P J v dR H h₁ h₂ h₃ E
  have ha := D.hab.trans hb
  have hPb : P b < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) _)
  have hPaPb : P a < P b := by
    apply neg_lt_neg
    exact Real.rpow_lt_rpow (abs_nonneg b)
      (by rw [abs_of_neg ha,abs_of_neg hb]; exact neg_lt_neg D.hab) (by positivity)
  have hNeg : J ⊆ Iio 0 := fun _ hV => hV.2.trans_lt hPb
  obtain ⟨hSmooth,hMono⟩ := rrF1ChDef_powerInverseGeometry hm
  have hMap : MapsTo v J I := by
    intro V hV
    have hlo := hMono.monotoneOn (hPaPb.trans hPb) (hNeg hV) hV.1
    have hhi := hMono.monotoneOn (hNeg hV) hPb hV.2
    change v (P a) ≤ v V at hlo
    change v V ≤ v (P b) at hhi
    rw [show v (P a) = a from rrF1ChDef_powerInverse_left hm ha] at hlo
    rw [show v (P b) = b from rrF1ChDef_powerInverse_left hm hb] at hhi
    exact ⟨hlo,hhi⟩
  have hEq : EqOn E (H ∘ v) J := by
    intro V hV
    rcases lt_or_eq_of_le hV.1 with hlt | heq
    · exact ite_eq_left hlt
    · rw [← heq]
      exact ite_eq_right (lt_irrefl _)
  have hH : ContDiffOn ℝ 3 H I := rrF1ChDef_actualAnomalyC3 D
  have hUnique := uniqueDiffOn_Icc D.hab
  have h₁Eq : EqOn (derivWithin H I) h₁ I :=
    fun w hw => (rrF1H_firstDerivative D hw).derivWithin (hUnique w hw)
  have h₂Eq : EqOn (derivWithin (derivWithin H I) I) h₂ I := by
    intro w hw
    rw [derivWithin_congr h₁Eq (h₁Eq hw)]
    exact (rrF1H_secondDerivative D hw).derivWithin (hUnique w hw)
  refine ⟨(hH.comp (hSmooth.mono hNeg) hMap).congr hEq,?_⟩
  intro V hV W j₁ j₂ j₃
  have hJets := rr64A_curvePowerJets D.hab hPaPb hPb hMap hH V hV
  have hw := hMap hV
  have h1Eq := h₁Eq hw
  have h2Eq := h₂Eq hw
  have h3Eq := derivWithin_congr h₂Eq h2Eq
  dsimp only at hJets
  rw [h1Eq,h2Eq,h3Eq] at hJets
  have hFirst : derivWithin E J V = derivWithin (H ∘ v) J V := derivWithin_congr hEq (hEq hV)
  rw [hFirst,iteratedDerivWithin_congr hEq hV,iteratedDerivWithin_congr hEq hV]
  exact hJets

end CriticalCollapse.RrChainC
