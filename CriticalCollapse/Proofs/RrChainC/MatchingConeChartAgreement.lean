module

public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.RrChainB.OutgoingPowerCalculus

@[expose] public section

namespace CriticalCollapse.RrChainC
open Set GammaCe RrChainB

/-- Graph node RR-F1-T2 (RR-F1-DOWNSTREAM (3.2) and T2).
Equal within-domain radius derivatives on the closed outgoing cone give
the same clipped anomaly and integral-normalized outgoing coordinate,
including every within-domain jet of either quantity. -/
theorem rrF1T2_matchingConeChartAgreement {a b eps Λ m : ℝ}
    (D E : NonCollapsingSolutionData a b eps Λ) (hb : b < 0) (hm : 0 < m)
    (hRadius : EqOn (fun v => partialV D.domain D.radius (a,v))
      (fun v => partialV E.domain E.radius (a,v)) (Icc a b)) :
    let P := fun v : ℝ => -|v|^(1/(2*m))
    let anomaly := fun S : NonCollapsingSolutionData a b eps Λ => fun V =>
      let v := outgoingPowerInverse m (max (P a) V)
      eps*(2-eps)*Real.log (2*partialV S.domain S.radius (a,v))
    let chart := fun S => renormalizedV (anomaly S) (P b)
    EqOn (anomaly D) (anomaly E) (Iic (P b)) ∧
    EqOn (chart D) (chart E) (Iic (P b)) ∧
    ∀ W : Set ℝ, W ⊆ Iic (P b) → ∀ V ∈ W, ∀ j : ℕ,
      iteratedDerivWithin j (anomaly D) W V = iteratedDerivWithin j (anomaly E) W V ∧
      iteratedDerivWithin j (chart D) W V = iteratedDerivWithin j (chart E) W V := by
  intro P anomaly chart
  have ha := D.hab.trans hb
  have hPb : P b < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) _)
  have hPaPb : P a ≤ P b := by
    apply neg_le_neg
    exact Real.rpow_le_rpow (abs_nonneg b)
      (by rw [abs_of_neg ha,abs_of_neg hb]; exact neg_le_neg D.hab.le) (by positivity)
  have hMono := (rrF1ChDef_powerInverseGeometry hm).2.monotoneOn
  have hPa : P a ∈ Iio (0 : ℝ) := hPaPb.trans_lt hPb
  have hA : EqOn (anomaly D) (anomaly E) (Iic (P b)) := by
    intro V hV
    have hupper : max (P a) V ≤ P b := max_le hPaPb hV
    have hQ : max (P a) V ∈ Iio (0 : ℝ) := hupper.trans_lt hPb
    have hmem : outgoingPowerInverse m (max (P a) V) ∈ Icc a b := by
      have hlo := hMono hPa hQ (le_max_left (P a) V)
      have hhi := hMono hQ hPb hupper
      rw [show outgoingPowerInverse m (P a) = a from rrF1ChDef_powerInverse_left hm ha] at hlo
      rw [show outgoingPowerInverse m (P b) = b from rrF1ChDef_powerInverse_left hm hb] at hhi
      exact ⟨hlo,hhi⟩
    have hEq := hRadius hmem
    dsimp only at hEq
    dsimp only [anomaly]
    rw [hEq]
  have hC : EqOn (chart D) (chart E) (Iic (P b)) := by
    intro V hV
    show renormalizedV (anomaly D) (P b) V = renormalizedV (anomaly E) (P b) V
    unfold renormalizedV
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_ge (show V ≤ P b from hV)] at ht
    change Real.exp (anomaly D t) = Real.exp (anomaly E t)
    rw [hA (show t ∈ Iic (P b) from ht.2)]
  refine ⟨hA,hC,?_⟩
  intro W hW V hV j
  exact ⟨iteratedDerivWithin_congr (hA.mono hW) hV,
    iteratedDerivWithin_congr (hC.mono hW) hV⟩

end CriticalCollapse.RrChainC
