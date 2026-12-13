module

public import CriticalCollapse.Proofs.RrChainC.MatchingConePowerAnomaly
public import CriticalCollapse.Proofs.Prio7.SourceBoundaryContract
public import CriticalCollapse.Proofs.RrChainB.ChartSeam

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set Elem NCData GammaCe Rrx294 Ri211 RrChainA RrChainB

/-- RR-64-B2-SEAM (RR-64-B-C23 §5.5). The full source background
contract fixes the first two right jets of the actual clipped anomaly.
The first jet vanishes, while the second is the physical H-Gamma
coefficient times the square of the outgoing power-chart Jacobian. -/
theorem rr64b2Seam_actualAnomalyJets {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧
      ∀ uRR eRR : ℝ, uRR ≤ U → eRR ≤ 1/16 →
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-uRR) 0, ∀ eps ∈ Ioo (0:ℝ) (min eRR (eps1 uIn)),
      ∀ D : NonCollapsingSolutionData (uEps eps) (epsilonSeam c Λ eps) eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
        let a := uEps eps
        let b := epsilonSeam c Λ eps
        let m := 1/(2*(1-(cEps c eps)^2))
        let Q := fun v : ℝ => -|v|^(1/(2*m))
        let v := outgoingPowerInverse m
        let H := fun z => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,z))
        let E := fun t => if Q a < t then H (v t) else H (v (Q a))
        let I := Icc (Q a) (Q b)
        let j := 2*m*(-Q a)^(2*m-1)
        Q a < Q b ∧ Q b < 0 ∧ ContDiffOn ℝ 3 E I ∧
          E (Q a) = 0 ∧ derivWithin E I (Q a) = 0 ∧
          iteratedDerivWithin 2 E I (Q a) = j^2*(eps*(2-eps)*|Λ|/2) ∧
          ∀ A ≤ Q a, ContDiffOn ℝ 1 E (Icc A (Q b)) ∧
            EqOn E (fun _ => 0) (Icc A (Q a)) := by
  obtain ⟨_,_,_,_,U,hU,hU₁,H⟩ := Prio7.rrF1H_sourceContract hn hΛ
  refine ⟨U,hU,hU₁,?_⟩
  intro uRR eRR hu he c hc uIn huIn eps heps D hD hC a b m Q v H₀ E I j
  obtain ⟨_,h₀,h₁,h₂,_,_⟩ := H uRR eRR hu he c hc uIn huIn eps heps D hD hC
  dsimp only at h₁ h₂
  have he16 := heps.2.le.trans ((min_le_left _ _).trans he)
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hPar := rrP_parameterShifts hc₀ hc₁ heps.1.le he16
  have hce : cEps c eps ≠ 0 := sq_pos_iff.mp (by linarith only [hPar.2.2.2.1])
  have hm : 0 < m := div_pos one_pos (by linarith only [hPar.2.2.2.2.1,hc₁])
  have ha := uEps_neg heps.1
  have hb : b < 0 := vCurveEps_neg c Λ eps a hΛ hce ha
  have hQb : Q b < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr hb.ne) _)
  have hQab : Q a < Q b := by
    apply neg_lt_neg
    rw [abs_of_neg ha,abs_of_neg hb]
    exact Real.rpow_lt_rpow (neg_nonneg.mpr hb.le) (neg_lt_neg D.hab) (by positivity)
  have hv : v (Q a) = a := rrF1ChDef_powerInverse_left hm ha
  have hv' : outgoingPowerInverse m (Q a) = uEps eps := hv
  have hClip : E = (fun t => if Q a < t then H₀ (v t) else H₀ a) := by
    funext t
    change (if Q a < t then H₀ (v t) else H₀ (v (Q a))) = _
    rw [hv]
  have hMatch : E (Q a) = 0 := by
    change (if Q a < Q a then H₀ (v (Q a)) else H₀ (v (Q a))) = 0
    rw [ite_self,hv]
    exact h₀
  obtain ⟨hSmooth,hJets⟩ := rrF1T2_matchingConePowerAnomaly D hb hm
  obtain ⟨hE₁,hE₂,_⟩ := hJets (Q a) ⟨le_rfl,hQab.le⟩
  have hE₁' : derivWithin E I (Q a) = 0 := by
    dsimp only at hE₁
    rw [hv',h₁,mul_zero] at hE₁
    rw [hClip]
    exact hE₁
  have hE₂' : iteratedDerivWithin 2 E I (Q a) = j^2*(eps*(2-eps)*|Λ|/2) := by
    dsimp only at hE₂
    rw [hv',h₁,h₂,mul_zero,zero_add] at hE₂
    rw [hClip]
    exact hE₂
  refine ⟨hQab,hQb,hSmooth,hMatch,hE₁',hE₂',?_⟩
  intro A hA
  let E' := fun t => if Q a < t then E t else E (Q a)
  have hEq : E' = E := by
    funext t
    by_cases ht : Q a < t
    · exact ite_eq_left ht
    · change (if Q a < t then E t else E (Q a)) =
        (if Q a < t then H₀ (v t) else H₀ (v (Q a)))
      rw [ite_eq_right ht,ite_eq_right ht]
      change (if Q a < Q a then H₀ (v (Q a)) else H₀ (v (Q a))) = _
      rw [ite_self]
  have hWide := rrF1ChDef_constantExtension_C1 hA hQab.le (hSmooth.of_le (by norm_num)) hE₁'
  change ContDiffOn ℝ 1 E' (Icc A (Q b)) at hWide
  rw [hEq] at hWide
  refine ⟨hWide,?_⟩
  intro t ht
  have hConst : E t = E (Q a) := by
    change (if Q a < t then H₀ (v t) else H₀ (v (Q a))) =
      (if Q a < Q a then H₀ (v (Q a)) else H₀ (v (Q a)))
    rw [ite_eq_right (not_lt_of_ge ht.2),ite_self]
  exact hConst.trans hMatch

end CriticalCollapse.RrChainC
