module

public import CriticalCollapse.Proofs.RiiOwnerC.Closure3.ScalarThirdClosed
public import CriticalCollapse.Proofs.RiiOwnerC.ActualCurveData

@[expose] public section
namespace CriticalCollapse.RiiOwnerC
open Set Filter Topology MeasureTheory

/-- Graph node P:main-proposition-region-ii#dV3-phi (paper Section 4):
the complete source conclusion on the actual centre-data solution. All
predecessors and the complete matching trace are proved internally. The
curve datum comes from the unique actual source; U,C depend only on n,Lambda
and precede either canonical sign, initial time, fields and point. -/
theorem mainPropositionRegionII_dV3Phi (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      let P := regionIIV n c Λ uIn
      let ρ : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      (∀ p ∈ P,
        |partialV P (partialV P (fun q => Real.sqrt (ρ q)*partialV P Φ q))
          (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤ C*|p.2|^((n:ℝ)-3) ∧
        |Real.sqrt (ρ p)*partialV P (partialV P (partialV P Φ)) p| ≤
          C*(|p.1|^(3*c^2+7/2)+|p.2|^((n:ℝ)-3)+
            |p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ)*|p.1|^(c^2+3/2))) ∧
      ∃ F : ℝ × ℝ → ℝ, ContinuousOn F (P ∪ coneC0Minus uIn) ∧
        EqOn F (partialV P (partialV P (partialV P Φ))) P := by
  obtain ⟨A,hA,UD,hUD,HD⟩ := actualSource_curveData n hn Λ hΛ
  obtain ⟨U,hU,C,hC,H⟩ := Closure3.dV3Phi n hn Λ hΛ A hA
  refine ⟨min UD U,lt_min hUD hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith [huIn.1,min_le_left UD U],huIn.2⟩
  have huU : uIn ∈ Ico (-U) 0 := ⟨by linarith [huIn.1,min_le_right UD U],huIn.2⟩
  exact H c hc uIn huU Ω r φ hSol hData (HD c hc uIn huD Ω r φ hSol hData)

end CriticalCollapse.RiiOwnerC
