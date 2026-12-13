module

public import CriticalCollapse.Proofs.RiiOwnerC.Closure3.I3Closed
public import CriticalCollapse.Proofs.RiiOwnerC.ActualCurveData

@[expose] public section
namespace CriticalCollapse.RiiOwnerC
open Set Filter Topology MeasureTheory

/-- Graph node RII-D3PHI (paper Section 4):
the complete source conclusion on the actual centre-data solution. All
predecessors and the complete matching trace are proved internally. The
curve datum comes from the unique actual source; U,C depend only on n,Lambda
and precede either canonical sign, initial time, fields and point. -/
theorem riiD3Phi (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
      ∃ UI > 0, ∃ CI > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
        ∀ uIn ∈ Ico (-UI) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
        let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
        IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
        let P := regionIIV n c Λ uIn
        let ρ : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
        let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
        let I3 := fun p : ℝ × ℝ => ∫ t in uCurve c Λ (-|p.2|^(2*n))..p.1,
          partialV P (partialV P (fun q => (1/(2*Real.sqrt (ρ q)))*
            partialV P ρ q*partialU P Φ q)) (t,p.2)
        (∀ p ∈ P, |I3 p| ≤ CI*(|p.1|^(3*c^2+7/2)+
          |p.2|^(2*(n:ℝ)-3)*|uCurve c Λ (-|p.2|^(2*n))|^(-1:ℝ)+
          |p.1|^(c^2+3/2)*|p.2|^((n:ℝ)-2)*|uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ))) ∧
        ∃ I : ℝ × ℝ → ℝ, ContinuousOn I (P ∪ coneC0Minus uIn) ∧ EqOn I I3 P := by
  obtain ⟨A,hA,UD,hUD,HD⟩ := actualSource_curveData n hn Λ hΛ
  obtain ⟨U,hU,C,hC,H⟩ := Closure3.riiD3Phi n hn Λ hΛ A hA
  refine ⟨min UD U,lt_min hUD hU,C,hC,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith [huIn.1,min_le_left UD U],huIn.2⟩
  have huU : uIn ∈ Ico (-U) 0 := ⟨by linarith [huIn.1,min_le_right UD U],huIn.2⟩
  exact H c hc uIn huU Ω r φ hSol hData (HD c hc uIn huD Ω r φ hSol hData)

end CriticalCollapse.RiiOwnerC
