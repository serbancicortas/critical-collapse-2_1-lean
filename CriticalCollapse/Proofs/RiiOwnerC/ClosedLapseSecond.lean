module

public import CriticalCollapse.Proofs.RiiOwnerC.Closure2.LapseSecond
public import CriticalCollapse.Proofs.RiiOwnerC.ActualCurveData

@[expose] public section
namespace CriticalCollapse.RiiOwnerC
open Set Filter Topology MeasureTheory

/-- Graph node P:main-proposition-region-ii#lapse-second-derivatives (paper Section 4):
the complete source conclusion on the actual centre-data solution. All
predecessors and the complete matching trace are proved internally. The
curve datum comes from the unique actual source; U,C depend only on n,Lambda
and precede either canonical sign, initial time, fields and point. -/
theorem mainPropositionRegionII_lapseSecondDerivatives (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) → ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      0 < C ∧
        (∀ p ∈ (regionIIV n c Λ uIn),
          let l := fun q => Real.log (O q)
          let uC := uCurve c Λ (-|p.2| ^ (2*n))
          |partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l) p| ≤ C *
            (|p.1| ^ (c^2) + |p.2| ^ ((n:ℝ)-1) * |p.1| ^ (-3/2 : ℝ)) ∧
          |partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l) (uC,p.2)| ≤ C *
            |p.2| ^ ((n:ℝ)-2) * |uC| ^ (-1/2 : ℝ) ∧
          |partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l) p| ≤ C *
            (|p.1| ^ (2*c^2+2) + |p.2| ^ ((n:ℝ)-2) * |uC| ^ (-1/2 : ℝ))) ∧
        ∃ F G : ℝ × ℝ → ℝ,
          let l := fun q => Real.log (O q)
          ContinuousOn F ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧ ContinuousOn G ((regionIIV n c Λ uIn) ∪ coneC0Minus uIn) ∧
          EqOn F (partialU (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l)) (regionIIV n c Λ uIn) ∧ EqOn G (partialV (regionIIV n c Λ uIn) (partialV (regionIIV n c Λ uIn) l)) (regionIIV n c Λ uIn) := by
  obtain ⟨A,hA,UD,hUD,HD⟩ := actualSource_curveData n hn Λ hΛ
  obtain ⟨U,hU,C,hC,H⟩ := Closure2.mainPropositionRegionII_lapseSecondDerivatives n hn Λ hΛ A hA
  refine ⟨min UD U,lt_min hUD hU,C,hC,?_⟩
  intro c hc uIn huIn Ω2 r φ D hSol hData
  have huD : uIn ∈ Ico (-UD) 0 := ⟨by linarith [huIn.1,min_le_left UD U],huIn.2⟩
  have huU : uIn ∈ Ico (-U) 0 := ⟨by linarith [huIn.1,min_le_right UD U],huIn.2⟩
  exact H c hc uIn huU Ω2 r φ hSol hData (HD c hc uIn huD Ω2 r φ hSol hData)

end CriticalCollapse.RiiOwnerC
