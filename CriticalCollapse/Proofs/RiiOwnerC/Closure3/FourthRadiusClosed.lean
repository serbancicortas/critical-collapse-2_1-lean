module

public import CriticalCollapse.Proofs.RiiOwnerC.Closure3.LapseThirdClosed
public import CriticalCollapse.Proofs.RiiOwnerC.Closure3.FourthRadiusClosedInputs

@[expose] public section
namespace CriticalCollapse.RiiOwnerC.Closure3
open Set

/-- Graph node P:main-proposition-region-ii#dV4-r (arXiv v1 L.1874--1818):
the complete fourth-radius bound and joint extension. All predecessors,
including the entire third-lapse node, are instantiated internally. -/
theorem dV4R (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      (∃ H : ℝ × ℝ → ℝ, ContinuousOn H (P ∪ coneC0Minus uIn) ∧
        EqOn H (partialV P (partialV P (partialV P (partialV P R)))) P) ∧
      (∀ p ∈ P, |partialV P (partialV P (partialV P (partialV P R))) p| ≤
        C*(|p.1|^(4*c^2+5)+|p.1|^(c^2+2)*|p.2|^((n:ℝ)-2)*
          |uCurve c Λ (-|p.2|^(2*n))|^(-1/2:ℝ)+|p.2|^((n:ℝ)-3))) := by
  exact dV4R_of_lapseCancellation n hn Λ hΛ A hA
    (dV3LapseCancellation n hn Λ hΛ A hA)

end CriticalCollapse.RiiOwnerC.Closure3
