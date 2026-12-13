module

public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.I3Closed
public import CriticalCollapse.Proofs.B0ChainA.Recovery.Prio3.ScalarThird

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set

/-- Graph node P:main-proposition-region-ii#dV3-phi (arXiv v1 L.1839--1789):
all three source clauses with every predecessor proved internally.
Standing A is universal; U,C precede both signs, initial time and fields. -/
theorem dV3Phi (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω r φ →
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
  exact dV3Phi_of_inputs n hn Λ hΛ A hA (riiD3Phi n hn Λ hΛ A hA)

end CriticalCollapse.B0ChainARecovery.Prio3
