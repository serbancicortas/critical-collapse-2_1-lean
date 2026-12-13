module

public import CriticalCollapse.Proofs.RiiOwnerB.LapseUClosedSource

@[expose] public section

namespace CriticalCollapse.B0ChainARecovery.Prio2

open Set

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-u (paper §4 pointwise estimates):
all source clauses on the actual centre-data solution. Standing A is universal;
one cutoff and coefficient precede either sign, initial time, and fields. -/
theorem mainPropositionRegionII_lapseFirstDerivativeU (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      let ℓ : ℝ × ℝ → ℝ := fun p => Real.log (O p)
      (∀ p ∈ P, partialU P ℓ p = partialU P ℓ (p.1,coordV n (vCurve c Λ p.1)) +
        ∫ V in coordV n (vCurve c Λ p.1)..p.2,
          (Λ/2)*O (p.1,V)-partialU P Φ (p.1,V)*partialV P Φ (p.1,V)) ∧
      (∀ p ∈ P, |partialU P ℓ p| ≤ C*|p.1|^(-1:ℝ)) ∧
      ∃ L : ℝ × ℝ → ℝ, ContinuousOn L (P ∪ coneC0Minus uIn) ∧ EqOn L (partialU P ℓ) P := by
  exact RiiOwnerB.lapseFirstDerivativeU_of_centerData n hn Λ hΛ A hA

end CriticalCollapse.B0ChainARecovery.Prio2
