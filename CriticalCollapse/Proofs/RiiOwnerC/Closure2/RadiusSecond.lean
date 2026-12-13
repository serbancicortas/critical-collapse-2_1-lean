module

public import CriticalCollapse.Proofs.RiiOwnerB.AuditRadiusClosedSource

@[expose] public section

namespace CriticalCollapse.RiiOwnerC.Closure2

open Set

/-- Graph node P:main-proposition-region-ii#dV2-r-and-du2-r (paper §4 pointwise estimates):
all source clauses on the actual centre-data solution. Standing A is universal;
one cutoff and coefficient precede either sign, initial time, and fields. -/
theorem mainPropositionRegionII_dV2RAndDu2R (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) → ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      (∀ p ∈ P,
        |partialV P (partialV P R) p| ≤ C *
          (|p.1| ^ (2 * c ^ 2 + 3) + |p.1| ^ (c ^ 2 + 2) *
            (|p.2| ^ ((n : ℝ) - 1) * |uCurve c Λ (-|p.2| ^ (2 * n))| ^ (-(1 / 2) : ℝ)) +
            |p.2| ^ (2 * (n : ℝ) - 2)) ∧
        |partialU P (partialU P R) p| ≤ C * |p.1|) ∧
      ∃ VV₀ UU₀ : ℝ × ℝ → ℝ,
        ContinuousOn VV₀ (P ∪ coneC0Minus uIn) ∧ EqOn VV₀ (partialV P (partialV P R)) P ∧
        ContinuousOn UU₀ (P ∪ coneC0Minus uIn) ∧ EqOn UU₀ (partialU P (partialU P R)) P := by
  exact RiiOwnerB.AuditFix.radiusSecond_of_centerData n hn Λ hΛ A hA

end CriticalCollapse.RiiOwnerC.Closure2
