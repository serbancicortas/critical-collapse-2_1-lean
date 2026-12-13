module

public import CriticalCollapse.Proofs.RiiOwnerB.AuditFinalScalarClosedSource

@[expose] public section

namespace CriticalCollapse.RiiOwnerC.Closure2

open Set

/-- Graph node P:main-proposition-region-ii#dV2-phi (paper §4 pointwise estimates):
all source clauses on the actual centre-data solution. Standing A is universal;
one cutoff and coefficient precede either sign, initial time, and fields. -/
theorem mainPropositionRegionII_dV2Phi (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) → ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      (∀ p ∈ P,
        partialV P (fun q => Real.sqrt (R q)*partialV P Φ q) p =
        partialV P (fun q => Real.sqrt (R q)*partialV P Φ q)
          (uCurve c Λ (-|p.2|^(2*n)),p.2)-
        ∫ t in uCurve c Λ (-|p.2|^(2*n))..p.1,
          partialV P (fun q => (1/(2*Real.sqrt (R q)))*partialV P R q*partialU P Φ q) (t,p.2)) ∧
      (∀ p ∈ P,
        |partialV P (fun q => Real.sqrt (R q)*partialV P Φ q)
          (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤ C*|p.2|^((n:ℝ)-2)) ∧
      (∃ T₀ : ℝ × ℝ → ℝ, ContinuousOn T₀ (P ∪ coneC0Minus uIn) ∧
        EqOn T₀ (fun p => partialV P (fun q => Real.sqrt (R q)*partialV P Φ q)
          (uCurve c Λ (-|p.2|^(2*n)),p.2)) P ∧ (∀ p ∈ coneC0Minus uIn, T₀ p = 0)) ∧
      (∀ p ∈ P,
        |Real.sqrt (R p)*partialV P (partialV P Φ) p| ≤ C*(|p.2|^((n:ℝ)-2)+|p.1|^(2*c^2+5/2)) ∧
        |partialU P (partialV P (partialV P Φ)) p| ≤
          C*(|p.1|^(-(3/2):ℝ)*|p.2|^((n:ℝ)-2)+|p.1|^(2*c^2+1))) ∧
      ∃ S₀ M₀ : ℝ × ℝ → ℝ, ContinuousOn S₀ (P ∪ coneC0Minus uIn) ∧
        EqOn S₀ (partialV P (partialV P Φ)) P ∧ ContinuousOn M₀ (P ∪ coneC0Minus uIn) ∧
        EqOn M₀ (partialU P (partialV P (partialV P Φ))) P := by
  exact RiiOwnerB.AuditFix.dV2Phi_of_centerData n hn Λ hΛ A hA

end CriticalCollapse.RiiOwnerC.Closure2
