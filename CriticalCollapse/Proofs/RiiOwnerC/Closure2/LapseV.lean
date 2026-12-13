module

public import CriticalCollapse.Proofs.RiiOwnerB.AuditLapseVClosedSource

@[expose] public section

namespace CriticalCollapse.RiiOwnerC.Closure2

open Set

/-- Graph node P:main-proposition-region-ii#lapse-first-derivative-V (paper §4 pointwise estimates):
all source clauses on the actual centre-data solution. Standing A is universal;
one cutoff and coefficient precede either sign, initial time, and fields. -/
theorem mainPropositionRegionII_lapseFirstDerivativeV (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ C > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) → ∀ uIn ∈ Ico (-U) 0, ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCenterData D (phiCenterLog c) Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      let P := regionIIV n c Λ uIn
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω2 (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      let ℓ : ℝ × ℝ → ℝ := fun p => Real.log (O p)
      (∀ p ∈ P, partialV P ℓ p = partialV P ℓ (uCurve c Λ (-|p.2|^(2*n)),p.2)+
        ∫ t in uCurve c Λ (-|p.2|^(2*n))..p.1,
          (Λ/2)*O (t,p.2)-partialU P Φ (t,p.2)*partialV P Φ (t,p.2)) ∧
      (∀ q ∈ regionI c Λ uIn,
        Real.log (2*(n:ℝ)*|q.2|^(c^2)*Ω2 q) =
          4*c^2*Real.log (1+Real.sqrt (q.2/q.1))+
            (Real.log (Ω2 q)-Real.log (garfinkleOmega2 c q))+
            Real.log (2*(n:ℝ)*(4:ℝ)^(-2*c^2)*|q.1|^(c^2)) ∧
        |partialV (regionI c Λ uIn) (fun q => Real.log (2*(n:ℝ)*|q.2|^(c^2)*Ω2 q)) q| ≤
          C*|q.1|^(-(1/2):ℝ)*|q.2|^(-(1/2):ℝ)) ∧
      (∀ p ∈ P, |partialV P ℓ p|+|partialV P ℓ (uCurve c Λ (-|p.2|^(2*n)),p.2)| ≤
        C*(|p.1|^(c^2+1)+|p.2|^((n:ℝ)-1)*|uCurve c Λ (-|p.2|^(2*n))|^(-(1/2):ℝ))) ∧
      ∃ L₀ : ℝ × ℝ → ℝ, ContinuousOn L₀ (P ∪ coneC0Minus uIn) ∧ EqOn L₀ (partialV P ℓ) P := by
  exact RiiOwnerB.AuditFix.lapseFirstDerivativeV_of_centerData n hn Λ hΛ A hA

end CriticalCollapse.RiiOwnerC.Closure2
