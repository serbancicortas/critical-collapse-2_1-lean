module

public import CriticalCollapse.Proofs.RiiOwnerC.ClosedRegularity

@[expose] public section
namespace CriticalCollapse.RiiOwnerC
open Set Filter Topology

/-- Graph node P:main-proposition-region-ii#mixed-derivative-continuity
(arXiv v1 L.1850--1815): all three named mixed continuous extensions, with
complete source predecessors proved internally on the same actual fields. -/
theorem mainPropositionRegionII_mixedDerivativeContinuity (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      let ρ : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      (let R := regionIIV n c Λ uIn
    let S := R ∪ coneC0Minus uIn
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧
      EqOn F (partialU R (partialV R (partialV R (fun p => Real.log (O p))))) R) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧
      EqOn F (partialU R (partialU R (partialV R (partialV R ρ)))) R) ∧
    (∃ F : ℝ × ℝ → ℝ, ContinuousOn F S ∧
      EqOn F (partialU R (partialV R (partialV R (partialV R ρ)))) R)) := by
  obtain ⟨U,hU,H⟩ := regionII_regularity n hn Λ hΛ
  refine ⟨U,hU,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData ρ O Φ
  exact (H c hc uIn huIn Ω r φ hSol hData).1

end CriticalCollapse.RiiOwnerC
