module

public import CriticalCollapse.Proofs.RiiOwnerC.SourceChartReuse
public import CriticalCollapse.Proofs.RiiOwnerA.SmoothSource

@[expose] public section
namespace CriticalCollapse.B0ChainARecovery.Prio3
open Set
open scoped ContDiff

/-- Graph predecessor RII-SM (RII-MAIN-GAPS 6.4--6.5): transfer the complete
landed smoothness output to the caller's actual centre-data solution by
uniqueness. No existential curve-data coefficient is exposed or substituted
for a caller's standing A. The conclusion includes the actual domain equality. -/
theorem sourceSmooth_of_centerData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      D = regionI c Λ uIn ∪ regionII c Λ uIn ∧
      ContDiffOn ℝ ∞ Ω D ∧ ContDiffOn ℝ ∞ r D ∧ ContDiffOn ℝ ∞ φ D := by
  obtain ⟨U,hU,H⟩ := RiiOwnerA.riiSm n hn Λ hΛ
  refine ⟨U,hU,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData
  obtain ⟨hD,Ω0,r0,φ0,_,_,_,⟨hO0,hR0,hP0⟩,hUnique⟩ := H c hc uIn huIn
  obtain ⟨hO,hR,hP⟩ := hUnique Ω r φ hSol hData
  exact ⟨hD,hO0.congr (fun p hp => (hO hp).symm),
    hR0.congr (fun p hp => (hR hp).symm),hP0.congr (fun p hp => (hP hp).symm)⟩

end CriticalCollapse.B0ChainARecovery.Prio3
