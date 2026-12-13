module

public import CriticalCollapse.Proofs.RiiOwnerC.SourceChartReuse
public import CriticalCollapse.Proofs.RiiOwnerA.SmoothSource

@[expose] public section

namespace CriticalCollapse.B0ChainARecovery.Prio2

open Set
open scoped ContDiff

/-- Graph node RII-SM (RII-MAIN-GAPS §6.5): the caller's actual C2
centre-data solution inherits the unique smooth source continuation and
its charted equations. No A is selected and no smoothness is assumed. -/
theorem actual_chart_smooth (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      let DV := (fun p : ℝ × ℝ => (p.1,coordV n p.2)) '' (regionI c Λ uIn ∪ regionII c Λ uIn)
      let O : ℝ × ℝ → ℝ := fun p => (2*(n:ℝ)*|p.2|^(2*(n:ℝ)-1))*Ω (Eiib299.chartW n p)
      let R : ℝ × ℝ → ℝ := fun p => r (Eiib299.chartW n p)
      let Φ : ℝ × ℝ → ℝ := fun p => φ (Eiib299.chartW n p)
      IsDoubleNullSolution 2 Λ DV O R Φ ∧
        (ContDiffOn ℝ ∞ O DV ∧ ContDiffOn ℝ ∞ R DV ∧ ContDiffOn ℝ ∞ Φ DV) := by
  obtain ⟨U,hU,H⟩ := RiiOwnerA.riiSm n hn Λ hΛ
  refine ⟨U,hU,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData DV O R Φ
  obtain ⟨hD,Ω₀,r₀,φ₀,_,_,_,⟨hO₀,hR₀,hΦ₀⟩,hUnique⟩ := H c hc uIn huIn
  obtain ⟨eO,eR,eΦ⟩ := hUnique Ω r φ hSol hData
  have hO : ContDiffOn ℝ ∞ Ω D := hO₀.congr (fun p hp => (eO hp).symm)
  have hR : ContDiffOn ℝ ∞ r D := hR₀.congr (fun p hp => (eR hp).symm)
  have hΦ : ContDiffOn ℝ ∞ φ D := hΦ₀.congr (fun p hp => (eΦ hp).symm)
  have HH := RiiOwnerC.source_chart_smooth (by omega : 1 ≤ n)
    (fun p (hp : p ∈ D) => hp.2.2) hSol ⟨hO,hR,hΦ⟩
  dsimp only at HH
  change D = _ at hD
  rw [hD] at HH
  exact HH

end CriticalCollapse.B0ChainARecovery.Prio2
