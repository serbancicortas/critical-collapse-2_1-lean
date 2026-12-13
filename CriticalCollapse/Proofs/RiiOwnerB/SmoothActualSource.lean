module

public import CriticalCollapse.Proofs.RiiOwnerB.BootstrapClosure

@[expose] public section

namespace CriticalCollapse.RiiOwnerB

open Set
open scoped ContDiff

/-- Graph node P:main-proposition-region-ii#dV2-phi (arXiv v1 L.1794–1796):
the actual C2 centre-data source solution inherits C3 regularity from the
proved unique smooth global continuation. Higher regularity is derived,
not added as a source hypothesis. -/
theorem smooth3_of_centerData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*n) →
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let D := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
      IsDoubleNullSolution 3 Λ D Ω r φ := by
  obtain ⟨U,hU,H⟩ := RiiOwnerA.riiSm n hn Λ hΛ
  refine ⟨U,hU,?_⟩
  intro c hc uIn huIn Ω r φ D hSol hData
  obtain ⟨_,Ω₀,r₀,φ₀,_,_,_,⟨hO₀,hR₀,hΦ₀⟩,hUnique⟩ := H c hc uIn huIn
  obtain ⟨eO,eR,eΦ⟩ := hUnique Ω r φ hSol hData
  have hO : ContDiffOn ℝ ∞ Ω D := hO₀.congr (fun p hp => (eO hp).symm)
  have hR : ContDiffOn ℝ ∞ r D := hR₀.congr (fun p hp => (eR hp).symm)
  have hΦ : ContDiffOn ℝ ∞ φ D := hΦ₀.congr (fun p hp => (eΦ hp).symm)
  exact ⟨by norm_num,hSol.2.1,hO.of_le (by simp),hR.of_le (by simp),hΦ.of_le (by simp),
    hSol.2.2.2.2.2.1,hSol.2.2.2.2.2.2⟩

end CriticalCollapse.RiiOwnerB
