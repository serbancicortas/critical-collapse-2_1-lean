module

public import CriticalCollapse.Proofs.MiscBGB.PhysicalSource

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem
open scoped ContDiff

/-- BRANCH-ZERO L393-398 and STRIP-UNIQ section 2.3(d): the selected
raw source fields themselves form the smooth centre-normalized solution on
D, including its initial edge and centre. The existential pasted witnesses
are identified with those same source fields on both pieces internally. -/
theorem bgSource_solution {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (uIn : ℝ) (hu : uIn ∈ Ico (-bgSourceCutoff hn hΛ) 0) :
    let O := bgSourceLapse hn hΛ uIn
    let r := bgSourceRadius hn hΛ uIn
    let phi := bgSourceScalar hn hΛ uIn
    let D := B0.b0D uIn
    (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ D O r phi) ∧
      HasCenterData D (phiCenterLog (b0c n)) O r phi ∧
      ContDiffOn ℝ ∞ O D ∧ ContDiffOn ℝ ∞ r D ∧ ContDiffOn ℝ ∞ phi D := by
  intro O r phi D
  obtain ⟨Og,rg,pg,hI,hII,hs,hd,_,_⟩ := (bgSource_spec hn hΛ uIn hu).2.2
  have join {f g : ℝ × ℝ → ℝ}
      (h1 : EqOn f g (B0.regionI n Λ uIn))
      (h2 : EqOn f g (B0.regionII n Λ uIn)) : EqOn f g D := by
    intro p hp
    have hu0 : p.1 < 0 := hp.2.1.trans_lt hp.2.2
    by_cases hv : p.2 ≤ b0vC n Λ p.1
    · exact h1 ⟨hp.1,hu0,hp.2.1,hv⟩
    · exact h2 ⟨hp.1,hu0,(not_le.mp hv).le,hp.2.2⟩
  have hO := join hI.1 hII.1
  have hr := join hI.2.1 hII.2.1
  have hp := join hI.2.2 hII.2.2
  have hs' : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ D O r phi :=
    fun k hk => GarfProv.solution_congr hO.symm hr.symm hp.symm (hs k hk)
  refine ⟨hs',RiiOwnerA.riiBc_centerData_congr hO.symm hr.symm hp.symm hd,?_,?_,?_⟩
  · apply contDiffOn_infty.mpr
    intro j
    exact (hs' (max 2 j) (by omega)).2.2.1.of_le (by exact_mod_cast (le_max_right 2 j))
  · apply contDiffOn_infty.mpr
    intro j
    exact (hs' (max 2 j) (by omega)).2.2.2.1.of_le (by exact_mod_cast (show j ≤ max 2 j + 1 by omega))
  · apply contDiffOn_infty.mpr
    intro j
    exact (hs' (max 2 j) (by omega)).2.2.2.2.1.of_le (by exact_mod_cast (le_max_right 2 j))

end CriticalCollapse.MiscBGB
