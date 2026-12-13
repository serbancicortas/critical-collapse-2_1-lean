module

public import CriticalCollapse.Proofs.CovRootA.WordRestriction
public import CriticalCollapse.Proofs.CovRootA.JetRestriction
public import CriticalCollapse.Proofs.CovRootA.RestrictedGeometry

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set B0

/-- Graph node COV-RESTRICT-DERIVED: the
ordered-word part of REG41 follows directly from the selected global SOL
regularity. The continuous representative is the global Frechet jet, evaluated
on the same coordinate directions; no independent extension is selected. -/
theorem reg41WordExtensions_of_commonDomain {D R C : Set (ℝ × ℝ)}
    (hR : R ⊆ D) (hC : C ⊆ D) (hD : UniqueDiffOn ℝ D)
    (hQR : UniqueDiffOn ℝ R) {N : ℕ} {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ N f D) : Reg41WordExtensions R C N f := by
  intro j hj w
  refine ⟨fun p => iteratedFDerivWithin ℝ j f D p (fun i => reg41Dir (w i)), ?_, ?_⟩
  · apply ContinuousOn.mono _ (union_subset hR hC)
    exact (continuous_eval_const (fun i => reg41Dir (w i))).comp_continuousOn
      (hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast hj) hD)
  · intro p hp
    dsimp only
    rw [← iteratedFDerivWithin_subset hR hQR hD
      (hf.of_le (by exact_mod_cast hj)) hp]
    exact iteratedFDerivWithin_dir_eq_reg41Word hQR (hf.mono hR) j hj w p hp

/-- Graph node COV-RESTRICT-DERIVED: transverse
jets of restrictions of one classical field agree on the common boundary.
This derives JET from SOL rather than assuming an additional matching premise. -/
theorem iteratePartialV_eq_of_commonDomain {D R Q : Set (ℝ × ℝ)}
    (hR : R ⊆ D) (hQ : Q ⊆ D) (hD : UniqueDiffOn ℝ D)
    (hQR : UniqueDiffOn ℝ R) (hQQ : UniqueDiffOn ℝ Q)
    {N : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ N f D)
    {j : ℕ} (hj : j ≤ N) {p : ℝ × ℝ} (hpR : p ∈ R) (hpQ : p ∈ Q) :
    (partialV R)^[j] f p = (partialV Q)^[j] f p := by
  exact (iteratePartialV_subset hR hD hQR j
    (hf.of_le (by exact_mod_cast hj)) hpR).trans
      (iteratePartialV_subset hQ hD hQQ j
        (hf.of_le (by exact_mod_cast hj)) hpQ).symm

end CriticalCollapse.CovRootA
