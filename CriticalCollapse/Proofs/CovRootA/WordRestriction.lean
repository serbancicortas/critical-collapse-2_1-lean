module

public import CriticalCollapse.Proofs.Reg41.Assembly
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set B0

/-- Graph node COV-RESTRICT-DERIVED, derivative
transport: every ordered coordinate word through the classical order is unchanged
when its within-domain derivative is restricted to a set with unique derivatives. -/
theorem reg41Word_subset {D Q : Set (ℝ × ℝ)} (hsub : Q ⊆ D)
    (hD : UniqueDiffOn ℝ D) (hQ : UniqueDiffOn ℝ Q)
    {N : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ N f D)
    (j : ℕ) (hj : j ≤ N) (w : Fin j → Bool) :
    EqOn (reg41Word Q j w f) (reg41Word D j w f) Q := by
  intro p hp
  rw [← iteratedFDerivWithin_dir_eq_reg41Word hQ (hf.mono hsub) j hj w p hp,
    ← iteratedFDerivWithin_dir_eq_reg41Word hD hf j hj w p (hsub hp),
    iteratedFDerivWithin_subset hsub hQ hD (hf.of_le (by exact_mod_cast hj)) hp]

/-- Graph node COV-RESTRICT-DERIVED, ordered-jet
extension clause of REG41: the same continuous extension witnesses work on the
restricted region and cone, for all coordinate words in the source order range. -/
theorem reg41WordExtensions_subset {D Q C C' : Set (ℝ × ℝ)}
    (hsub : Q ⊆ D) (hcone : C' ⊆ C)
    (hD : UniqueDiffOn ℝ D) (hQ : UniqueDiffOn ℝ Q)
    {N : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ N f D)
    (hext : Reg41WordExtensions D C N f) :
    Reg41WordExtensions Q C' N f := by
  intro j hj w
  obtain ⟨F, hF, hFe⟩ := hext j hj w
  refine ⟨F, hF.mono (union_subset_union hsub hcone), ?_⟩
  intro p hp
  exact (hFe (hsub hp)).trans (reg41Word_subset hsub hD hQ hf j hj w hp).symm

end CriticalCollapse.CovRootA
