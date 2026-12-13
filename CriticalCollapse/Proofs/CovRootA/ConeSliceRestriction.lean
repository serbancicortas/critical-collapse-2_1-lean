module

public import CriticalCollapse.Proofs.CovRootA.JetRestriction

@[expose] public section

namespace CriticalCollapse.CovRootA

open Set B0

/-- Graph nodes COV-RESTRICT-BG(d) and COV-RESTRICT-DERIVED, HYP51
clause:
the u-slice derivative of a transverse cone jet restricts with the same value.
Only the jet itself needs classical regularity; its top u derivative is a slice
derivative, so no additional Frechet derivative of that jet is assumed. -/
theorem coneJet_hasDerivWithinAt_restrict {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn u1 : ℝ} (hΛ : Λ < 0) (hu1 : uIn ≤ u1)
    {N j : ℕ} (hj : j ≤ N) {f : ℝ × ℝ → ℝ} {a : ℝ → ℝ}
    (hf : ContDiffOn ℝ N f (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn))
    (hder : ∀ u ∈ Ico uIn 0,
      HasDerivWithinAt
        (fun t => (partialV (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn))^[j] f (t, 0))
        (a u) (Ico uIn 0) u) :
    ∀ u ∈ Ico u1 0,
      HasDerivWithinAt
        (fun t => (partialV (toUV n '' regionII n Λ u1 ∪ coneC0minus u1))^[j] f (t, 0))
        (a u) (Ico u1 0) u := by
  have hsubR : toUV n '' regionII n Λ u1 ⊆ toUV n '' regionII n Λ uIn := by
    apply image_mono
    rw [regionII_restrict hu1]
    exact inter_subset_left
  have hsubC : coneC0minus u1 ⊆ coneC0minus uIn := fun p hp =>
    ⟨hu1.trans hp.1, hp.2⟩
  have hsub := union_subset_union hsubR hsubC
  have hD := uniqueDiffOn_regionIIClosure hn (uIn := uIn) hΛ
  have hQ := uniqueDiffOn_regionIIClosure hn (uIn := u1) hΛ
  have heq : EqOn
      (fun t => (partialV (toUV n '' regionII n Λ u1 ∪ coneC0minus u1))^[j] f (t, 0))
      (fun t => (partialV (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn))^[j] f (t, 0))
      (Ico u1 0) := by
    intro t ht
    exact iteratePartialV_subset hsub hD hQ j (hf.of_le (by exact_mod_cast hj))
      (Or.inr ⟨ht.1, ht.2, rfl⟩)
  intro u hu
  have hd := (hder u ⟨hu1.trans hu.1, hu.2⟩).mono
    (show Ico u1 0 ⊆ Ico uIn 0 from fun t ht => ⟨hu1.trans ht.1, ht.2⟩)
  exact hd.congr_of_mem heq hu

/-- Graph nodes COV-RESTRICT-BG(d) and COV-RESTRICT-DERIVED, HYP51
clause: every bound for the classical u-slice
derivative of a transverse cone jet transfers with the same bound function.
This includes order four of scalar/log lapse and order five of radius. -/
theorem coneJet_derivWithin_bound_restrict {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn u1 : ℝ} (hΛ : Λ < 0) (hu1 : uIn ≤ u1)
    {N j : ℕ} (hj : j ≤ N) {f : ℝ × ℝ → ℝ} {a B : ℝ → ℝ}
    (hf : ContDiffOn ℝ N f (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn))
    (hder : ∀ u ∈ Ico uIn 0,
      HasDerivWithinAt
        (fun t => (partialV (toUV n '' regionII n Λ uIn ∪ coneC0minus uIn))^[j] f (t, 0))
        (a u) (Ico uIn 0) u)
    (hbound : ∀ u ∈ Ico uIn 0, |a u| ≤ B u) :
    ∀ u ∈ Ico u1 0,
      |derivWithin
        (fun t => (partialV (toUV n '' regionII n Λ u1 ∪ coneC0minus u1))^[j] f (t, 0))
        (Ico u1 0) u| ≤ B u := by
  intro u hu
  have hd := coneJet_hasDerivWithinAt_restrict hn hΛ hu1 hj hf hder u hu
  rw [hd.derivWithin (uniqueDiffOn_Ico u1 0 u hu)]
  exact hbound u ⟨hu1.trans hu.1, hu.2⟩

end CriticalCollapse.CovRootA
