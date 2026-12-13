module

public import CriticalCollapse.Proofs.Mgp282.H1Algebra

@[expose] public section
namespace CriticalCollapse.Mgp282
open Set

/-- Graph node MG-H1#bootstrap, Step 8 (MASS-GAP L418–422): a continuous
cone-supremum satisfying the source strict improvement cannot first reach A.
This proves the bootstrap closure once the actual compact-cone supremum's
continuity and the Step 7 estimate have been instantiated. -/
lemma mgH1Bootstrap_closedInterval {a b A : ℝ} {f : ℝ → ℝ}
    (_hab : a ≤ b) (hA : 0 < A) (hf : ContinuousOn f (Icc a b)) (hinit : f a < A)
    (himprove : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, f s ≤ A) → f t ≤ (34 / 1000 : ℝ) * A) :
    ∀ t ∈ Icc a b, f t ≤ (34 / 1000 : ℝ) * A := by
  let K : Set ℝ := {t ∈ Icc a b | A ≤ f t}
  have hKclosed : IsClosed K :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := A))
  have hKcompact : IsCompact K := isCompact_Icc.of_isClosed_subset hKclosed (fun t ht => ht.1)
  have hKempty : K = ∅ := by
    by_contra he
    obtain ⟨u, hu⟩ := hKcompact.exists_isLeast (Set.nonempty_iff_ne_empty.mpr he)
    have hcont : ContinuousOn f (Icc a u) := hf.mono (Icc_subset_Icc_right hu.1.1.2)
    obtain ⟨c, hc, hec⟩ := intermediate_value_Icc hu.1.1.1 hcont ⟨hinit.le,hu.1.2⟩
    have hcK : c ∈ K := ⟨⟨hc.1,hc.2.trans hu.1.1.2⟩,hec.ge⟩
    have hcu : c = u := le_antisymm hc.2 (hu.2 hcK)
    have hfu : f u = A := hcu ▸ hec
    have hpref : ∀ s ∈ Icc a u, f s ≤ A := by
      intro s hs
      by_contra hsA
      have hsK : s ∈ K := ⟨⟨hs.1,hs.2.trans hu.1.1.2⟩,(lt_of_not_ge hsA).le⟩
      have hsu : s = u := le_antisymm hs.2 (hu.2 hsK)
      exact hsA (hsu ▸ hfu.le)
    have hi := himprove u hu.1.1 hpref
    rw [hfu] at hi
    linarith
  intro t ht
  apply himprove t ht
  intro s hs
  have hsI : s ∈ Icc a b := ⟨hs.1,hs.2.trans ht.2⟩
  by_contra hsA
  have hsK : s ∈ K := ⟨hsI,(lt_of_not_ge hsA).le⟩
  rw [hKempty] at hsK
  exact hsK

end CriticalCollapse.Mgp282
