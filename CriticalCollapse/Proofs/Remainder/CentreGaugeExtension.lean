module

public import CriticalCollapse.Proofs.DoubleNull.Diffeo

@[expose] public section

namespace CriticalCollapse.Remainder
open Set Filter DoubleNull
open scoped Topology

private theorem contDiffOn_extendIdentity {m : ℕ} {a b s Y : ℝ} {g : ℝ → ℝ}
    (hbs : b < s) (hg : ContDiffOn ℝ m g (Icc b Y))
    (hFix : EqOn g id (Icc b s)) :
    ContDiffOn ℝ m (fun x => if x ≤ b then x else g x) (Icc a Y) := by
  intro x hx
  by_cases hxs : x < s
  · apply (contDiff_id.contDiffWithinAt (s := Icc a Y) (x := x)).congr_of_eventuallyEq_of_mem _ hx
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hxs).filter_mono nhdsWithin_le_nhds] with y _ hy
    by_cases hyb : y ≤ b
    · simp [hyb]
    · simpa only [ite_eq_right hyb] using hFix ⟨le_of_not_ge hyb,hy.le⟩
  · have hxB : b < x := hbs.trans_le (le_of_not_gt hxs)
    have hNear : Icc b Y ∈ 𝓝[Icc a Y] x := by
      filter_upwards [self_mem_nhdsWithin, (eventually_gt_nhds hxB).filter_mono nhdsWithin_le_nhds] with y hy hyB
      exact ⟨hyB.le,hy.2⟩
    apply ((hg x ⟨hxB.le,hx.2⟩).mono_of_mem_nhdsWithin hNear).congr_of_eventuallyEq_of_mem _ hx
    filter_upwards [(eventually_gt_nhds hxB).filter_mono nhdsWithin_le_nhds] with y hy
    exact ite_eq_right hy.not_ge

/-- Definition 6.2, normalized mixed coordinates. Extend the transition
between the two outgoing-cone charts by the identity along the centre.
Agreement on a right neighborhood of the vertex preserves the full
within-domain differentiability across the join. -/
theorem mixedGauge_extendBelowVertex {m : ℕ} {a b s Y Z : ℝ} {g gi : ℝ → ℝ}
    (hab : a ≤ b) (hbs : b < s) (hsY : s ≤ Y) (hsZ : s ≤ Z)
    (hg : IsIncrDiffeoOn m g gi (Icc b Y) (Icc b Z))
    (hFix : EqOn g id (Icc b s)) :
    let G := fun x => if x ≤ b then x else g x
    let Gi := fun x => if x ≤ b then x else gi x
    IsIncrDiffeoOn m G Gi (Icc a Y) (Icc a Z) ∧
      EqOn G g (Icc b Y) ∧ EqOn G id (Icc a b) := by
  intro G Gi
  have hgb : g b = b := hFix ⟨le_rfl,hbs.le⟩
  have hgiFix : EqOn gi id (Icc b s) := by
    intro x hx
    have h := hg.leftInvOn (show x ∈ Icc b Y from ⟨hx.1,hx.2.trans hsY⟩)
    rwa [hFix hx] at h
  have hgib : gi b = b := hgiFix ⟨le_rfl,hbs.le⟩
  have hExt (x : ℝ) (hx : x ∈ Icc b Y) : G x = g x := by
    rcases hx.1.eq_or_lt with h | h
    · subst x
      simpa [G] using hgb.symm
    · exact ite_eq_right h.not_ge
  have hExtInv (x : ℝ) (hx : x ∈ Icc b Z) : Gi x = gi x := by
    rcases hx.1.eq_or_lt with h | h
    · subst x
      simpa [Gi] using hgib.symm
    · exact ite_eq_right h.not_ge
  refine ⟨⟨ordConnected_Icc,ordConnected_Icc,?_,?_,?_,?_,?_,?_,?_,?_⟩,hExt,?_⟩
  · exact ⟨b,⟨hab,hbs.le.trans hsY⟩,s,⟨hab.trans hbs.le,hsY⟩,hbs.ne⟩
  · intro x hx
    by_cases hxb : x ≤ b
    · simpa only [G,ite_eq_left hxb] using
        (show x ∈ Icc a Z from ⟨hx.1,hxb.trans (hbs.le.trans hsZ)⟩)
    · rw [hExt x ⟨le_of_not_ge hxb,hx.2⟩]
      exact Icc_subset_Icc_left hab (hg.mapsTo ⟨le_of_not_ge hxb,hx.2⟩)
  · intro x hx
    by_cases hxb : x ≤ b
    · simpa only [Gi,ite_eq_left hxb] using
        (show x ∈ Icc a Y from ⟨hx.1,hxb.trans (hbs.le.trans hsY)⟩)
    · rw [hExtInv x ⟨le_of_not_ge hxb,hx.2⟩]
      exact Icc_subset_Icc_left hab (hg.mapsTo_inv ⟨le_of_not_ge hxb,hx.2⟩)
  · intro x hx
    by_cases hxb : x ≤ b
    · simp [G,Gi,hxb]
    · have hx' : x ∈ Icc b Y := ⟨le_of_not_ge hxb,hx.2⟩
      rw [hExt x hx',hExtInv _ (hg.mapsTo hx'),hg.leftInvOn hx']
  · intro x hx
    by_cases hxb : x ≤ b
    · simp [G,Gi,hxb]
    · have hx' : x ∈ Icc b Z := ⟨le_of_not_ge hxb,hx.2⟩
      rw [hExtInv x hx',hExt _ (hg.mapsTo_inv hx'),hg.rightInvOn hx']
  · exact contDiffOn_extendIdentity hbs hg.contDiffOn hFix
  · exact contDiffOn_extendIdentity hbs hg.contDiffOn_inv hgiFix
  · intro x hx y hy hxy
    by_cases hyb : y ≤ b
    · simpa only [G,ite_eq_left hyb,ite_eq_left (hxy.le.trans hyb)] using hxy
    · have hy' : y ∈ Icc b Y := ⟨le_of_not_ge hyb,hy.2⟩
      by_cases hxb : x ≤ b
      · rw [show G x = x from ite_eq_left hxb,hExt y hy']
        apply hxb.trans_lt
        rw [← hgb]
        exact hg.strictMonoOn ⟨le_rfl,hbs.le.trans hsY⟩ hy' (lt_of_not_ge hyb)
      · have hx' : x ∈ Icc b Y := ⟨le_of_not_ge hxb,hx.2⟩
        rw [hExt x hx',hExt y hy']
        exact hg.strictMonoOn hx' hy' hxy
  · intro x hx
    exact ite_eq_left hx.2

end CriticalCollapse.Remainder
