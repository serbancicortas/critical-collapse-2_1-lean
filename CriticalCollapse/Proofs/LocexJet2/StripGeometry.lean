module

public import CriticalCollapse.Proofs.LocexJet2.HalfDomain

@[expose] public section

namespace CriticalCollapse.LocexJet2

open Set Filter Topology

/-- Graph node LOCEX-JET: a half strip of
positive locally uniformly bounded-below width supplies the local strip geometry.
This derives the helper carrier directly from the source width hypothesis. -/
theorem locexJet_containsCentreStrip_of_width {K : Set (ℝ × ℝ)} {I : Set ℝ}
    (hI : IsOpen I) (width : ℝ → ℝ)
    (hlower : ∀ t ∈ I, ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[I] t, c ≤ width s)
    (hsub : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 < width p.2 → p.2 ∈ I → p ∈ K) :
    ContainsCentreStrip K I := by
  refine ⟨hI,?_⟩
  intro t ht
  obtain ⟨c,hc,hl⟩ := hlower t ht
  rw [nhdsWithin_eq_nhds.mpr (hI.mem_nhds ht)] at hl
  have hn : {s | c ≤ width s} ∩ I ∈ 𝓝 t := inter_mem hl (hI.mem_nhds ht)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hn
  let δ := min ε c
  have hδ : 0 < δ := lt_min hε hc
  have htime : ∀ s ∈ Ioo (t-δ) (t+δ), c ≤ width s ∧ s ∈ I := by
    intro s hs
    apply he
    change dist s t < ε
    rw [Real.dist_eq]
    apply abs_lt.mpr
    have hdε : δ ≤ ε := min_le_left _ _
    constructor <;> linarith [hs.1,hs.2]
  refine ⟨δ,hδ,fun s hs => (htime s hs).2,?_⟩
  intro p hp
  apply hsub p hp.1.1 _ (htime p.2 hp.2).2
  have hδc : δ ≤ c := min_le_right _ _
  exact hp.1.2.trans_le (hδc.trans (htime p.2 hp.2).1)

end CriticalCollapse.LocexJet2
