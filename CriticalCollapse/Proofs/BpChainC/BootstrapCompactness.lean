module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set Filter Topology

/-- BP-PERT#openness-closedness-existence,:
the compact top edge has a uniform right-hand height extension inside any
open set of strict bootstrap gaps. This is the uniformity step, separate
from the source limiting-height PDE existence argument. -/
theorem bpPert_compact_top_extension {a b w : ℝ} {G : Set (ℝ × ℝ)}
    (hG : IsOpen G) (hedge : Icc a b ×ˢ {w} ⊆ G) :
    ∃ w' > w, Icc a b ×ˢ Icc w w' ⊆ G := by
  obtain ⟨U,V,-,hV,hIU,hwV,hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hG hedge
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hwV (show w ∈ ({w} : Set ℝ) from rfl)))
  refine ⟨w+ε/2,by linarith,?_⟩
  rintro ⟨u,t⟩ ⟨hu,ht⟩
  apply hUV
  refine ⟨hIU hu,hball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (by linarith [ht.1])]
  linarith [ht.2]

/-- BP-PERT#openness-closedness-existence, L.641-649: finitely many
continuous strict gaps on the whole compact top edge hold at a common
larger height. This is an analytic helper, with no unproved node fragment
presented as a graph predecessor. -/
theorem bpPert_finite_gap_extension {n : ℕ} {a b w : ℝ}
    (f g : Fin n → ℝ × ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (hgap : ∀ i, ∀ u ∈ Icc a b, f i (u,w) < g i (u,w)) :
    ∃ w' > w, ∀ q ∈ Icc a b ×ˢ Icc w w', ∀ i, f i q < g i q := by
  let G := {q : ℝ × ℝ | ∀ i, f i q < g i q}
  have hG : IsOpen G := by
    simpa only [G,setOf_forall] using isOpen_iInter_of_finite (fun i => isOpen_lt (hf i) (hg i))
  have hsub : Icc a b ×ˢ {w} ⊆ G := by
    rintro ⟨u,t⟩ ⟨hu,ht⟩
    have ht' : t=w := ht
    subst t
    exact fun i => hgap i u hu
  obtain ⟨w',hw',hext⟩ := bpPert_compact_top_extension hG hsub
  exact ⟨w',hw',fun q hq => hext hq⟩

end CriticalCollapse.BpChainC
