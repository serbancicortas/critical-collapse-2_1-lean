module

public import CriticalCollapse.Proofs.BpChainA.Bootstrap
public import Mathlib.Topology.Order.Compact

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology

/-- Graph node BP-BG, uniform continuity step:
two continuous families on a fixed compact box close the bootstrap uniformly
in the box, provided each bounded prefix improves both ratios. -/
theorem bg_compact_bootstrap {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [Nonempty K] {F G : ℝ → K → ℝ}
    (hF : Continuous ↿F) (hG : Continuous ↿G)
    (h0 : ∀ p, F 0 p ≤ 100 ∧ G 0 p ≤ 100)
    (himprove : ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ z ∈ Icc 0 t, ∀ p, F z p ≤ 100 ∧ G z p ≤ 100) →
      ∀ p, F t p ≤ 1 ∧ G t p ≤ 2) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, F t p ≤ 1 ∧ G t p ≤ 2 := by
  let f := fun t => sSup (F t '' (univ : Set K))
  let g := fun t => sSup (G t '' (univ : Set K))
  have hf : Continuous f := isCompact_univ.continuous_sSup hF
  have hg : Continuous g := isCompact_univ.continuous_sSup hG
  have hFle : ∀ t p, F t p ≤ f t := by
    intro t p
    exact le_csSup (isCompact_univ.bddAbove_image
      (hF.comp (continuous_const.prodMk continuous_id)).continuousOn)
      (mem_image_of_mem _ (mem_univ p))
  have hGle : ∀ t p, G t p ≤ g t := by
    intro t p
    exact le_csSup (isCompact_univ.bddAbove_image
      (hG.comp (continuous_const.prodMk continuous_id)).continuousOn)
      (mem_image_of_mem _ (mem_univ p))
  have hsup : ∀ {H : K → ℝ} {c : ℝ}, (∀ p, H p ≤ c) →
      sSup (H '' (univ : Set K)) ≤ c := by
    intro H c h
    apply csSup_le (univ_nonempty.image H)
    rintro _ ⟨p, _, rfl⟩
    exact h p
  have hpath := bg_bootstrap_path hf.continuousOn hg.continuousOn
    ⟨hsup (fun p => (h0 p).1), hsup (fun p => (h0 p).2)⟩ (by
      intro t ht hprefix
      have hi := himprove t ht (fun z hz p =>
        ⟨(hFle z p).trans (hprefix z hz).1, (hGle z p).trans (hprefix z hz).2⟩)
      exact ⟨hsup (fun p => (hi p).1), hsup (fun p => (hi p).2)⟩)
  intro t ht p
  exact ⟨(hFle t p).trans (hpath t ht).1, (hGle t p).trans (hpath t ht).2⟩

end CriticalCollapse.BpChainA
