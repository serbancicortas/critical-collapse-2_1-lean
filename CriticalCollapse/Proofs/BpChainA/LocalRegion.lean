module

public import CriticalCollapse.Proofs.BpChainA.Bootstrap

@[expose] public section
namespace CriticalCollapse.BpChainA
open Set Filter Topology

/-- The source localized bootstrap box:
the portion of P in the causal past of its box corner (U,V). -/
noncomputable def localBackgroundRegion (u0 v0 eps5 : ℝ) (s : ℝ → ℝ)
    (U V : ℝ) : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Ico u0 0 ∧ q.2 ∈ Icc 0 v0 ∧
    Real.sqrt q.2 * s q.1 ≤ eps5 ∧ q.1 ≤ U ∧ q.2 ≤ V}

/-- Graph node BP-BG, localized past-set step:
all integration segments in a bootstrap box remain in that same box. -/
theorem bg_local_region_past {u0 v0 eps5 U V : ℝ} {s : ℝ → ℝ}
    (hs : MonotoneOn s (Ico u0 0)) (hs0 : ∀ u ∈ Ico u0 0, 0 ≤ s u)
    {p q : ℝ × ℝ} (hp : p ∈ localBackgroundRegion u0 v0 eps5 s U V)
    (hq : q ∈ Ico u0 0 ×ˢ Icc 0 v0) (hqp : q.1 ≤ p.1 ∧ q.2 ≤ p.2) :
    q ∈ localBackgroundRegion u0 v0 eps5 s U V := by
  have hh := bg_region_past hs hs0
    (show p ∈ backgroundRegion u0 v0 eps5 s from ⟨hp.1, hp.2.1, hp.2.2.1⟩) hq hqp
  exact ⟨hh.1, hh.2.1, hh.2.2, hqp.1.trans hp.2.2.2.1,
    hqp.2.trans hp.2.2.2.2⟩

end CriticalCollapse.BpChainA
