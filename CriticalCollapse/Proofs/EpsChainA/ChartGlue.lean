module

public import CriticalCollapse.Proofs.Eps290.AreaData
public import CriticalCollapse.Proofs.Eps290.RaychaudhuriChange

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set Filter Topology

/-- Graph node P:non-collapsing-data-on-uepsilon-definition
(source L2303–2328), analytic chart assembly. Equal profiles on the entire
open overlap glue with their full classical regularity on the closed cone.
Both endpoint derivative domains are retained explicitly. -/
theorem coneCharts_contDiffOn_glue
    {L VC V0 : ℝ} (hVC : VC < 0)
    {k : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ k f (Ico L 0)) (hg : ContDiffOn ℝ k g (Icc VC V0))
    (hmatch : EqOn g f (Ico VC 0)) :
    let F := fun V => if V < 0 then f V else g V
    ContDiffOn ℝ k F (Icc L V0) ∧
      EqOn F f (Ico L 0) ∧ EqOn F g (Icc VC V0) := by
  intro F
  have hFf : EqOn F f (Ico L 0) := fun x hx => ite_eq_left hx.2
  have hFg : EqOn F g (Icc VC V0) := by
    intro x hx
    dsimp only [F]
    split_ifs with hn
    · exact (hmatch ⟨hx.1,hn⟩).symm
    · rfl
  refine ⟨?_,hFf,hFg⟩
  intro x hx
  by_cases hn : x < 0
  · have hloc : Ico L 0 ∈ 𝓝[Icc L V0] x := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hn)] with y hy hyn
      exact ⟨hy.1,hyn⟩
    exact ((hf x ⟨hx.1,hn⟩).mono_of_mem_nhdsWithin hloc).congr_of_eventuallyEq_of_mem
      (by filter_upwards [hloc] with y hy; exact hFf hy) hx
  · have hVCx : VC < x := hVC.trans_le (le_of_not_gt hn)
    have hloc : Icc VC V0 ∈ 𝓝[Icc L V0] x := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hVCx)] with y hy hyn
      exact ⟨hyn.le,hy.2⟩
    exact ((hg x ⟨hVCx.le,hx.2⟩).mono_of_mem_nhdsWithin hloc).congr_of_eventuallyEq_of_mem
      (by filter_upwards [hloc] with y hy; exact hFg hy) hx

/-- Graph node P:non-collapsing-data-on-uepsilon-definition
(source L2303–2328), analytic chart assembly. The glued radius has positive
within-cone derivative at every point, including both endpoints and V=0.
No equality of derivatives is postulated on the overlap. -/
theorem coneCharts_derivWithin_pos
    {L VC V0 : ℝ} (hLVC : L < VC) (hVC : VC < 0) (hV0 : 0 < V0)
    {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ico L 0)) (hg : ContDiffOn ℝ 1 g (Icc VC V0))
    (hmatch : EqOn g f (Ico VC 0))
    (hfpos : ∀ x ∈ Ico L 0, 0 < derivWithin f (Ico L 0) x)
    (hgpos : ∀ x ∈ Icc VC V0, 0 < derivWithin g (Icc VC V0) x) :
    let F := fun V => if V < 0 then f V else g V
    ∀ x ∈ Icc L V0, 0 < derivWithin F (Icc L V0) x := by
  intro F x hx
  obtain ⟨_,hFf,hFg⟩ := coneCharts_contDiffOn_glue hVC hf hg hmatch
  have hunique := uniqueDiffOn_Icc ((hLVC.trans hVC).trans hV0) x hx
  by_cases hn : x < 0
  · have hloc : Ico L 0 ∈ 𝓝[Icc L V0] x := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hn)] with y hy hyn
      exact ⟨hy.1,hyn⟩
    have hd := ((hf.differentiableOn (by norm_num) x ⟨hx.1,hn⟩).hasDerivWithinAt.mono_of_mem_nhdsWithin hloc).congr_of_eventuallyEq_of_mem
        (by filter_upwards [hloc] with y hy; exact hFf hy) hx
    rw [hd.derivWithin hunique]
    exact hfpos x ⟨hx.1,hn⟩
  · have hVCx : VC < x := hVC.trans_le (le_of_not_gt hn)
    have hloc : Icc VC V0 ∈ 𝓝[Icc L V0] x := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hVCx)] with y hy hyn
      exact ⟨hyn.le,hy.2⟩
    have hd := ((hg.differentiableOn (by norm_num) x ⟨hVCx.le,hx.2⟩).hasDerivWithinAt.mono_of_mem_nhdsWithin hloc).congr_of_eventuallyEq_of_mem
        (by filter_upwards [hloc] with y hy; exact hFg hy) hx
    rw [hd.derivWithin hunique]
    exact hgpos x ⟨hVCx.le,hx.2⟩

end CriticalCollapse.EpsChainA
