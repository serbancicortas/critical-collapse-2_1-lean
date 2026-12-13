module

public import CriticalCollapse.Proofs.Defs146.All

@[expose] public section

namespace CriticalCollapse.Axc2b167

open Set Filter Topology MeasureTheory Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.794–806): equality
of continuous punctured fields above E1 extends to E1 away from c.
This needs no assigned value or limit at c. -/
theorem gtCtAxc2b_eq_of_above_axis {uEdge η : ℝ} (hη : 0 < η)
    {F G : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (bncPuncturedQuadrant uEdge η))
    (hG : ContinuousOn G (bncPuncturedQuadrant uEdge η))
    (heq : ∀ p ∈ bncPuncturedQuadrant uEdge η, uEdge < p.2 → F p = G p) :
    EqOn F G (bncPuncturedQuadrant uEdge η) := by
  intro p hp
  by_cases ht : uEdge < p.2
  · exact heq p hp ht
  have hy : p.2 = uEdge := le_antisymm (le_of_not_gt ht) hp.1.2.1
  have hx : p.1 < uEdge := by
    by_contra hn
    exact hp.2 (Prod.ext (le_antisymm hp.1.1.2 (le_of_not_gt hn)) hy)
  have hm : MapsTo (fun v => (p.1,v)) (Icc uEdge (uEdge+η))
      (bncPuncturedQuadrant uEdge η) := by
    intro v hv
    refine ⟨⟨hp.1.1,hv⟩,?_⟩
    intro he
    have hh := congrArg Prod.fst he
    change p.1 = uEdge at hh
    linarith
  have hcF := hF.comp (continuous_const.prodMk continuous_id).continuousOn hm
  have hcG := hG.comp (continuous_const.prodMk continuous_id).continuousOn hm
  have he : EqOn (fun v => F (p.1,v)) (fun v => G (p.1,v)) (Ioc uEdge (uEdge+η)) :=
    fun v hv => heq _ (hm (Ioc_subset_Icc_self hv)) hv.1
  have hh := he.of_subset_closure hcF hcG Ioc_subset_Icc_self
    (by rw [closure_Ioc (by linarith : uEdge ≠ uEdge+η)])
    (show uEdge ∈ Icc uEdge (uEdge+η) from ⟨le_rfl,by linarith⟩)
  simpa only [← hy,Prod.eta] using hh

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.794–806): equality
on characteristics left of E2 extends to E2 away from c by continuity. -/
theorem gtCtAxc2b_eq_of_left_axis {uEdge η : ℝ} (hη : 0 < η)
    {F G : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (bncPuncturedQuadrant uEdge η))
    (hG : ContinuousOn G (bncPuncturedQuadrant uEdge η))
    (heq : ∀ p ∈ bncPuncturedQuadrant uEdge η, p.1 < uEdge → F p = G p) :
    EqOn F G (bncPuncturedQuadrant uEdge η) := by
  intro p hp
  by_cases ht : p.1 < uEdge
  · exact heq p hp ht
  have hx : p.1 = uEdge := le_antisymm hp.1.1.2 (le_of_not_gt ht)
  have hy : uEdge < p.2 := by
    by_contra hn
    exact hp.2 (Prod.ext hx (le_antisymm (le_of_not_gt hn) hp.1.2.1))
  have hm : MapsTo (fun u => (u,p.2)) (Icc (uEdge-η) uEdge)
      (bncPuncturedQuadrant uEdge η) := by
    intro u hu
    refine ⟨⟨hu,hp.1.2⟩,?_⟩
    intro he
    have hh := congrArg Prod.snd he
    change p.2 = uEdge at hh
    linarith
  have hcF := hF.comp (continuous_id.prodMk continuous_const).continuousOn hm
  have hcG := hG.comp (continuous_id.prodMk continuous_const).continuousOn hm
  have he : EqOn (fun u => F (u,p.2)) (fun u => G (u,p.2)) (Ico (uEdge-η) uEdge) :=
    fun u hu => heq _ (hm (Ico_subset_Icc_self hu)) hu.2
  have hh := he.of_subset_closure hcF hcG Ico_subset_Icc_self
    (by rw [closure_Ico (by linarith : uEdge-η ≠ uEdge)])
    (show uEdge ∈ Icc (uEdge-η) uEdge from ⟨by linarith,le_rfl⟩)
  simpa only [← hx,Prod.eta] using hh

end CriticalCollapse.Axc2b167
