module

public import CriticalCollapse.Proofs.Defs146.Axc2bData

@[expose] public section

namespace CriticalCollapse.Defs146

open Set Bnc04b Bnc04c Bnc04d

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.781–786,L.806):
the actual first-order sources belong to the bounded source carrier and
are continuous. Compactness supplies their bounds from r in C2 and phi
in C1 on the original closed quadrant. -/
theorem gtCtAxc2b_firstOrder_source_fields {uEdge η : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (bncQuadrant uEdge η))
    (hφ : ContDiffOn ℝ 1 φ (bncQuadrant uEdge η)) :
    ∃ L1 L2 : QuadrantFields uEdge η,
      Continuous (fun p => L1 p) ∧ Continuous (fun p => L2 p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η, L1 p = axc2bL1 (bncQuadrant uEdge η) r φ p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η, L2 p = axc2bL2 (bncQuadrant uEdge η) r φ p) := by
  obtain ⟨h1,h2⟩ := gtCtAxc2b_firstOrder_sources_continuous (bnc0904_closed_calculus uEdge hη).1 hr hφ
  refine ⟨closedField h1,closedField h2,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · exact h1.comp_continuous continuous_subtype_val (fun p => p.property.1)
  · exact h2.comp_continuous continuous_subtype_val (fun p => p.property.1)

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.781,L.794–806):
the actual C2 scalar edge data give bounded continuous prescribed Q1
and P1 profiles. P1 has the minus sign because partial_u=-partial_x.
No two-dimensional C2 regularity of the new scalar solution is assumed. -/
theorem gtCtAxc2b_tangential_edge_fields {uEdge η : ℝ} (hη : 0 < η)
    {P Q : ℝ → ℝ} (hP : ContDiffOn ℝ 1 P (Icc 0 η))
    (hQ : ContDiffOn ℝ 1 Q (Icc 0 η)) :
    ∃ eQ eP : QuadrantFields uEdge η,
      Continuous (fun p => eQ p) ∧ Continuous (fun p => eP p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η,
        eQ p = derivWithin Q (Icc 0 η) (p.val.2-uEdge)) ∧
      (∀ p : bncPuncturedQuadrant uEdge η,
        eP p = -derivWithin P (Icc 0 η) (uEdge-p.val.1)) := by
  have hPd := (hP.derivWithin (m := 0) (uniqueDiffOn_Icc hη) (by norm_num)).continuousOn
  have hQd := (hQ.derivWithin (m := 0) (uniqueDiffOn_Icc hη) (by norm_num)).continuousOn
  have hmP : MapsTo (fun p : ℝ × ℝ => uEdge-p.1) (bncQuadrant uEdge η) (Icc 0 η) := by
    intro p hp
    exact ⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩
  have hmQ : MapsTo (fun p : ℝ × ℝ => p.2-uEdge) (bncQuadrant uEdge η) (Icc 0 η) := by
    intro p hp
    exact ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have hrawP := (hPd.comp (continuous_const.sub continuous_fst).continuousOn hmP).neg
  have hrawQ := hQd.comp (continuous_snd.sub continuous_const).continuousOn hmQ
  refine ⟨closedField hrawQ,closedField hrawP,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · exact hrawQ.comp_continuous continuous_subtype_val (fun p => p.property.1)
  · exact hrawP.comp_continuous continuous_subtype_val (fun p => p.property.1)

end CriticalCollapse.Defs146
