module

public import CriticalCollapse.Proofs.Axc2b167.Traces

@[expose] public section

namespace CriticalCollapse.Axc2b167

open Set Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.786,L.806): the
closed C1 scalar and C3 radius give the actual punctured l1,l2 as bounded
continuous fields. Restriction preserves the frozen within-domain jets. -/
theorem gtCtAxc2b_punctured_source_fields {uEdge η : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r (bncQuadrant uEdge η))
    (hφ : ContDiffOn ℝ 1 φ (bncQuadrant uEdge η)) :
    ∃ L1 L2 : QuadrantFields uEdge η,
      Continuous (fun p => L1 p) ∧ Continuous (fun p => L2 p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η, L1 p = axc2bL1 (bncPuncturedQuadrant uEdge η) r φ p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η, L2 p = axc2bL2 (bncPuncturedQuadrant uEdge η) r φ p) := by
  obtain ⟨L1,L2,hc1,hc2,hv1,hv2⟩ := gtCtAxc2b_firstOrder_source_fields hη (hr.of_le (by norm_num)) hφ
  have hS := (bnc0904_punctured_calculus uEdge hη).1
  have hD := (bnc0904_closed_calculus uEdge hη).1
  have h1φ := bnc0904_first_subset (S := bncPuncturedQuadrant uEdge η)
    (D := bncQuadrant uEdge η) sdiff_subset hS (hφ.differentiableOn (by norm_num))
  have h2r := bnc0904_second_subset (S := bncPuncturedQuadrant uEdge η)
    (D := bncQuadrant uEdge η) sdiff_subset hS hD (hr.of_le (by norm_num))
  have eU (f : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) :
      partialU D f = Ode4.jetPartial D (1,0) f := rfl
  have eV (f : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) :
      partialV D f = Ode4.jetPartial D (0,1) f := rfl
  refine ⟨L1,L2,hc1,hc2,?_,?_⟩
  · intro p
    rw [hv1 p]
    simp only [axc2bL1,eU,eV,h2r (1,0) (1,0) p.property,h2r (1,0) (0,1) p.property,
      h1φ (0,1) p.property,h1φ (1,0) p.property]
  · intro p
    rw [hv2 p]
    simp only [axc2bL2,eU,eV,h2r (0,1) (1,0) p.property,h2r (0,1) (0,1) p.property,
      h1φ (0,1) p.property,h1φ (1,0) p.property]

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.781,L.794–806):
the original C2 scalar edge data supply bounded continuous eQ,eP with
the actual Q1,P1 values wherever the starting edge point differs from c.
No transverse second-edge trace is added to the data. -/
theorem gtCtAxc2b_actual_tangential_edge_fields {uEdge η : ℝ} (hη : 0 < η)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (bncPuncturedQuadrant uEdge η))
    {P Q : ℝ → ℝ} (hP : ContDiffOn ℝ 1 P (Icc 0 η))
    (hQ : ContDiffOn ℝ 1 Q (Icc 0 η))
    (heP : ∀ t ∈ Ioc 0 η, P t = partialU (bncPuncturedQuadrant uEdge η) φ (uEdge-t,uEdge))
    (heQ : ∀ t ∈ Ioc 0 η, Q t = partialV (bncPuncturedQuadrant uEdge η) φ (uEdge,uEdge+t)) :
    ∃ eQ eP : QuadrantFields uEdge η,
      Continuous (fun p => eQ p) ∧ Continuous (fun p => eP p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η, uEdge < p.val.2 →
        eQ p = partialV (bncPuncturedQuadrant uEdge η)
          (partialV (bncPuncturedQuadrant uEdge η) φ) (uEdge,p.val.2)) ∧
      (∀ p : bncPuncturedQuadrant uEdge η, p.val.1 < uEdge →
        eP p = partialU (bncPuncturedQuadrant uEdge η)
          (partialU (bncPuncturedQuadrant uEdge η) φ) (p.val.1,uEdge)) := by
  obtain ⟨eQ,eP,hcQ,hcP,hvQ,hvP⟩ := gtCtAxc2b_tangential_edge_fields (uEdge := uEdge) hη hP hQ
  refine ⟨eQ,eP,hcQ,hcP,?_,?_⟩
  · intro p ht
    rw [hvQ p]
    have hh := gtCtAxc2b_tangential_Q_trace hη hφ heQ
      (show p.val.2-uEdge ∈ Ioc 0 η from ⟨by linarith,by linarith [p.property.1.2.2]⟩)
    simpa only [add_sub_cancel] using hh
  · intro p ht
    rw [hvP p]
    have hh := gtCtAxc2b_tangential_P_trace hη hφ heP
      (show uEdge-p.val.1 ∈ Ioc 0 η from ⟨by linarith,by linarith [p.property.1.1.1]⟩)
    simpa only [sub_sub_cancel] using hh

end CriticalCollapse.Axc2b167
