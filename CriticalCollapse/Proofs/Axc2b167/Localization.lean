module

public import CriticalCollapse.Proofs.Axc2b167.Axis

@[expose] public section

namespace CriticalCollapse.Axc2b167

open Set Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.761,L.806): one
positive cutoff chosen before eta supplies all geometry inputs used in the
original-data assembly, including the strict two-step contraction. The
quantitative comparison explicitly retains its inverse corner slope. -/
theorem gtCtAxc2b_assembly_geometry {uEdge H a : ℝ} (hH : 0 < H) (ha : 0 < a)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (bncQuadrant uEdge H))
    (hr0 : r (uEdge,uEdge)=0)
    (hU : partialU (bncQuadrant uEdge H) r (uEdge,uEdge) = -a)
    (hV : partialV (bncQuadrant uEdge H) r (uEdge,uEdge) = a) :
    let N := Inv.fieldCkNorm 3 (bncQuadrant uEdge H) r
    let δ := min H (axc2bEta2 a (2*N))
    0 < δ ∧ δ ≤ H ∧ ∀ (η : ℝ) (hη : 0 < η), η ≤ δ →
      ∃ g : CornerGeometry uEdge η r (a*(1-2*N*η/a)) (a*(1+2*N*η/a)),
        a/2 ≤ a*(1-2*N*η/a) ∧ a*(1+2*N*η/a) ≤ 2*a ∧
        Ready141.gtCtAxc2bFlatFactor*((a*(1+2*N*η/a))/(a*(1-2*N*η/a)))^3 < 1 ∧
        partialU (bncQuadrant uEdge η) r (uEdge,uEdge) = -a ∧
        partialV (bncQuadrant uEdge η) r (uEdge,uEdge) = a ∧
        ‖(geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num)).comp
          (geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num))‖ ≤
          Ready141.gtCtAxc2bFlatFactor*(1+(104*N/a)*η) := by
  let N := Inv.fieldCkNorm 3 (bncQuadrant uEdge H) r
  let K := 2*N
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (Inv.fieldCkNorm_nonneg _ _ _)
  obtain ⟨hδ,hδH,hgeom⟩ := gtCtAxc2b_c3Norm_cutoff hH ha hr hr0 hU hV
  refine ⟨hδ,hδH,?_⟩
  intro η hη hηδ
  obtain ⟨g,hnorm,_⟩ := hgeom η hη hηδ
  have hη2 : η ≤ axc2bEta2 a K := hηδ.trans (min_le_right _ _)
  obtain ⟨_,hθ0,hθ,hsmall⟩ := gtCtAxc2b_cutoff ha hK hη.le hη2
  have hθhalf : K*η/a ≤ 1/2 := by linarith
  have hrho : (a*(1+K*η/a))/(a*(1-K*η/a)) = (1+K*η/a)/(1-K*η/a) := by
    field_simp
  have hratiobound := mul_le_mul_of_nonneg_left
    (gtCtAxc2b_ratio_perturbation hθ0 hθhalf) Ready141.gtCtAxc2bFlatFactor_bounds.1.le
  have hcontract : Ready141.gtCtAxc2bFlatFactor*((a*(1+K*η/a))/(a*(1-K*η/a)))^3 < 1 := by
    rw [hrho]
    exact hratiobound.trans_lt (hsmall.trans (by norm_num))
  have hs : bncQuadrant uEdge η ⊆ bncQuadrant uEdge H := by
    have hηH := hηδ.trans (min_le_left H (axc2bEta2 a K))
    intro p hp
    exact ⟨⟨by linarith [hp.1.1],hp.1.2⟩,⟨hp.2.1,by linarith [hp.2.2]⟩⟩
  have hcorner : (uEdge,uEdge) ∈ bncQuadrant uEdge η :=
    ⟨⟨by linarith,le_rfl⟩,⟨le_rfl,by linarith⟩⟩
  have hS := (bnc0904_closed_calculus uEdge hη).1
  have heU := bnc0904_first_subset hs hS (hr.differentiableOn (by norm_num)) (1,0) hcorner
  have heV := bnc0904_first_subset hs hS (hr.differentiableOn (by norm_num)) (0,1) hcorner
  change partialU (bncQuadrant uEdge η) r (uEdge,uEdge) =
    partialU (bncQuadrant uEdge H) r (uEdge,uEdge) at heU
  change partialV (bncQuadrant uEdge η) r (uEdge,uEdge) =
    partialV (bncQuadrant uEdge H) r (uEdge,uEdge) at heV
  refine ⟨g,?_,?_,hcontract,heU.trans hU,heV.trans hV,hnorm⟩
  · have hh := mul_le_mul_of_nonneg_left hθhalf ha.le
    nlinarith
  · have hh := mul_le_mul_of_nonneg_left hθhalf ha.le
    nlinarith

end CriticalCollapse.Axc2b167
