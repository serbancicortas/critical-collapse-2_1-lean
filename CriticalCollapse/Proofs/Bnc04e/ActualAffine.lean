module

public import CriticalCollapse.Proofs.Bnc04e.ActualRows

@[expose] public section

namespace CriticalCollapse.Bnc04e

open Set Filter Topology MeasureTheory Bnc04b Bnc04c Bnc04d

/-- Graph node BNC09-04: a literal weighted
transport identity implies its row of the constructed affine system.
This is an algebraic assembly helper; the actual transports are proved in Corner. -/
theorem bnc0904_borel_row_affine_identity {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda)
    {Y H L : ℝ × ℝ → ℝ}
    (hY : ContinuousOn Y (bncQuadrant uEdge η))
    (hH : ContinuousOn H (bncQuadrant uEdge η))
    (hL : ContinuousOn L (bncQuadrant uEdge η))
    (p : bncPuncturedQuadrant uEdge η)
    (htransport : (r p)^(q/2)*Y p =
      (r (characteristicPoint uEdge vertical p 0))^(q/2)*Y (characteristicPoint uEdge vertical p 0) +
      ∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        (r (characteristicPoint uEdge vertical p t))^(q/2-1)*
          (lambda*crossSlope uEdge η r vertical (characteristicPoint uEdge vertical p t)*
            H (characteristicPoint uEdge vertical p t)+L (characteristicPoint uEdge vertical p t))/2) :
    Y p = borelRow hη g vertical hq hlambda (closedBorelField hH) p +
      (borelEdgeRow hη g vertical hq (closedBorelEdgeField hY vertical) p +
        borelSourceRow hη g vertical hq (closedBorelField hL) p) := by
  let G := fun z => lambda*crossSlope uEdge η r vertical z*H z
  have hG : ContinuousOn G (bncQuadrant uEdge η) :=
    ((bnc0904_crossSlope_continuous hη g vertical).const_mul lambda).mul hH
  let I := fun F : ℝ × ℝ → ℝ => ∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
    (r (characteristicPoint uEdge vertical p t))^(q/2-1)*F (characteristicPoint uEdge vertical p t)/2
  have hiG := bnc0904_characteristic_rhs_integrable hη g vertical hq hG p
  have hiL := bnc0904_characteristic_rhs_integrable hη g vertical hq hL p
  have heI : (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        (r (characteristicPoint uEdge vertical p t))^(q/2-1)*
          (G (characteristicPoint uEdge vertical p t)+L (characteristicPoint uEdge vertical p t))/2) =
      I G+I L := by
    rw [← intervalIntegral.integral_add hiG hiL]
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  change (r p)^(q/2)*Y p = _ + _ at htransport
  rw [heI] at htransport
  have hrow : borelRow hη g vertical hq hlambda (closedBorelField hH) p = I G/(r p)^(q/2) := by
    rw [bnc0904_borelRow_closed_integral hη g vertical hq hlambda _ (fun _ => rfl) p]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    have he : characteristicCoefficient uEdge η vertical r p t =
        crossSlope uEdge η r vertical (characteristicPoint uEdge vertical p t) := by
      cases vertical <;> rfl
    dsimp only
    rw [he]
    dsimp [G]
    ring
  have hedge : borelEdgeRow hη g vertical hq (closedBorelEdgeField hY vertical) p =
      (r (characteristicPoint uEdge vertical p 0))^(q/2)/(r p)^(q/2)*
        Y (characteristicPoint uEdge vertical p 0) := rfl
  rw [hrow,hedge,bnc0904_borelSourceRow_closed_integral hη g vertical hq hL p]
  have hden : (r p)^(q/2) ≠ 0 := (Real.rpow_pos_of_pos (bnc0904_radius_positive g p.property) _).ne'
  change Y p = I G/(r p)^(q/2)+(_+I L/(r p)^(q/2))
  calc
    Y p = ((r (characteristicPoint uEdge vertical p 0))^(q/2)*
        Y (characteristicPoint uEdge vertical p 0)+I G+I L)/(r p)^(q/2) :=
      (eq_div_iff hden).mpr (by linarith)
    _ = _ := by ring

/-- Actual closed-domain edge jets in the block ordering of. Compactness supplies their boundedness, including the corner. -/
noncomputable def actualBorelEdges {uEdge η : ℝ} (hη : 0 < η)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ (bncQuadrant uEdge η)) :
    (QuadrantBorel uEdge η × QuadrantBorel uEdge η) ×
      (QuadrantBorel uEdge η × QuadrantBorel uEdge η) :=
  let C := bnc0904_transportJets_continuous (bnc0904_closed_calculus uEdge hη).1 hφ
  ((closedBorelEdgeField C.1 true,closedBorelEdgeField C.2.1 false),
    (closedBorelEdgeField C.2.2.1 true,closedBorelEdgeField C.2.2.2 true))

/-- The three bounded actual lower-jet sources,,
restricted from the closed C3 fields to the punctured source carrier. -/
noncomputable def actualBorelSources {uEdge η : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (bncQuadrant uEdge η))
    (hφ : ContDiffOn ℝ 3 φ (bncQuadrant uEdge η)) :
    QuadrantBorel uEdge η × QuadrantBorel uEdge η × QuadrantBorel uEdge η :=
  let C := bnc0904_sources_continuous (bnc0904_closed_calculus uEdge hη).1 hr hφ
  (closedBorelField C.1,closedBorelField C.2.1,closedBorelField C.2.2)

/-- The actual edge/source forcing b of.
Its boundedness follows from the constructed bounded row operators and
qualitative compactness of the actual jets and sources. -/
noncomputable def actualBorelCornerForcing {uEdge η m M : ℝ}
    (hη : 0 < η) {r φ : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (hφ : ContDiffOn ℝ 3 φ (bncQuadrant uEdge η)) :
    (QuadrantBorel uEdge η × QuadrantBorel uEdge η) ×
      (QuadrantBorel uEdge η × QuadrantBorel uEdge η) :=
  let S := actualBorelSources hη g.regular hφ
  borelCornerForcing hη g (actualBorelEdges hη hφ) S.1 S.2.1 S.2.2


end CriticalCollapse.Bnc04e
