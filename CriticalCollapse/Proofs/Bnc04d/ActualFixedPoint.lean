module

public import CriticalCollapse.Proofs.Bnc04d.ActualAffine

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set Filter Topology MeasureTheory Bnc04b Bnc04c

/-- Graph node BNC09-04: restriction to the
bounded carrier commutes with the horizontal source sign. -/
theorem bnc0904_closedField_neg {uEdge η : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (bncQuadrant uEdge η)) :
    closedField hF.neg = -closedField hF := by
  apply lp.ext
  rfl

/-- Graph node BNC09-04, : the actual
bounded third jet of a closed-C3 scalar is a fixed point of the genuine
block-lower-triangular geometric operator, with its actual edge/source forcing.
No quantitative third-jet bound or operator estimate is a premise. -/
theorem bnc0904_actual_fixedPoint {uEdge η m M : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (hφ : ContDiffOn ℝ 3 φ (bncQuadrant uEdge η))
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncQuadrant uEdge η) (partialV (bncQuadrant uEdge η) φ) p +
      partialU (bncQuadrant uEdge η) r p*partialV (bncQuadrant uEdge η) φ p +
      partialV (bncQuadrant uEdge η) r p*partialU (bncQuadrant uEdge η) φ p = 0) :
    actualJet hη hφ = cornerOperator hη g (actualJet hη hφ) + actualCornerForcing hη g hφ := by
  let D := bncQuadrant uEdge η
  let U := partialU D
  let V := partialV D
  let T2 := (transportJets D φ).1
  let T3 := (transportJets D φ).2.1
  let T1 := (transportJets D φ).2.2.1
  let T0 := (transportJets D φ).2.2.2
  have hD := (bnc0904_closed_calculus uEdge hη).1
  obtain ⟨c2,c3,c1,c0⟩ := bnc0904_transportJets_continuous hD hφ
  obtain ⟨s02,s11,s20⟩ := bnc0904_sources_continuous hD g.regular hφ
  have rows (p : bncPuncturedQuadrant uEdge η) :=
    bnc0904_actual_corner_integrals hη g hφ hWave p.property
  have row2 (p : bncPuncturedQuadrant uEdge η) : T2 p =
      geometricRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num) (closedField c3) p +
      (edgeRow hη g true (show (0:ℝ)<5 by norm_num) (closedEdgeField c2 true) p +
        sourceRow hη g true (show (0:ℝ)<5 by norm_num) (closedField s02) p) := by
    apply bnc0904_row_affine_identity hη g true (show (0:ℝ)<5 by norm_num)
      (show (0:ℝ)≤1 by norm_num) c2 c3 s02 p
    simp only [crossSlope,ite_true,one_mul,show (5/2:ℝ)-1=3/2 by norm_num]
    change (r p)^(5/2:ℝ)*T2 p = (r (characteristicPoint uEdge true p 0))^(5/2:ℝ)*
      T2 (characteristicPoint uEdge true p 0) +
      ∫ t in (0:ℝ)..characteristicLength uEdge true p,
        (fun z => (r z)^(3/2:ℝ)*(-U r z*T3 z+thirdSource02 D r φ z)/2)
          (characteristicPoint uEdge true p t)
    rw [bnc0904_characteristicIntegral_reparam uEdge true p (fun z => (r z)^(3/2:ℝ)*(-U r z*T3 z+thirdSource02 D r φ z)/2)]
    simpa only [characteristicPoint,ite_true,add_zero] using (rows p).1
  have row3 (p : bncPuncturedQuadrant uEdge η) : T3 p =
      geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num) (closedField c2) p +
      (edgeRow hη g false (show (0:ℝ)<1 by norm_num) (closedEdgeField c3 false) p -
        sourceRow hη g false (show (0:ℝ)<1 by norm_num) (closedField s02) p) := by
    have he := bnc0904_row_affine_identity hη g false (show (0:ℝ)<1 by norm_num)
      (show (0:ℝ)≤5 by norm_num) c3 c2 s02.neg p (by
        simp only [crossSlope,Bool.false_eq_true,ite_false,Pi.neg_apply,
          show (1/2:ℝ)-1= -(1/2) by norm_num]
        change (r p)^(1/2:ℝ)*T3 p = (r (characteristicPoint uEdge false p 0))^(1/2:ℝ)*
          T3 (characteristicPoint uEdge false p 0) +
          ∫ t in (0:ℝ)..characteristicLength uEdge false p,
            (fun z => (r z)^(-(1/2):ℝ)*(5*V r z*T2 z-thirdSource02 D r φ z)/2)
              (characteristicPoint uEdge false p t)
        rw [bnc0904_characteristicIntegral_reparam uEdge false p (fun z => (r z)^(-(1/2):ℝ)*(5*V r z*T2 z-thirdSource02 D r φ z)/2)]
        simpa only [characteristicPoint,Bool.false_eq_true,ite_false,sub_zero] using (rows p).2.1)
    rw [bnc0904_closedField_neg s02,map_neg] at he
    simpa only [lp.coeFn_neg,Pi.neg_apply,sub_eq_add_neg] using he
  have row1 (p : bncPuncturedQuadrant uEdge η) : T1 p =
      geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤3 by norm_num) (closedField c2) p +
      (edgeRow hη g true (show (0:ℝ)<3 by norm_num) (closedEdgeField c1 true) p +
        sourceRow hη g true (show (0:ℝ)<3 by norm_num) (closedField s11) p) := by
    apply bnc0904_row_affine_identity hη g true (show (0:ℝ)<3 by norm_num)
      (show (0:ℝ)≤3 by norm_num) c1 c2 s11 p
    simp only [crossSlope,ite_true,show (3/2:ℝ)-1=1/2 by norm_num]
    change (r p)^(3/2:ℝ)*T1 p = (r (characteristicPoint uEdge true p 0))^(3/2:ℝ)*
      T1 (characteristicPoint uEdge true p 0) +
      ∫ t in (0:ℝ)..characteristicLength uEdge true p,
        (fun z => (r z)^(1/2:ℝ)*(3*(-U r z)*T2 z+thirdSource11 D r φ z)/2)
          (characteristicPoint uEdge true p t)
    rw [bnc0904_characteristicIntegral_reparam uEdge true p (fun z => (r z)^(1/2:ℝ)*(3*(-U r z)*T2 z+thirdSource11 D r φ z)/2)]
    simpa only [characteristicPoint,ite_true,add_zero,T1,T2,U,D,mul_neg,neg_mul]
      using (rows p).2.2.1
  have row0 (p : bncPuncturedQuadrant uEdge η) : T0 p =
      geometricRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num) (closedField c1) p +
      (edgeRow hη g true (show (0:ℝ)<1 by norm_num) (closedEdgeField c0 true) p +
        sourceRow hη g true (show (0:ℝ)<1 by norm_num) (closedField s20) p) := by
    apply bnc0904_row_affine_identity hη g true (show (0:ℝ)<1 by norm_num)
      (show (0:ℝ)≤5 by norm_num) c0 c1 s20 p
    simp only [crossSlope,ite_true,show (1/2:ℝ)-1= -(1/2) by norm_num]
    change (r p)^(1/2:ℝ)*T0 p = (r (characteristicPoint uEdge true p 0))^(1/2:ℝ)*
      T0 (characteristicPoint uEdge true p 0) +
      ∫ t in (0:ℝ)..characteristicLength uEdge true p,
        (fun z => (r z)^(-(1/2):ℝ)*(5*(-U r z)*T1 z+thirdSource20 D r φ z)/2)
          (characteristicPoint uEdge true p t)
    rw [bnc0904_characteristicIntegral_reparam uEdge true p (fun z => (r z)^(-(1/2):ℝ)*(5*(-U r z)*T1 z+thirdSource20 D r φ z)/2)]
    simpa only [characteristicPoint,ite_true,add_zero,T0,T1,U,D,mul_neg,neg_mul]
      using (rows p).2.2.2
  apply Prod.ext
  · apply Prod.ext
    · apply lp.ext
      funext p
      exact row2 p
    · apply lp.ext
      funext p
      exact row3 p
  · apply Prod.ext
    · apply lp.ext
      funext p
      exact row1 p
    · apply lp.ext
      funext p
      exact row0 p

end CriticalCollapse.Bnc04d
