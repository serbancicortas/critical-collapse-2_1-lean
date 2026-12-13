module

public import CriticalCollapse.Proofs.Bnc04e.ActualAffine

@[expose] public section

namespace CriticalCollapse.Bnc04e

open Set Filter Topology MeasureTheory Bnc04b Bnc04c Bnc04d

/-- The actual closed-C3 third jet in the Borel carrier of,
ordered ((T2,T3),(T1,T0));. -/
noncomputable def actualBorelJet {uEdge η : ℝ} (hη : 0 < η)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ (bncQuadrant uEdge η)) :
    (QuadrantBorel uEdge η × QuadrantBorel uEdge η) ×
      (QuadrantBorel uEdge η × QuadrantBorel uEdge η) :=
  let C := bnc0904_transportJets_continuous (bnc0904_closed_calculus uEdge hη).1 hφ
  ((closedBorelField C.1,closedBorelField C.2.1),
    (closedBorelField C.2.2.1,closedBorelField C.2.2.2))

/-- Graph node BNC09-04, : all four
actual weighted corner terms vanish. Continuity of the third jets follows
from the source closed-C3 hypothesis, with no bounded-jet premise. -/
theorem bnc0904_actual_weighted_corner_limits {uEdge η : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (bncQuadrant uEdge η))
    (hr0 : r (uEdge,uEdge)=0) (hφ : ContDiffOn ℝ 3 φ (bncQuadrant uEdge η)) :
    let T := transportJets (bncQuadrant uEdge η) φ
    Tendsto (fun p => (r p)^(5/2:ℝ)*T.1 p)
      (𝓝[bncQuadrant uEdge η] (uEdge,uEdge)) (𝓝 0) ∧
    Tendsto (fun p => (r p)^(1/2:ℝ)*T.2.1 p)
      (𝓝[bncQuadrant uEdge η] (uEdge,uEdge)) (𝓝 0) ∧
    Tendsto (fun p => (r p)^(3/2:ℝ)*T.2.2.1 p)
      (𝓝[bncQuadrant uEdge η] (uEdge,uEdge)) (𝓝 0) ∧
    Tendsto (fun p => (r p)^(1/2:ℝ)*T.2.2.2 p)
      (𝓝[bncQuadrant uEdge η] (uEdge,uEdge)) (𝓝 0) := by
  obtain ⟨h2,h3,h1,h0⟩ := bnc0904_transportJets_continuous
    (bnc0904_closed_calculus uEdge hη).1 hφ
  exact ⟨bnc0904_weighted_corner_limit hη (by norm_num) hr.continuousOn hr0 h2,
    bnc0904_weighted_corner_limit hη (by norm_num) hr.continuousOn hr0 h3,
    bnc0904_weighted_corner_limit hη (by norm_num) hr.continuousOn hr0 h1,
    bnc0904_weighted_corner_limit hη (by norm_num) hr.continuousOn hr0 h0⟩

/-- Graph node BNC09-04, : the
Borel jet is the actual canonical third jet of the scalar, including all
one-sided edge points of the punctured closed quadrant. -/
theorem bnc0904_actualBorelJet_canonical {uEdge η : ℝ} (hη : 0 < η)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ (bncQuadrant uEdge η))
    (p : bncPuncturedQuadrant uEdge η) :
    let U := partialU (bncQuadrant uEdge η)
    let V := partialV (bncQuadrant uEdge η)
    ((actualBorelJet hη hφ).1.1 p,(actualBorelJet hη hφ).1.2 p,
      (actualBorelJet hη hφ).2.1 p,(actualBorelJet hη hφ).2.2 p) =
      (U (V (V φ)) p,V (V (V φ)) p,U (U (V φ)) p,U (U (U φ)) p) := by
  have he := Bnc04d.bnc0904_actualJet_canonical hη hφ p.property.1
  exact congrArg (fun z => (z,partialV (bncQuadrant uEdge η)
    (partialV (bncQuadrant uEdge η) (partialV (bncQuadrant uEdge η) φ)) p,
    partialU (bncQuadrant uEdge η) (partialU (bncQuadrant uEdge η)
      (partialV (bncQuadrant uEdge η) φ)) p,
    partialU (bncQuadrant uEdge η) (partialU (bncQuadrant uEdge η)
      (partialU (bncQuadrant uEdge η) φ)) p)) he

/-- Graph node BNC09-04, : evaluation
commutes with the horizontal source sign on the pointwise Borel carrier. -/
@[simp] theorem bnc0904_borel_neg_apply {α : Type*} [MeasurableSpace α]
    (f : BorelFields α) (x : α) : (-f) x = -f x := rfl

/-- Graph node BNC09-04: restriction to the
bounded carrier commutes with the horizontal source sign. -/
theorem bnc0904_closedBorelField_neg {uEdge η : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (bncQuadrant uEdge η)) :
    closedBorelField hF.neg = -closedBorelField hF := by
  apply bnc0904_borel_ext
  intro p
  rfl

/-- Graph node BNC09-04, : the actual
bounded third jet of a closed-C3 scalar is a fixed point of the genuine
block-lower-triangular geometric operator, with its actual edge/source forcing.
No quantitative third-jet bound or operator estimate is a premise. -/
theorem bnc0904_actual_borel_fixedPoint {uEdge η m M : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (hφ : ContDiffOn ℝ 3 φ (bncQuadrant uEdge η))
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncQuadrant uEdge η) (partialV (bncQuadrant uEdge η) φ) p +
      partialU (bncQuadrant uEdge η) r p*partialV (bncQuadrant uEdge η) φ p +
      partialV (bncQuadrant uEdge η) r p*partialU (bncQuadrant uEdge η) φ p = 0) :
    actualBorelJet hη hφ = borelCornerOperator hη g (actualBorelJet hη hφ) + actualBorelCornerForcing hη g hφ := by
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
      borelRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num) (closedBorelField c3) p +
      (borelEdgeRow hη g true (show (0:ℝ)<5 by norm_num) (closedBorelEdgeField c2 true) p +
        borelSourceRow hη g true (show (0:ℝ)<5 by norm_num) (closedBorelField s02) p) := by
    apply bnc0904_borel_row_affine_identity hη g true (show (0:ℝ)<5 by norm_num)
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
      borelRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num) (closedBorelField c2) p +
      (borelEdgeRow hη g false (show (0:ℝ)<1 by norm_num) (closedBorelEdgeField c3 false) p -
        borelSourceRow hη g false (show (0:ℝ)<1 by norm_num) (closedBorelField s02) p) := by
    have he := bnc0904_borel_row_affine_identity hη g false (show (0:ℝ)<1 by norm_num)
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
    rw [bnc0904_closedBorelField_neg s02,map_neg] at he
    simpa only [bnc0904_borel_neg_apply,sub_eq_add_neg] using he
  have row1 (p : bncPuncturedQuadrant uEdge η) : T1 p =
      borelRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤3 by norm_num) (closedBorelField c2) p +
      (borelEdgeRow hη g true (show (0:ℝ)<3 by norm_num) (closedBorelEdgeField c1 true) p +
        borelSourceRow hη g true (show (0:ℝ)<3 by norm_num) (closedBorelField s11) p) := by
    apply bnc0904_borel_row_affine_identity hη g true (show (0:ℝ)<3 by norm_num)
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
      borelRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num) (closedBorelField c1) p +
      (borelEdgeRow hη g true (show (0:ℝ)<1 by norm_num) (closedBorelEdgeField c0 true) p +
        borelSourceRow hη g true (show (0:ℝ)<1 by norm_num) (closedBorelField s20) p) := by
    apply bnc0904_borel_row_affine_identity hη g true (show (0:ℝ)<1 by norm_num)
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
    · apply bnc0904_borel_ext
      intro p
      exact row2 p
    · apply bnc0904_borel_ext
      intro p
      exact row3 p
  · apply Prod.ext
    · apply bnc0904_borel_ext
      intro p
      exact row1 p
    · apply bnc0904_borel_ext
      intro p
      exact row0 p


end CriticalCollapse.Bnc04e
