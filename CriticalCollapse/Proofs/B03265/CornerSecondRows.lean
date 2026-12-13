module

public import CriticalCollapse.Proofs.B03265.CornerSecondTransport

@[expose] public section
namespace CriticalCollapse.B03265
open Set Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node BNC09-03, order-two source sign:
restriction of an actual closed source preserves its horizontal minus sign. -/
theorem bnc0903_closedField_neg {c η : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (bncQuadrant c η)) :
    closedField hF.neg = -closedField hF := by
  apply lp.ext
  rfl

/-- Graph node BNC09-03, actual AXC2b operator rows:
the actual second scalar derivatives satisfy the two coupled rows and the
triangular P1 row, with their actual edge traces and lower sources.
Boundedness follows from qualitative closed-domain C² regularity. -/
theorem bnc0903_actual_second_rows {Λ c η m M : ℝ} (hη : 0 < η)
    {Ω2 r φ : ℝ × ℝ → ℝ} (g : CornerGeometry c η r m M)
    (hX : IsDoubleNullSolution 2 Λ (bncQuadrant c η) Ω2 r φ) :
    ∃ T Q1 P1 eM eQ eP L1 L2 : QuadrantFields c η,
      (∀ p : bncPuncturedQuadrant c η,
        T p = partialU (bncQuadrant c η) (partialV (bncQuadrant c η) φ) p ∧
        Q1 p = partialV (bncQuadrant c η) (partialV (bncQuadrant c η) φ) p ∧
        P1 p = partialU (bncQuadrant c η) (partialU (bncQuadrant c η) φ) p ∧
        L1 p = axc2bL1 (bncQuadrant c η) r φ p ∧
        L2 p = axc2bL2 (bncQuadrant c η) r φ p ∧
        eM p = partialU (bncQuadrant c η) (partialV (bncQuadrant c η) φ) (p.val.1,c) ∧
        eQ p = partialV (bncQuadrant c η) (partialV (bncQuadrant c η) φ) (c,p.val.2) ∧
        eP p = partialU (bncQuadrant c η) (partialU (bncQuadrant c η) φ) (p.val.1,c)) ∧
      T = geometricRow hη g true (show (0:ℝ)<3 by norm_num)
        (show (0:ℝ)≤1 by norm_num) Q1 +
        (edgeRow hη g true (show (0:ℝ)<3 by norm_num) eM +
          sourceRow hη g true (show (0:ℝ)<3 by norm_num) L2) ∧
      Q1 = geometricRow hη g false (show (0:ℝ)<1 by norm_num)
        (show (0:ℝ)≤3 by norm_num) T +
        (edgeRow hη g false (show (0:ℝ)<1 by norm_num) eQ -
          sourceRow hη g false (show (0:ℝ)<1 by norm_num) L2) ∧
      P1 = geometricRow hη g true (show (0:ℝ)<1 by norm_num)
        (show (0:ℝ)≤3 by norm_num) T +
        (edgeRow hη g true (show (0:ℝ)<1 by norm_num) eP +
          sourceRow hη g true (show (0:ℝ)<1 by norm_num) L1) := by
  let D := bncQuadrant c η
  let U := partialU D
  let V := partialV D
  let T := U (V φ)
  let Q1 := V (V φ)
  let P1 := U (U φ)
  have hr2 : ContDiffOn ℝ 2 r D := g.regular.of_le (by norm_num)
  have hφ : ContDiffOn ℝ 2 φ D := hX.2.2.2.2.1
  obtain ⟨s1,s2,cT,cQ,cP⟩ := gtCtAxc2b_sources_continuous hX.2.1 hr2 hφ
  have rows (p : bncPuncturedQuadrant c η) :=
    bnc0903_actual_second_integrals hη g hX p.property
  have rowM (p : bncPuncturedQuadrant c η) : T p =
      geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num) (closedField cQ) p +
      (edgeRow hη g true (show (0:ℝ)<3 by norm_num) (closedEdgeField cT true) p +
        sourceRow hη g true (show (0:ℝ)<3 by norm_num) (closedField s2) p) := by
    apply bnc0904_row_affine_identity hη g true (show (0:ℝ)<3 by norm_num)
      (show (0:ℝ)≤1 by norm_num) cT cQ s2 p
    simp only [crossSlope,ite_true,one_mul,show (3/2:ℝ)-1=1/2 by norm_num]
    change (r p)^(3/2:ℝ)*T p = (r (characteristicPoint c true p 0))^(3/2:ℝ)*
      T (characteristicPoint c true p 0) +
      ∫ t in (0:ℝ)..characteristicLength c true p,
        (fun z => (r z)^(1/2:ℝ)*(-U r z*Q1 z+axc2bL2 D r φ z)/2)
          (characteristicPoint c true p t)
    rw [bnc0904_characteristicIntegral_reparam c true p (fun z => (r z)^(1/2:ℝ)*(-U r z*Q1 z+axc2bL2 D r φ z)/2)]
    simpa only [characteristicPoint,ite_true,add_zero] using (rows p).1
  have rowQ (p : bncPuncturedQuadrant c η) : Q1 p =
      geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) (closedField cT) p +
      (edgeRow hη g false (show (0:ℝ)<1 by norm_num) (closedEdgeField cQ false) p -
        sourceRow hη g false (show (0:ℝ)<1 by norm_num) (closedField s2) p) := by
    have he := bnc0904_row_affine_identity hη g false (show (0:ℝ)<1 by norm_num)
      (show (0:ℝ)≤3 by norm_num) cQ cT s2.neg p (by
        simp only [crossSlope,Bool.false_eq_true,ite_false,Pi.neg_apply,
          show (1/2:ℝ)-1= -(1/2) by norm_num]
        change (r p)^(1/2:ℝ)*Q1 p = (r (characteristicPoint c false p 0))^(1/2:ℝ)*
          Q1 (characteristicPoint c false p 0) +
          ∫ t in (0:ℝ)..characteristicLength c false p,
            (fun z => (r z)^(-(1/2):ℝ)*(3*V r z*T z-axc2bL2 D r φ z)/2)
              (characteristicPoint c false p t)
        rw [bnc0904_characteristicIntegral_reparam c false p (fun z => (r z)^(-(1/2):ℝ)*(3*V r z*T z-axc2bL2 D r φ z)/2)]
        simpa only [characteristicPoint,Bool.false_eq_true,ite_false,sub_zero] using (rows p).2.1)
    rw [bnc0903_closedField_neg s2,map_neg] at he
    simpa only [lp.coeFn_neg,Pi.neg_apply,sub_eq_add_neg] using he
  have rowP (p : bncPuncturedQuadrant c η) : P1 p =
      geometricRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) (closedField cT) p +
      (edgeRow hη g true (show (0:ℝ)<1 by norm_num) (closedEdgeField cP true) p +
        sourceRow hη g true (show (0:ℝ)<1 by norm_num) (closedField s1) p) := by
    apply bnc0904_row_affine_identity hη g true (show (0:ℝ)<1 by norm_num)
      (show (0:ℝ)≤3 by norm_num) cP cT s1 p
    simp only [crossSlope,ite_true,show (1/2:ℝ)-1= -(1/2) by norm_num]
    change (r p)^(1/2:ℝ)*P1 p = (r (characteristicPoint c true p 0))^(1/2:ℝ)*
      P1 (characteristicPoint c true p 0) +
      ∫ t in (0:ℝ)..characteristicLength c true p,
        (fun z => (r z)^(-(1/2):ℝ)*(3*(-U r z)*T z+axc2bL1 D r φ z)/2)
          (characteristicPoint c true p t)
    rw [bnc0904_characteristicIntegral_reparam c true p (fun z => (r z)^(-(1/2):ℝ)*(3*(-U r z)*T z+axc2bL1 D r φ z)/2)]
    simpa only [characteristicPoint,ite_true,add_zero,P1,T,U,D,mul_neg,neg_mul]
      using (rows p).2.2
  refine ⟨closedField cT,closedField cQ,closedField cP,
    closedEdgeField cT true,closedEdgeField cQ false,closedEdgeField cP true,
    closedField s1,closedField s2,?_,?_,?_,?_⟩
  · intro p
    exact ⟨rfl,rfl,rfl,rfl,rfl,by simp [closedEdgeField,characteristicPoint],
      by simp [closedEdgeField,characteristicPoint],by simp [closedEdgeField,characteristicPoint]⟩
  · apply lp.ext
    funext p
    exact rowM p
  · apply lp.ext
    funext p
    exact rowQ p
  · apply lp.ext
    funext p
    exact rowP p

end CriticalCollapse.B03265
