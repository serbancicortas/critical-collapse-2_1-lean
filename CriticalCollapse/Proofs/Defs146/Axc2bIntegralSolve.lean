module

public import CriticalCollapse.Proofs.Defs146.Axc2bIntegralRows

@[expose] public section

namespace CriticalCollapse.Defs146

open Set Bnc04b Bnc04c Bnc04d

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.794–806): the
bounded continuous solution satisfies the literal characteristic integral
system, including both axes. This export accepts prescribed bounded
continuous edge profiles and sources; identifying those profiles with the
original scalar edge data remains a separate assembly obligation. -/
theorem gtCtAxc2b_continuous_bounded_integral_system
    {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (hsmall : Ready141.gtCtAxc2bFlatFactor*(M/m)^3 < 1)
    (eM eQ eP L1 L2 : QuadrantFields uEdge η)
    (heM : Continuous (fun p => eM p)) (heQ : Continuous (fun p => eQ p))
    (heP : Continuous (fun p => eP p)) (hL1 : Continuous (fun p => L1 p))
    (hL2 : Continuous (fun p => L2 p)) :
    ∃! Z : QuadrantFields uEdge η × QuadrantFields uEdge η × QuadrantFields uEdge η,
      Continuous (fun p => Z.1 p) ∧ Continuous (fun p => Z.2.1 p) ∧
      Continuous (fun p => Z.2.2 p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η,
        Z.1 p = axc2bKernelIntegral uEdge η r true 3 1 Z.2.1 p +
          edgeWeight uEdge r true 3 p*eM p + axc2bSourceIntegral uEdge r true 3 L2 p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η,
        Z.2.1 p = axc2bKernelIntegral uEdge η r false 1 3 Z.1 p +
          edgeWeight uEdge r false 1 p*eQ p - axc2bSourceIntegral uEdge r false 1 L2 p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η,
        Z.2.2 p = axc2bKernelIntegral uEdge η r true 1 3 Z.1 p +
          edgeWeight uEdge r true 1 p*eP p + axc2bSourceIntegral uEdge r true 1 L1 p) := by
  obtain ⟨Z,hZ,huniq⟩ := gtCtAxc2b_continuous_bounded_system hη g hsmall
    eM eQ eP L1 L2 heM heQ heP hL1 hL2
  rcases hZ with ⟨⟨hM,hQ,hP⟩,hcM,hcQ,hcP⟩
  have hMiff (Y H : QuadrantFields uEdge η) (hH : Continuous (fun p => H p)) :=
    gtCtAxc2b_row_eq_iff hη g true (show (0:ℝ)<3 by norm_num)
      (show (0:ℝ)≤1 by norm_num) 1 Y H eM L2 hH hL2
  have hQiff (Y H : QuadrantFields uEdge η) (hH : Continuous (fun p => H p)) :=
    gtCtAxc2b_row_eq_iff hη g false (show (0:ℝ)<1 by norm_num)
      (show (0:ℝ)≤3 by norm_num) (-1) Y H eQ L2 hH hL2
  have hPiff (Y H : QuadrantFields uEdge η) (hH : Continuous (fun p => H p)) :=
    gtCtAxc2b_row_eq_iff hη g true (show (0:ℝ)<1 by norm_num)
      (show (0:ℝ)≤3 by norm_num) 1 Y H eP L1 hH hL1
  simp only [one_smul,one_mul] at hMiff hPiff
  simp only [neg_one_smul,neg_one_mul,← sub_eq_add_neg] at hQiff
  refine ⟨Z,⟨hcM,hcQ,hcP,(hMiff Z.1 Z.2.1 hcQ).mp hM,
    (hQiff Z.2.1 Z.1 hcM).mp hQ,(hPiff Z.2.2 Z.1 hcM).mp hP⟩,?_⟩
  intro Y hY
  rcases hY with ⟨hyM,hyQ,hyP,heM',heQ',heP'⟩
  exact huniq Y ⟨⟨(hMiff Y.1 Y.2.1 hyQ).mpr heM',
    (hQiff Y.2.1 Y.1 hyM).mpr heQ',(hPiff Y.2.2 Y.1 hyM).mpr heP'⟩,hyM,hyQ,hyP⟩

end CriticalCollapse.Defs146
