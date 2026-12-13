module

public import CriticalCollapse.Proofs.Axc2b167.HalfJets
public import CriticalCollapse.Proofs.Axc2b167.PureU
public import CriticalCollapse.Proofs.Axc2b167.MixedRow

@[expose] public section

namespace CriticalCollapse.Axc2b167

open Set Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.794–806): the actual
second scalar jets, with original bounded mixed/source/edge inputs, satisfy
all three bounded integral rows on the entire punctured quadrant and are
the unique bounded triple. The Q1 and P1 bounds are derived in the proof. -/
theorem gtCtAxc2b_actual_bounded_system_of_inputs
    {uEdge η m M : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (hsmall : Ready141.gtCtAxc2bFlatFactor*(M/m)^3 < 1)
    (hφ : ContDiffOn ℝ 2 φ (bncPuncturedQuadrant uEdge η))
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncPuncturedQuadrant uEdge η)
        (partialV (bncPuncturedQuadrant uEdge η) φ) p +
      partialU (bncPuncturedQuadrant uEdge η) r p*partialV (bncPuncturedQuadrant uEdge η) φ p +
      partialV (bncPuncturedQuadrant uEdge η) r p*partialU (bncPuncturedQuadrant uEdge η) φ p = 0)
    (M0 eQ eP L1 L2 : QuadrantFields uEdge η)
    (hM : Continuous (fun p => M0 p)) (heQ : Continuous (fun p => eQ p))
    (heP : Continuous (fun p => eP p)) (hL1 : Continuous (fun p => L1 p))
    (hL2 : Continuous (fun p => L2 p))
    (hMval : ∀ p : bncPuncturedQuadrant uEdge η,
      M0 p = partialU (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p)
    (hL1val : ∀ p : bncPuncturedQuadrant uEdge η, L1 p = axc2bL1 (bncPuncturedQuadrant uEdge η) r φ p)
    (hL2val : ∀ p : bncPuncturedQuadrant uEdge η, L2 p = axc2bL2 (bncPuncturedQuadrant uEdge η) r φ p)
    (heQval : ∀ p : bncPuncturedQuadrant uEdge η, uEdge < p.val.2 →
      eQ p = partialV (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) (uEdge,p.val.2))
    (hePval : ∀ p : bncPuncturedQuadrant uEdge η, p.val.1 < uEdge →
      eP p = partialU (bncPuncturedQuadrant uEdge η) (partialU (bncPuncturedQuadrant uEdge η) φ) (p.val.1,uEdge)) :
    ∃ Q1 P1 : QuadrantFields uEdge η,
      Continuous (fun p => Q1 p) ∧ Continuous (fun p => P1 p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η,
        Q1 p = partialV (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η,
        P1 p = partialU (bncPuncturedQuadrant uEdge η) (partialU (bncPuncturedQuadrant uEdge η) φ) p) ∧
      (M0 = geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num) Q1 +
        edgeRow hη g true (show (0:ℝ)<3 by norm_num) (axc2bEdgeTrace true M0) +
        sourceRow hη g true (show (0:ℝ)<3 by norm_num) L2) ∧
      (Q1 = geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) M0 +
        edgeRow hη g false (show (0:ℝ)<1 by norm_num) eQ - sourceRow hη g false (show (0:ℝ)<1 by norm_num) L2) ∧
      (P1 = geometricRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) M0 +
        edgeRow hη g true (show (0:ℝ)<1 by norm_num) eP + sourceRow hη g true (show (0:ℝ)<1 by norm_num) L1) ∧
      ∀ Y : QuadrantFields uEdge η × QuadrantFields uEdge η × QuadrantFields uEdge η,
        (Y.1 = geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num) Y.2.1 +
          edgeRow hη g true (show (0:ℝ)<3 by norm_num) (axc2bEdgeTrace true M0) +
          sourceRow hη g true (show (0:ℝ)<3 by norm_num) L2) →
        (Y.2.1 = geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) Y.1 +
          edgeRow hη g false (show (0:ℝ)<1 by norm_num) eQ - sourceRow hη g false (show (0:ℝ)<1 by norm_num) L2) →
        (Y.2.2 = geometricRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) Y.1 +
          edgeRow hη g true (show (0:ℝ)<1 by norm_num) eP + sourceRow hη g true (show (0:ℝ)<1 by norm_num) L1) →
        Y = (M0,Q1,P1) := by
  obtain ⟨Q1,hcQ,hQval,hQrow⟩ := gtCtAxc2b_actual_Q1_of_inputs hη g hφ hWave
    M0 eQ L2 hM heQ hL2 hMval hL2val heQval
  obtain ⟨P1,hcP,hPval,hProw⟩ := gtCtAxc2b_actual_P1_of_inputs hη g hφ hWave
    M0 eP L1 hM heP hL1 hMval hL1val hePval
  have hMrow := gtCtAxc2b_actual_M_row_of_inputs hη g hφ hWave
    M0 Q1 L2 hM hcQ hL2 hMval hQval hL2val
  obtain ⟨Z,_,huniq⟩ := gtCtAxc2b_bounded_extended_system hη g hsmall
    (axc2bEdgeTrace true M0) eQ eP L1 L2
  refine ⟨Q1,P1,hcQ,hcP,hQval,hPval,hMrow,hQrow,hProw,?_⟩
  intro Y hyM hyQ hyP
  exact (huniq Y ⟨hyM,hyQ,hyP⟩).trans (huniq (M0,Q1,P1) ⟨hMrow,hQrow,hProw⟩).symm

end CriticalCollapse.Axc2b167
