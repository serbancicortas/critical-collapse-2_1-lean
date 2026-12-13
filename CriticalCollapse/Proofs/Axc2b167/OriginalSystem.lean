module

public import CriticalCollapse.Proofs.Axc2b167.Assembly
public import CriticalCollapse.Proofs.Axc2b167.OriginalInput
public import CriticalCollapse.Proofs.Axc2b167.SourceData
public import CriticalCollapse.Proofs.Axc2b167.Coordinates

@[expose] public section

namespace CriticalCollapse.Axc2b167

open Set AxcLip AxcEU AxcK3Verified Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.781–806): from the
original C1 IF solution and its scalar identifications, construct the actual
bounded second jets, original edge/source fields, and the unique bounded
integral triple on the entire punctured quadrant. The geometric cutoff is
an input to this assembly lemma; no second scalar jet bound is assumed. -/
theorem gtCtAxc2b_original_data_system_of_inputs
    {e : Edges} {uEdge η ηe a E₀ PiBound G Λ m M : ℝ}
    (he : HasEdgeData e ηe a a E₀) (hη : 0 < η) (hηe : η ≤ ηe)
    (U : Input η) (hU : InBall PiBound G U)
    (hgeo : (E₀+G)*η ≤ (1/50)*a)
    (Q : Field η) (hIF : IsIFSystem e ηe Λ U Q)
    (hc : a*e.q₂ 0=a*e.p₁ 0)
    (hP : ContDiffOn ℝ 1 e.p₁ (Icc 0 η)) (hQ : ContDiffOn ℝ 1 e.q₂ (Icc 0 η))
    {r φ : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (hm : a/2 ≤ m) (hM : M ≤ 2*a)
    (hsmall : Ready141.gtCtAxc2bFlatFactor*(M/m)^3 < 1)
    (hrU : partialU (bncQuadrant uEdge η) r (uEdge,uEdge) = -a)
    (hrV : partialV (bncQuadrant uEdge η) r (uEdge,uEdge) = a)
    (hφc : ContDiffOn ℝ 1 φ (bncQuadrant uEdge η))
    (hφ : ContDiffOn ℝ 2 φ (bncPuncturedQuadrant uEdge η))
    (hPid : ∀ p : bncPuncturedQuadrant uEdge η,
      partialU (bncPuncturedQuadrant uEdge η) φ p =
        cornerExtension U.p (e.p₁ 0) (axc2bFromNull uEdge p))
    (hQid : ∀ p : bncPuncturedQuadrant uEdge η,
      partialV (bncPuncturedQuadrant uEdge η) φ p =
        cornerExtension Q (e.q₂ 0) (axc2bFromNull uEdge p))
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncPuncturedQuadrant uEdge η)
        (partialV (bncPuncturedQuadrant uEdge η) φ) p +
      partialU (bncPuncturedQuadrant uEdge η) r p*partialV (bncPuncturedQuadrant uEdge η) φ p +
      partialV (bncPuncturedQuadrant uEdge η) r p*partialU (bncPuncturedQuadrant uEdge η) φ p = 0) :
    ∃ M0 Q1 P1 eQ eP L1 L2 : QuadrantFields uEdge η,
      Continuous (fun p => M0 p) ∧ Continuous (fun p => Q1 p) ∧ Continuous (fun p => P1 p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η,
        M0 p = partialU (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η,
        Q1 p = partialV (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η,
        P1 p = partialU (bncPuncturedQuadrant uEdge η) (partialU (bncPuncturedQuadrant uEdge η) φ) p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η, L1 p = axc2bL1 (bncPuncturedQuadrant uEdge η) r φ p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η, L2 p = axc2bL2 (bncPuncturedQuadrant uEdge η) r φ p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η, uEdge < p.val.2 →
        eQ p = partialV (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) (uEdge,p.val.2)) ∧
      (∀ p : bncPuncturedQuadrant uEdge η, p.val.1 < uEdge →
        eP p = partialU (bncPuncturedQuadrant uEdge η) (partialU (bncPuncturedQuadrant uEdge η) φ) (p.val.1,uEdge)) ∧
      (M0 = geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num) Q1 +
        edgeRow hη g true (show (0:ℝ)<3 by norm_num) (axc2bEdgeTrace true M0) +
        sourceRow hη g true (show (0:ℝ)<3 by norm_num) L2) ∧
      (Q1 = geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) M0 +
        edgeRow hη g false (show (0:ℝ)<1 by norm_num) eQ - sourceRow hη g false (show (0:ℝ)<1 by norm_num) L2) ∧
      (P1 = geometricRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) M0 +
        edgeRow hη g true (show (0:ℝ)<1 by norm_num) eP + sourceRow hη g true (show (0:ℝ)<1 by norm_num) L1) ∧
      (∀ p : bncPuncturedQuadrant uEdge η,
        M0 p = axc2bKernelIntegral uEdge η r true 3 1 Q1 p +
          edgeWeight uEdge r true 3 p*axc2bEdgeTrace true M0 p + axc2bSourceIntegral uEdge r true 3 L2 p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η,
        Q1 p = axc2bKernelIntegral uEdge η r false 1 3 M0 p +
          edgeWeight uEdge r false 1 p*eQ p - axc2bSourceIntegral uEdge r false 1 L2 p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η,
        P1 p = axc2bKernelIntegral uEdge η r true 1 3 M0 p +
          edgeWeight uEdge r true 1 p*eP p + axc2bSourceIntegral uEdge r true 1 L1 p) ∧
      ∀ Y : QuadrantFields uEdge η × QuadrantFields uEdge η × QuadrantFields uEdge η,
        (Y.1 = geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num) Y.2.1 +
          edgeRow hη g true (show (0:ℝ)<3 by norm_num) (axc2bEdgeTrace true M0) +
          sourceRow hη g true (show (0:ℝ)<3 by norm_num) L2) →
        (Y.2.1 = geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) Y.1 +
          edgeRow hη g false (show (0:ℝ)<1 by norm_num) eQ - sourceRow hη g false (show (0:ℝ)<1 by norm_num) L2) →
        (Y.2.2 = geometricRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) Y.1 +
          edgeRow hη g true (show (0:ℝ)<1 by norm_num) eP + sourceRow hη g true (show (0:ℝ)<1 by norm_num) L1) →
        Y = (M0,Q1,P1) := by
  obtain ⟨M0,hcM,hMval⟩ := gtCtAxc2b_original_mixed_field he hη hηe U hU hgeo Q hIF hc hP hQ
    g hm hM hrU hrV hφ hPid hQid hWave
  obtain ⟨L1,L2,hcL1,hcL2,hL1val,hL2val⟩ := gtCtAxc2b_punctured_source_fields hη g.regular hφc
  obtain ⟨hp,hq⟩ := gtCtAxc2b_original_first_edge_traces he hη hηe U Q hIF hPid hQid
  obtain ⟨eQ,eP,hceQ,hceP,heQval,hePval⟩ := gtCtAxc2b_actual_tangential_edge_fields hη hφ hP hQ hp hq
  obtain ⟨Q1,P1,hcQ,hcP,hQval,hPval,hMrow,hQrow,hProw,huniq⟩ :=
    gtCtAxc2b_actual_bounded_system_of_inputs hη g hsmall hφ hWave M0 eQ eP L1 L2
      hcM hceQ hceP hcL1 hcL2 hMval hL1val hL2val heQval hePval
  have hmiff := gtCtAxc2b_row_eq_iff hη g true (show (0:ℝ)<3 by norm_num)
    (show (0:ℝ)≤1 by norm_num) 1 M0 Q1 (axc2bEdgeTrace true M0) L2 hcQ hcL2
  have hqiff := gtCtAxc2b_row_eq_iff hη g false (show (0:ℝ)<1 by norm_num)
    (show (0:ℝ)≤3 by norm_num) (-1) Q1 M0 eQ L2 hcM hcL2
  have hpiff := gtCtAxc2b_row_eq_iff hη g true (show (0:ℝ)<1 by norm_num)
    (show (0:ℝ)≤3 by norm_num) 1 P1 M0 eP L1 hcM hcL1
  simp only [one_smul,one_mul] at hmiff hpiff
  simp only [neg_one_smul,neg_one_mul,← sub_eq_add_neg] at hqiff
  exact ⟨M0,Q1,P1,eQ,eP,L1,L2,hcM,hcQ,hcP,hMval,hQval,hPval,hL1val,hL2val,
    heQval,hePval,hMrow,hQrow,hProw,hmiff.mp hMrow,hqiff.mp hQrow,hpiff.mp hProw,huniq⟩

end CriticalCollapse.Axc2b167
