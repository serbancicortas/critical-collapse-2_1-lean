module

public import CriticalCollapse.Proofs.Axc2b167.OriginalSystem
public import CriticalCollapse.Proofs.Axc2b167.Localization

@[expose] public section

namespace CriticalCollapse.Axc2b167

open Set AxcLip AxcEU AxcK3Verified Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.781–806), local
original-data assembly: choose the radius cutoff before eta, reconstruct
the original scalar, and identify all actual second jets with the unique
bounded characteristic integral triple, including both axes. All forcing
fields come from the original first jets and edge data. The norm-only
perturbation coefficient for an arbitrary corner slope is a separate claim. -/
theorem gtCtAxc2b_original_data_local_system
    {uEdge H a : ℝ} (hH : 0 < H) (ha : 0 < a)
    {r : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 3 r (bncQuadrant uEdge H))
    (hr0 : r (uEdge,uEdge)=0)
    (hrU : partialU (bncQuadrant uEdge H) r (uEdge,uEdge) = -a)
    (hrV : partialV (bncQuadrant uEdge H) r (uEdge,uEdge) = a) :
    let N := Inv.fieldCkNorm 3 (bncQuadrant uEdge H) r
    let δ := min H (axc2bEta2 a (2*N))
    0 < δ ∧ δ ≤ H ∧ ∀ (η : ℝ) (hη : 0 < η), η ≤ δ →
      ∃ g : CornerGeometry uEdge η r (a*(1-2*N*η/a)) (a*(1+2*N*η/a)),
        ‖(geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num)).comp
          (geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num))‖ ≤
          Ready141.gtCtAxc2bFlatFactor*(1+(104*N/a)*η) ∧
        ∀ (e : Edges) (ηe E₀ PiBound G Λ corner : ℝ),
        HasEdgeData e ηe a a E₀ → η ≤ ηe →
        ∀ (U : Input η), InBall PiBound G U → (E₀+G)*η ≤ (1/50)*a →
        ∀ (Q : Field η), IsIFSystem e ηe Λ U Q →
        a*e.q₂ 0=a*e.p₁ 0 →
        ContDiffOn ℝ 1 e.p₁ (Icc 0 η) → ContDiffOn ℝ 1 e.q₂ (Icc 0 η) →
        let φ := fun p => AxcEU2.scalarPrimitive (cornerExtension U.p (e.p₁ 0))
          (cornerExtension Q (e.q₂ 0)) corner (axc2bFromNull uEdge p)
        ContDiffOn ℝ 2 φ (bncPuncturedQuadrant uEdge η) →
        (∀ p ∈ bncPuncturedQuadrant uEdge η,
          2*r p*partialU (bncPuncturedQuadrant uEdge η)
            (partialV (bncPuncturedQuadrant uEdge η) φ) p +
          partialU (bncPuncturedQuadrant uEdge η) r p*partialV (bncPuncturedQuadrant uEdge η) φ p +
          partialV (bncPuncturedQuadrant uEdge η) r p*partialU (bncPuncturedQuadrant uEdge η) φ p = 0) →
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
            Continuous (fun p => Y.1 p) → Continuous (fun p => Y.2.1 p) →
            (∀ p : bncPuncturedQuadrant uEdge η,
              Y.1 p = axc2bKernelIntegral uEdge η r true 3 1 Y.2.1 p +
                edgeWeight uEdge r true 3 p*axc2bEdgeTrace true M0 p + axc2bSourceIntegral uEdge r true 3 L2 p) →
            (∀ p : bncPuncturedQuadrant uEdge η,
              Y.2.1 p = axc2bKernelIntegral uEdge η r false 1 3 Y.1 p +
                edgeWeight uEdge r false 1 p*eQ p - axc2bSourceIntegral uEdge r false 1 L2 p) →
            (∀ p : bncPuncturedQuadrant uEdge η,
              Y.2.2 p = axc2bKernelIntegral uEdge η r true 1 3 Y.1 p +
                edgeWeight uEdge r true 1 p*eP p + axc2bSourceIntegral uEdge r true 1 L1 p) →
            Y = (M0,Q1,P1) := by
  obtain ⟨hδ,hδH,hgeom⟩ := gtCtAxc2b_assembly_geometry hH ha hr hr0 hrU hrV
  refine ⟨hδ,hδH,?_⟩
  intro η hη hηδ
  obtain ⟨g,hm,hM,hsmall,hU0,hV0,hnorm⟩ := hgeom η hη hηδ
  refine ⟨g,hnorm,?_⟩
  intro e ηe E₀ PiBound G Λ corner he hηe U hU hgeo Q hIF hc hP hQ φ hφ hWave
  obtain ⟨hφc,hPid,hQid⟩ := gtCtAxc2b_original_scalar_first (uEdge := uEdge) (corner := corner)
    he hη hηe U hU hgeo Q hIF hc
  obtain ⟨M0,Q1,P1,eQ,eP,L1,L2,hcM,hcQ,hcP,hMval,hQval,hPval,hL1val,hL2val,
      heQval,hePval,_,_,_,hMi,hQi,hPi,huniq⟩ :=
    gtCtAxc2b_original_data_system_of_inputs he hη hηe U hU hgeo Q hIF hc hP hQ
      g hm hM hsmall hU0 hV0 hφc hφ hPid hQid hWave
  refine ⟨M0,Q1,P1,eQ,eP,L1,L2,hcM,hcQ,hcP,hMval,hQval,hPval,hL1val,hL2val,
    heQval,hePval,hMi,hQi,hPi,?_⟩
  have hsrc := gtCtAxc2b_sources_continuous (bnc0904_punctured_calculus uEdge hη).1
    ((g.regular.of_le (by norm_num)).mono sdiff_subset) hφ
  have hcL1 : Continuous (fun p => L1 p) :=
    (hsrc.1.comp_continuous continuous_subtype_val (fun p => p.property)).congr (fun p => (hL1val p).symm)
  have hcL2 : Continuous (fun p => L2 p) :=
    (hsrc.2.1.comp_continuous continuous_subtype_val (fun p => p.property)).congr (fun p => (hL2val p).symm)
  intro Y hyM hyQ hyMi hyQi hyPi
  apply huniq Y
  · have hh := gtCtAxc2b_row_eq_iff hη g true (show (0:ℝ)<3 by norm_num)
      (show (0:ℝ)≤1 by norm_num) 1 Y.1 Y.2.1 (axc2bEdgeTrace true M0) L2 hyQ hcL2
    simp only [one_smul,one_mul] at hh
    exact hh.mpr hyMi
  · have hh := gtCtAxc2b_row_eq_iff hη g false (show (0:ℝ)<1 by norm_num)
      (show (0:ℝ)≤3 by norm_num) (-1) Y.2.1 Y.1 eQ L2 hyM hcL2
    simp only [neg_one_smul,neg_one_mul,← sub_eq_add_neg] at hh
    exact hh.mpr hyQi
  · have hh := gtCtAxc2b_row_eq_iff hη g true (show (0:ℝ)<1 by norm_num)
      (show (0:ℝ)≤3 by norm_num) 1 Y.2.2 Y.1 eP L1 hyM hcL1
    simp only [one_smul,one_mul] at hh
    exact hh.mpr hyPi

end CriticalCollapse.Axc2b167
