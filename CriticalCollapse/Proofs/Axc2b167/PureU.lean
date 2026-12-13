module

public import CriticalCollapse.Proofs.Axc2b167.Rows

@[expose] public section

namespace CriticalCollapse.Axc2b167

open Set MeasureTheory Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.794–806), assembly
step: the E-e row recovers the actual P1 from the bounded mixed jet,
bounded l1 and the prescribed C2 ingoing trace. Continuity extends the
formula to the vertical axis starting at c without a P1 bound as input. -/
theorem gtCtAxc2b_actual_P1_of_inputs
    {uEdge η m M : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (hφ : ContDiffOn ℝ 2 φ (bncPuncturedQuadrant uEdge η))
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncPuncturedQuadrant uEdge η)
        (partialV (bncPuncturedQuadrant uEdge η) φ) p +
      partialU (bncPuncturedQuadrant uEdge η) r p*partialV (bncPuncturedQuadrant uEdge η) φ p +
      partialV (bncPuncturedQuadrant uEdge η) r p*partialU (bncPuncturedQuadrant uEdge η) φ p = 0)
    (M0 eP L1 : QuadrantFields uEdge η)
    (hM : Continuous (fun p => M0 p)) (heP : Continuous (fun p => eP p))
    (hL1 : Continuous (fun p => L1 p))
    (hMval : ∀ p : bncPuncturedQuadrant uEdge η,
      M0 p = partialU (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p)
    (hLval : ∀ p : bncPuncturedQuadrant uEdge η,
      L1 p = axc2bL1 (bncPuncturedQuadrant uEdge η) r φ p)
    (heval : ∀ p : bncPuncturedQuadrant uEdge η, p.val.1 < uEdge →
      eP p = partialU (bncPuncturedQuadrant uEdge η)
        (partialU (bncPuncturedQuadrant uEdge η) φ) (p.val.1,uEdge)) :
    ∃ P1 : QuadrantFields uEdge η, Continuous (fun p => P1 p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η,
        P1 p = partialU (bncPuncturedQuadrant uEdge η)
          (partialU (bncPuncturedQuadrant uEdge η) φ) p) ∧
      P1 = geometricRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) M0 +
        edgeRow hη g true (show (0:ℝ)<1 by norm_num) eP +
        sourceRow hη g true (show (0:ℝ)<1 by norm_num) L1 := by
  let D := bncPuncturedQuadrant uEdge η
  let U := partialU D
  let P1 := geometricRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) M0 +
    edgeRow hη g true (show (0:ℝ)<1 by norm_num) eP +
    sourceRow hη g true (show (0:ℝ)<1 by norm_num) L1
  have hcP : Continuous (fun p => P1 p) :=
    ((gtCtAxc2b_halfRow_continuous hη g true (by norm_num) hM).add
      (gtCtAxc2b_edgeRow_continuous hη g true (by norm_num) heP)).add
      (gtCtAxc2b_sourceRows_continuous hη g hL1).2.2
  have hD := (bnc0904_punctured_calculus uEdge hη).1
  have hr : ContDiffOn ℝ 2 r D := (g.regular.of_le (by norm_num)).mono sdiff_subset
  have hcont := (gtCtAxc2b_sources_continuous hD hr hφ).2.2.2.2
  have heq : EqOn (U (U φ)) (axc2bRepresentative P1) D := by
    apply gtCtAxc2b_eq_of_left_axis hη hcont (gtCtAxc2b_representative_continuous hcP)
    intro p hp hleft
    let z : bncPuncturedQuadrant uEdge η := ⟨p,hp⟩
    have hm : MapsTo (characteristicPoint uEdge true z)
        (Icc 0 (characteristicLength uEdge true z)) D := by
      intro t ht
      refine ⟨bnc0904_characteristicPoint_mem true hp.1 ht,?_⟩
      intro he
      have hh := congrArg Prod.fst he
      change p.1 = uEdge at hh
      linarith
    have hraw := (gtCtAxc2b_vertical_transport hη hr hφ
      (fun p hp => bnc0904_radius_positive g hp) hWave hp hleft).2
    have ht : (r z)^(1/2:ℝ)*U (U φ) z =
        (r (characteristicPoint uEdge true z 0))^(1/2:ℝ)*eP z +
        ∫ t in (0:ℝ)..characteristicLength uEdge true z,
          (r (characteristicPoint uEdge true z t))^((1:ℝ)/2-1)*
            (3*characteristicCoefficient uEdge η true r z t*
              axc2bRepresentative M0 (characteristicPoint uEdge true z t) +
              1*axc2bRepresentative L1 (characteristicPoint uEdge true z t))/2 := by
      rw [heval z hleft]
      rw [show characteristicPoint uEdge true z 0 = (p.1,uEdge) by
        simp [characteristicPoint,z]]
      have hi := bnc0904_characteristicIntegral_reparam uEdge true p
        (fun w => (r w)^(-(1/2):ℝ)*
          (-3*partialU D r w*partialU D (partialV D φ) w+axc2bL1 D r φ w)/2)
      simp only [ite_true] at hi
      change (r p)^(1/2:ℝ)*U (U φ) p = _ at hraw
      rw [← hi] at hraw
      convert hraw using 1
      congr 1
      apply intervalIntegral.integral_congr_Ioo_of_le
        (bnc0904_characteristicLength_nonneg true hp.1)
      intro t ht
      let w : bncPuncturedQuadrant uEdge η := ⟨_,hm (Ioo_subset_Icc_self ht)⟩
      have hs := bnc0904_first_subset (S := D) (D := bncQuadrant uEdge η)
        sdiff_subset hD (g.regular.differentiableOn (by norm_num)) (1,0) w.property
      change partialU D r w = partialU (bncQuadrant uEdge η) r w at hs
      change (r w)^((1:ℝ)/2-1)*
        (3*characteristicCoefficient uEdge η true r z t*axc2bRepresentative M0 w +
          1*axc2bRepresentative L1 w)/2 =
        (r w)^(-(1/2):ℝ)*(-3*partialU D r w*partialU D (partialV D φ) w+axc2bL1 D r φ w)/2
      rw [(gtCtAxc2b_representative M0).1 w,(gtCtAxc2b_representative L1).1 w,hMval w,hLval w]
      rw [hs]
      norm_num [characteristicCoefficient,w,D]
    have hh := gtCtAxc2b_row_of_transport hη g true (by norm_num) (by norm_num)
      1 M0 eP L1 hM hL1 z (U (U φ) z) hm ht
    rw [(gtCtAxc2b_representative P1).1 z]
    change U (U φ) z = P1 z
    simpa [P1] using hh
  refine ⟨P1,hcP,?_,rfl⟩
  intro p
  exact ((gtCtAxc2b_representative P1).1 p).symm.trans (heq p.property).symm

end CriticalCollapse.Axc2b167
