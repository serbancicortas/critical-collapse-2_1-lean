module

public import CriticalCollapse.Proofs.Axc2b167.Rows

@[expose] public section

namespace CriticalCollapse.Axc2b167

open Set MeasureTheory Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.794–806), assembly
step: after Q1 is bounded, the actual mixed jet obeys the E-c integral row
on every characteristic, including u=u*. The E1 trace is the actual mixed
field and its unweighted corner limit is not a premise. -/
theorem gtCtAxc2b_actual_M_row_of_inputs
    {uEdge η m M : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (hφ : ContDiffOn ℝ 2 φ (bncPuncturedQuadrant uEdge η))
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncPuncturedQuadrant uEdge η)
        (partialV (bncPuncturedQuadrant uEdge η) φ) p +
      partialU (bncPuncturedQuadrant uEdge η) r p*partialV (bncPuncturedQuadrant uEdge η) φ p +
      partialV (bncPuncturedQuadrant uEdge η) r p*partialU (bncPuncturedQuadrant uEdge η) φ p = 0)
    (M0 Q1 L2 : QuadrantFields uEdge η)
    (hM : Continuous (fun p => M0 p)) (hQ : Continuous (fun p => Q1 p))
    (hL2 : Continuous (fun p => L2 p))
    (hMval : ∀ p : bncPuncturedQuadrant uEdge η,
      M0 p = partialU (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p)
    (hQval : ∀ p : bncPuncturedQuadrant uEdge η,
      Q1 p = partialV (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p)
    (hLval : ∀ p : bncPuncturedQuadrant uEdge η,
      L2 p = axc2bL2 (bncPuncturedQuadrant uEdge η) r φ p) :
    M0 = geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num) Q1 +
      edgeRow hη g true (show (0:ℝ)<3 by norm_num) (axc2bEdgeTrace true M0) +
      sourceRow hη g true (show (0:ℝ)<3 by norm_num) L2 := by
  let D := bncPuncturedQuadrant uEdge η
  let U := partialU D
  let V := partialV D
  let R := geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num) Q1 +
    edgeRow hη g true (show (0:ℝ)<3 by norm_num) (axc2bEdgeTrace true M0) +
    sourceRow hη g true (show (0:ℝ)<3 by norm_num) L2
  have hcR : Continuous (fun p => R p) :=
    ((gtCtAxc2b_MRow_continuous hη g hQ).add
      (gtCtAxc2b_actual_edge_forcing_continuous hη g true (by norm_num) M0 hM)).add
      (gtCtAxc2b_sourceRows_continuous hη g hL2).1
  have hD := (bnc0904_punctured_calculus uEdge hη).1
  have hr : ContDiffOn ℝ 2 r D := (g.regular.of_le (by norm_num)).mono sdiff_subset
  have hcont := (gtCtAxc2b_sources_continuous hD hr hφ).2.2.1
  have heq : EqOn (U (V φ)) (axc2bRepresentative R) D := by
    apply gtCtAxc2b_eq_of_left_axis hη hcont (gtCtAxc2b_representative_continuous hcR)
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
    have hstart := hm ⟨le_rfl,bnc0904_characteristicLength_nonneg true hp.1⟩
    let s : bncPuncturedQuadrant uEdge η := ⟨_,hstart⟩
    have hedge : axc2bEdgeTrace true M0 z = U (V φ) (p.1,uEdge) := by
      change axc2bRepresentative M0 s = _
      rw [(gtCtAxc2b_representative M0).1 s,hMval s]
      simp only [s,characteristicPoint,ite_true,add_zero]
      rfl
    have hraw := (gtCtAxc2b_vertical_transport hη hr hφ
      (fun p hp => bnc0904_radius_positive g hp) hWave hp hleft).1
    have ht : (r z)^(3/2:ℝ)*U (V φ) z =
        (r (characteristicPoint uEdge true z 0))^(3/2:ℝ)*axc2bEdgeTrace true M0 z +
        ∫ t in (0:ℝ)..characteristicLength uEdge true z,
          (r (characteristicPoint uEdge true z t))^((3:ℝ)/2-1)*
            (1*characteristicCoefficient uEdge η true r z t*
              axc2bRepresentative Q1 (characteristicPoint uEdge true z t) +
              1*axc2bRepresentative L2 (characteristicPoint uEdge true z t))/2 := by
      rw [hedge]
      rw [show characteristicPoint uEdge true z 0 = (p.1,uEdge) by
        simp [characteristicPoint,z]]
      have hi := bnc0904_characteristicIntegral_reparam uEdge true p
        (fun w => (r w)^((1/2):ℝ)*
          (-partialU D r w*partialV D (partialV D φ) w+axc2bL2 D r φ w)/2)
      simp only [ite_true] at hi
      change (r p)^(3/2:ℝ)*U (V φ) p = _ at hraw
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
      change (r w)^((3:ℝ)/2-1)*
        (1*characteristicCoefficient uEdge η true r z t*axc2bRepresentative Q1 w +
          1*axc2bRepresentative L2 w)/2 =
        (r w)^((1/2):ℝ)*(-partialU D r w*partialV D (partialV D φ) w+axc2bL2 D r φ w)/2
      rw [(gtCtAxc2b_representative Q1).1 w,(gtCtAxc2b_representative L2).1 w,hQval w,hLval w]
      rw [hs]
      norm_num [characteristicCoefficient,w,D]
    have hh := gtCtAxc2b_row_of_transport hη g true (by norm_num) (by norm_num)
      1 Q1 (axc2bEdgeTrace true M0) L2 hQ hL2 z (U (V φ) z) hm ht
    rw [(gtCtAxc2b_representative R).1 z]
    change U (V φ) z = R z
    simpa [R] using hh
  apply lp.ext
  funext p
  exact (hMval p).trans ((heq p.property).trans ((gtCtAxc2b_representative R).1 p))

end CriticalCollapse.Axc2b167
