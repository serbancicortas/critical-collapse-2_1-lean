module

public import CriticalCollapse.Proofs.Axc2b167.Rows

@[expose] public section

namespace CriticalCollapse.Axc2b167

open Set MeasureTheory Bnc04b Bnc04c Bnc04d Defs146

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.794–806), assembly
step: a bounded continuous mixed jet, bounded l2 and the prescribed C2
outgoing trace determine the actual Q1 on the whole punctured quadrant.
In particular its boundedness on the corner-starting horizontal axis is
derived by continuity, with no Q1 bound among the inputs. -/
theorem gtCtAxc2b_actual_Q1_of_inputs
    {uEdge η m M : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (hφ : ContDiffOn ℝ 2 φ (bncPuncturedQuadrant uEdge η))
    (hWave : ∀ p ∈ bncPuncturedQuadrant uEdge η,
      2*r p*partialU (bncPuncturedQuadrant uEdge η)
        (partialV (bncPuncturedQuadrant uEdge η) φ) p +
      partialU (bncPuncturedQuadrant uEdge η) r p*partialV (bncPuncturedQuadrant uEdge η) φ p +
      partialV (bncPuncturedQuadrant uEdge η) r p*partialU (bncPuncturedQuadrant uEdge η) φ p = 0)
    (M0 eQ L2 : QuadrantFields uEdge η)
    (hM : Continuous (fun p => M0 p)) (heQ : Continuous (fun p => eQ p))
    (hL2 : Continuous (fun p => L2 p))
    (hMval : ∀ p : bncPuncturedQuadrant uEdge η,
      M0 p = partialU (bncPuncturedQuadrant uEdge η) (partialV (bncPuncturedQuadrant uEdge η) φ) p)
    (hLval : ∀ p : bncPuncturedQuadrant uEdge η,
      L2 p = axc2bL2 (bncPuncturedQuadrant uEdge η) r φ p)
    (heval : ∀ p : bncPuncturedQuadrant uEdge η, uEdge < p.val.2 →
      eQ p = partialV (bncPuncturedQuadrant uEdge η)
        (partialV (bncPuncturedQuadrant uEdge η) φ) (uEdge,p.val.2)) :
    ∃ Q1 : QuadrantFields uEdge η, Continuous (fun p => Q1 p) ∧
      (∀ p : bncPuncturedQuadrant uEdge η,
        Q1 p = partialV (bncPuncturedQuadrant uEdge η)
          (partialV (bncPuncturedQuadrant uEdge η) φ) p) ∧
      Q1 = geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) M0 +
        edgeRow hη g false (show (0:ℝ)<1 by norm_num) eQ -
        sourceRow hη g false (show (0:ℝ)<1 by norm_num) L2 := by
  let D := bncPuncturedQuadrant uEdge η
  let V := partialV D
  let Q1 := geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) M0 +
    edgeRow hη g false (show (0:ℝ)<1 by norm_num) eQ -
    sourceRow hη g false (show (0:ℝ)<1 by norm_num) L2
  have hcQ : Continuous (fun p => Q1 p) :=
    ((gtCtAxc2b_halfRow_continuous hη g false (by norm_num) hM).add
      (gtCtAxc2b_edgeRow_continuous hη g false (by norm_num) heQ)).sub
      (gtCtAxc2b_sourceRows_continuous hη g hL2).2.1
  have hD := (bnc0904_punctured_calculus uEdge hη).1
  have hr : ContDiffOn ℝ 2 r D := (g.regular.of_le (by norm_num)).mono sdiff_subset
  have hcont := (gtCtAxc2b_sources_continuous hD hr hφ).2.2.2.1
  have heq : EqOn (V (V φ)) (axc2bRepresentative Q1) D := by
    apply gtCtAxc2b_eq_of_above_axis hη hcont (gtCtAxc2b_representative_continuous hcQ)
    intro p hp htop
    let z : bncPuncturedQuadrant uEdge η := ⟨p,hp⟩
    have hm : MapsTo (characteristicPoint uEdge false z)
        (Icc 0 (characteristicLength uEdge false z)) D := by
      intro t ht
      refine ⟨bnc0904_characteristicPoint_mem false hp.1 ht,?_⟩
      intro he
      have hh := congrArg Prod.snd he
      change p.2 = uEdge at hh
      linarith
    have hraw := gtCtAxc2b_horizontal_transport hη hr hφ
      (fun p hp => bnc0904_radius_positive g hp) hWave hp htop
    have ht : (r z)^(1/2:ℝ)*V (V φ) z =
        (r (characteristicPoint uEdge false z 0))^(1/2:ℝ)*eQ z +
        ∫ t in (0:ℝ)..characteristicLength uEdge false z,
          (r (characteristicPoint uEdge false z t))^((1:ℝ)/2-1)*
            (3*characteristicCoefficient uEdge η false r z t*
              axc2bRepresentative M0 (characteristicPoint uEdge false z t) +
              (-1)*axc2bRepresentative L2 (characteristicPoint uEdge false z t))/2 := by
      rw [heval z htop]
      rw [show characteristicPoint uEdge false z 0 = (uEdge,p.2) by
        simp [characteristicPoint,z]]
      have hi := bnc0904_characteristicIntegral_reparam uEdge false p
        (fun w => (r w)^(-(1/2):ℝ)*
          (3*partialV D r w*partialU D (partialV D φ) w-axc2bL2 D r φ w)/2)
      simp only [Bool.false_eq_true,ite_false] at hi
      dsimp only at hraw
      change (r p)^(1/2:ℝ)*V (V φ) p = _ at hraw
      rw [← hi] at hraw
      convert hraw using 1
      congr 1
      apply intervalIntegral.integral_congr_Ioo_of_le
        (bnc0904_characteristicLength_nonneg false hp.1)
      intro t ht
      let w : bncPuncturedQuadrant uEdge η := ⟨_,hm (Ioo_subset_Icc_self ht)⟩
      have hs := bnc0904_first_subset (S := D) (D := bncQuadrant uEdge η)
        sdiff_subset hD (g.regular.differentiableOn (by norm_num)) (0,1) w.property
      change partialV D r w = partialV (bncQuadrant uEdge η) r w at hs
      change (r w)^((1:ℝ)/2-1)*
        (3*characteristicCoefficient uEdge η false r z t*axc2bRepresentative M0 w +
          (-1)*axc2bRepresentative L2 w)/2 =
        (r w)^(-(1/2):ℝ)*(3*partialV D r w*partialU D (partialV D φ) w-axc2bL2 D r φ w)/2
      rw [(gtCtAxc2b_representative M0).1 w,(gtCtAxc2b_representative L2).1 w,hMval w,hLval w]
      rw [hs]
      norm_num [characteristicCoefficient,w,D,sub_eq_add_neg]
    have hh := gtCtAxc2b_row_of_transport hη g false (by norm_num) (by norm_num)
      (-1) M0 eQ L2 hM hL2 z (V (V φ) z) hm ht
    rw [(gtCtAxc2b_representative Q1).1 z]
    change V (V φ) z = Q1 z
    simpa [Q1,sub_eq_add_neg] using hh
  refine ⟨Q1,hcQ,?_,rfl⟩
  intro p
  exact ((gtCtAxc2b_representative Q1).1 p).symm.trans (heq p.property).symm

end CriticalCollapse.Axc2b167
