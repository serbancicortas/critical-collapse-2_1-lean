module

public import CriticalCollapse.Proofs.BnChainD.SecondRowBridge

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology MeasureTheory Bnc04b Bnc04c Bnc04d Bnc04e Defs146 Axc2b167

/-- Graph node BNC09-06: derive the actual
second-jet affine system from the landed AXC2b transport equations.
The input fields are the actual bounded mixed jet, lower sources
and prescribed edge traces. The pure second jets and their rows
are conclusions. The M-edge value at the corner is unrestricted,
since its positive-power weight vanishes there. No fixed-point
identity or third scalar derivative is an input. -/
theorem bnc0906_actual_second_borel_system {c η m M : ℝ} (hη : 0 < η)
    {r φ : ℝ × ℝ → ℝ} (g : CornerGeometry c η r m M)
    (hφ : ContDiffOn ℝ 2 φ (bncPuncturedQuadrant c η))
    (hWave : ∀ p ∈ bncPuncturedQuadrant c η,
      2*r p*partialU (bncPuncturedQuadrant c η) (partialV (bncPuncturedQuadrant c η) φ) p+
      partialU (bncPuncturedQuadrant c η) r p*partialV (bncPuncturedQuadrant c η) φ p+
      partialV (bncPuncturedQuadrant c η) r p*partialU (bncPuncturedQuadrant c η) φ p=0)
    (M0 eM eQ eP L1 L2 : QuadrantBorel c η)
    (hM : Continuous (fun p => M0 p)) (heQ : Continuous (fun p => eQ p))
    (heP : Continuous (fun p => eP p)) (hL1 : Continuous (fun p => L1 p))
    (hL2 : Continuous (fun p => L2 p))
    (hMval : ∀ p : bncPuncturedQuadrant c η,
      M0 p=partialU (bncPuncturedQuadrant c η) (partialV (bncPuncturedQuadrant c η) φ) p)
    (hL1val : ∀ p : bncPuncturedQuadrant c η, L1 p=axc2bL1 (bncPuncturedQuadrant c η) r φ p)
    (hL2val : ∀ p : bncPuncturedQuadrant c η, L2 p=axc2bL2 (bncPuncturedQuadrant c η) r φ p)
    (heMval : ∀ p : bncPuncturedQuadrant c η,
      ∀ hp : characteristicPoint c true p 0 ∈ bncPuncturedQuadrant c η,
        eM p=M0 ⟨characteristicPoint c true p 0,hp⟩)
    (heQval : ∀ p : bncPuncturedQuadrant c η, c < p.val.2 →
      eQ p=partialV (bncPuncturedQuadrant c η) (partialV (bncPuncturedQuadrant c η) φ) (c,p.val.2))
    (hePval : ∀ p : bncPuncturedQuadrant c η, p.val.1 < c →
      eP p=partialU (bncPuncturedQuadrant c η) (partialU (bncPuncturedQuadrant c η) φ) (p.val.1,c)) :
    ∃ Q1 P1 : QuadrantBorel c η,
      Continuous (fun p => Q1 p) ∧ Continuous (fun p => P1 p) ∧
      (∀ p : bncPuncturedQuadrant c η,
        Q1 p=partialV (bncPuncturedQuadrant c η) (partialV (bncPuncturedQuadrant c η) φ) p) ∧
      (∀ p : bncPuncturedQuadrant c η,
        P1 p=partialU (bncPuncturedQuadrant c η) (partialU (bncPuncturedQuadrant c η) φ) p) ∧
      ((M0,Q1)=bnc0906SecondOperator hη g (M0,Q1)+
        (borelEdgeRow hη g true (show (0:ℝ)<3 by norm_num) eM+
          borelSourceRow hη g true (show (0:ℝ)<3 by norm_num) L2,
         borelEdgeRow hη g false (show (0:ℝ)<1 by norm_num) eQ-
          borelSourceRow hη g false (show (0:ℝ)<1 by norm_num) L2)) ∧
      (P1=borelRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) M0+
        borelEdgeRow hη g true (show (0:ℝ)<1 by norm_num) eP+
        borelSourceRow hη g true (show (0:ℝ)<1 by norm_num) L1) := by
  obtain ⟨Q,hQ,hQval,hQrow⟩ := gtCtAxc2b_actual_Q1_of_inputs hη g hφ hWave
    M0.val eQ.val L2.val hM heQ hL2 hMval hL2val heQval
  obtain ⟨P,hP,hPval,hProw⟩ := gtCtAxc2b_actual_P1_of_inputs hη g hφ hWave
    M0.val eP.val L1.val hM heP hL1 hMval hL1val hePval
  have hMrow := gtCtAxc2b_actual_M_row_of_inputs hη g hφ hWave
    M0.val Q L2.val hM hQ hL2 hMval hQval hL2val
  let Q1 : QuadrantBorel c η := ⟨Q,hQ.measurable⟩
  let P1 : QuadrantBorel c η := ⟨P,hP.measurable⟩
  have hedge (p : bncPuncturedQuadrant c η) :
      borelEdgeRow hη g true (show (0:ℝ)<3 by norm_num) eM p=
        edgeRow hη g true (show (0:ℝ)<3 by norm_num) (axc2bEdgeTrace true M0.val) p := by
    change edgeWeight c r true 3 p*eM p=edgeWeight c r true 3 p*
      axc2bRepresentative M0.val (characteristicPoint c true p 0)
    by_cases he : characteristicPoint c true p 0=(c,c)
    · simp [edgeWeight,he,g.corner,Real.zero_rpow (by norm_num : (3:ℝ)/2 ≠ 0)]
    · have hp : characteristicPoint c true p 0 ∈ bncPuncturedQuadrant c η :=
        ⟨bnc0904_characteristicPoint_mem true p.property.1
          ⟨le_rfl,bnc0904_characteristicLength_nonneg true p.property.1⟩,he⟩
      rw [heMval p hp]
      exact congrArg (fun x => edgeWeight c r true 3 p*x)
        ((gtCtAxc2b_representative M0.val).1 ⟨_,hp⟩).symm
  refine ⟨Q1,P1,hQ,hP,hQval,hPval,?_,?_⟩
  · apply Prod.ext
    · apply bnc0904_borel_ext
      intro p
      change M0 p=borelRow hη g true (show (0:ℝ)<3 by norm_num)
        (show (0:ℝ)≤1 by norm_num) Q1 p+
        (borelEdgeRow hη g true (show (0:ℝ)<3 by norm_num) eM p+
          borelSourceRow hη g true (show (0:ℝ)<3 by norm_num) L2 p)
      rw [bnc0906_borel_geometric_row,bnc0906_borel_geometric_source,hedge]
      simpa only [lp.coeFn_add,Pi.add_apply,add_assoc] using congrArg (fun f => f p) hMrow
    · apply bnc0904_borel_ext
      intro p
      change Q p=borelRow hη g false (show (0:ℝ)<1 by norm_num)
        (show (0:ℝ)≤3 by norm_num) M0 p+
        (borelEdgeRow hη g false (show (0:ℝ)<1 by norm_num) eQ p-
          borelSourceRow hη g false (show (0:ℝ)<1 by norm_num) L2 p)
      rw [bnc0906_borel_geometric_row,bnc0906_borel_geometric_source]
      change Q p=geometricRow hη g false (show (0:ℝ)<1 by norm_num)
        (show (0:ℝ)≤3 by norm_num) M0.val p+
        (edgeRow hη g false (show (0:ℝ)<1 by norm_num) eQ.val p-
          sourceRow hη g false (show (0:ℝ)<1 by norm_num) L2.val p)
      simpa only [lp.coeFn_add,lp.coeFn_sub,Pi.add_apply,Pi.sub_apply,add_sub_assoc] using
        congrArg (fun f => f p) hQrow
  · apply bnc0904_borel_ext
    intro p
    change P p=borelRow hη g true (show (0:ℝ)<1 by norm_num)
      (show (0:ℝ)≤3 by norm_num) M0 p+
      borelEdgeRow hη g true (show (0:ℝ)<1 by norm_num) eP p+
      borelSourceRow hη g true (show (0:ℝ)<1 by norm_num) L1 p
    rw [bnc0906_borel_geometric_row,bnc0906_borel_geometric_source]
    exact congrArg (fun f => f p) hProw

end CriticalCollapse.BnChainD
