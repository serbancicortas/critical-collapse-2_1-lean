module

public import CriticalCollapse.Proofs.Defs146.Axc2bRowsContinuous
public import CriticalCollapse.Proofs.Defs146.Axc2bUniform
public import CriticalCollapse.Proofs.Bnc04d.ActualAffine

@[expose] public section

namespace CriticalCollapse.Defs146

open Set Bnc04b Bnc04c Bnc04d

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.795–806): division
by the positive cross slope preserves continuity of a bounded source. -/
theorem gtCtAxc2b_divideSlope_continuous {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) (vertical : Bool)
    {f : QuadrantFields uEdge η} (hf : Continuous (fun p => f p)) :
    Continuous (fun p => divideSlope g vertical f p) := by
  have hc := (bnc0904_crossSlope_continuous hη g vertical).comp_continuous
    continuous_subtype_val (fun p : bncPuncturedQuadrant uEdge η => p.property.1)
  have hh := hf.div hc (fun p => (bnc0904_crossSlope_pos g vertical p.property.1).ne')
  apply hh.congr
  intro p
  change f p/crossSlope uEdge η r vertical p = (crossSlope uEdge η r vertical p)⁻¹*f p
  ring

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.795–806): every
positive-power weighted edge term is continuous on the punctured quadrant. -/
theorem gtCtAxc2b_edgeRow_continuous {uEdge η m M q : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) (vertical : Bool)
    (hq : 0 < q) {f : QuadrantFields uEdge η} (hf : Continuous (fun p => f p)) :
    Continuous (fun p => edgeRow hη g vertical hq f p) := by
  have hchar : Continuous (fun p : ℝ × ℝ => characteristicPoint uEdge vertical p 0) := by
    cases vertical <;> unfold characteristicPoint <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have hm : MapsTo (fun p => characteristicPoint uEdge vertical p 0)
      (bncPuncturedQuadrant uEdge η) (bncQuadrant uEdge η) := by
    intro p hp
    exact bnc0904_characteristicPoint_mem vertical hp.1
      ⟨le_rfl,bnc0904_characteristicLength_nonneg vertical hp.1⟩
  have hnum := (g.regular.continuousOn.comp hchar.continuousOn hm).rpow_const
    (fun _ _ => Or.inr (show (0:ℝ)≤q/2 by linarith))
  have hden : ContinuousOn (fun p => (r p)^(q/2)) (bncPuncturedQuadrant uEdge η) :=
    (g.regular.continuousOn.mono (show bncPuncturedQuadrant uEdge η ⊆ bncQuadrant uEdge η from sdiff_subset)).rpow_const
    (fun _ _ => Or.inr (show (0:ℝ)≤q/2 by linarith))
  have hw := hnum.div hden (fun p hp => (Real.rpow_pos_of_pos (bnc0904_radius_positive g hp) _).ne')
  have hw' := hw.comp_continuous continuous_subtype_val
    (fun p : bncPuncturedQuadrant uEdge η => p.property)
  exact hw'.mul hf

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.795–806): the
source l2 row for M and either half-power source row preserve continuity. -/
theorem gtCtAxc2b_sourceRows_continuous {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    {f : QuadrantFields uEdge η} (hf : Continuous (fun p => f p)) :
    Continuous (fun p => sourceRow hη g true (show (0:ℝ)<3 by norm_num) f p) ∧
    Continuous (fun p => sourceRow hη g false (show (0:ℝ)<1 by norm_num) f p) ∧
    Continuous (fun p => sourceRow hη g true (show (0:ℝ)<1 by norm_num) f p) := by
  exact ⟨gtCtAxc2b_MRow_continuous hη g (gtCtAxc2b_divideSlope_continuous hη g true hf),
    gtCtAxc2b_halfRow_continuous hη g false (by norm_num) (gtCtAxc2b_divideSlope_continuous hη g false hf),
    gtCtAxc2b_halfRow_continuous hη g true (by norm_num) (gtCtAxc2b_divideSlope_continuous hη g true hf)⟩

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.806): the unique
bounded coupled solution is continuous off the corner for continuous bounded
forcing. No continuity of an arbitrary bounded competitor is assumed. -/
theorem gtCtAxc2b_continuous_coupled {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (hsmall : Ready141.gtCtAxc2bFlatFactor*(M/m)^3 < 1)
    (bM bQ bP : QuadrantFields uEdge η)
    (hbM : Continuous (fun p => bM p)) (hbQ : Continuous (fun p => bQ p))
    (hbP : Continuous (fun p => bP p)) :
    ∃! Z : QuadrantFields uEdge η × QuadrantFields uEdge η × QuadrantFields uEdge η,
      (Z.1 = geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num) Z.2.1+bM ∧
      Z.2.1 = geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) Z.1+bQ ∧
      Z.2.2 = geometricRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) Z.1+bP) ∧
      Continuous (fun p => Z.1 p) ∧ Continuous (fun p => Z.2.1 p) ∧ Continuous (fun p => Z.2.2 p) := by
  let A := geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num)
  let B := geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num)
  let C := geometricRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num)
  let T := A.comp B
  have hT : ‖T‖ < 1 := (gtCtAxc2b_twoStep_norm hη g).trans_lt hsmall
  obtain ⟨Z,hZ,huniq⟩ := gtCtAxc2b_solve_coupled A B C hT bM bQ bP
  have hpres : ∀ f : QuadrantFields uEdge η, Continuous (fun p => f p) →
      Continuous (fun p => T f p) := by
    intro f hf
    exact gtCtAxc2b_MRow_continuous hη g
      (gtCtAxc2b_halfRow_continuous hη g false (show (0:ℝ)≤3 by norm_num) hf)
  have hforcing : Continuous (fun p => (A bQ+bM) p) :=
    (gtCtAxc2b_MRow_continuous hη g hbQ).add hbM
  have hcont := gtCtAxc2b_inverse_continuous T hT hpres (A bQ+bM) hforcing
  have hid : Z.1-T Z.1=A bQ+bM := by
    have he := hZ.1
    rw [hZ.2.1,map_add] at he
    change Z.1-A (B Z.1)=_ 
    calc
      _ = (A (B Z.1)+A bQ+bM)-A (B Z.1) := congrArg (fun z => z-A (B Z.1)) he
      _ = _ := by abel
  have hu := isUnit_one_sub_of_norm_lt_one hT
  have hr : Ring.inverse (1-T)*(1-T)=1 := Ring.inverse_mul_cancel (1-T) hu
  have hMrep : Z.1=Ring.inverse (1-T) (A bQ+bM) := by
    have he := congrArg (fun L : QuadrantFields uEdge η →L[ℝ] QuadrantFields uEdge η => L Z.1) hr
    change Ring.inverse (1-T) (Z.1-T Z.1)=Z.1 at he
    rw [hid] at he
    exact he.symm
  have hMc : Continuous (fun p => Z.1 p) := by rw [hMrep]; exact hcont
  have hQc : Continuous (fun p => Z.2.1 p) := by
    rw [hZ.2.1]
    exact (gtCtAxc2b_halfRow_continuous hη g false (show (0:ℝ)≤3 by norm_num) hMc).add hbQ
  have hPc : Continuous (fun p => Z.2.2 p) := by
    rw [hZ.2.2]
    exact (gtCtAxc2b_halfRow_continuous hη g true (show (0:ℝ)≤3 by norm_num) hMc).add hbP
  exact ⟨Z,⟨hZ,hMc,hQc,hPc⟩,fun Y hY => huniq Y hY.1⟩

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.794–806): continuous
bounded prescribed edge profiles and first-order sources produce a unique
bounded coupled system, continuous off the corner, with P1 recovered by
the E-e integral row. This is the operator-form system, before identifying
its source edge profiles with the original scalar data. -/
theorem gtCtAxc2b_continuous_bounded_system {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (hsmall : Ready141.gtCtAxc2bFlatFactor*(M/m)^3 < 1)
    (eM eQ eP L1 L2 : QuadrantFields uEdge η)
    (heM : Continuous (fun p => eM p)) (heQ : Continuous (fun p => eQ p))
    (heP : Continuous (fun p => eP p)) (hL1 : Continuous (fun p => L1 p))
    (hL2 : Continuous (fun p => L2 p)) :
    ∃! Z : QuadrantFields uEdge η × QuadrantFields uEdge η × QuadrantFields uEdge η,
      (Z.1 = geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num) Z.2.1 +
        edgeRow hη g true (show (0:ℝ)<3 by norm_num) eM +
        sourceRow hη g true (show (0:ℝ)<3 by norm_num) L2 ∧
      Z.2.1 = geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) Z.1 +
        edgeRow hη g false (show (0:ℝ)<1 by norm_num) eQ -
        sourceRow hη g false (show (0:ℝ)<1 by norm_num) L2 ∧
      Z.2.2 = geometricRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) Z.1 +
        edgeRow hη g true (show (0:ℝ)<1 by norm_num) eP +
        sourceRow hη g true (show (0:ℝ)<1 by norm_num) L1) ∧
      Continuous (fun p => Z.1 p) ∧ Continuous (fun p => Z.2.1 p) ∧ Continuous (fun p => Z.2.2 p) := by
  have hcM := (gtCtAxc2b_edgeRow_continuous hη g true (show (0:ℝ)<3 by norm_num) heM).add
    (gtCtAxc2b_sourceRows_continuous hη g hL2).1
  have hcQ := (gtCtAxc2b_edgeRow_continuous hη g false (show (0:ℝ)<1 by norm_num) heQ).sub
    (gtCtAxc2b_sourceRows_continuous hη g hL2).2.1
  have hcP := (gtCtAxc2b_edgeRow_continuous hη g true (show (0:ℝ)<1 by norm_num) heP).add
    (gtCtAxc2b_sourceRows_continuous hη g hL1).2.2
  convert gtCtAxc2b_continuous_coupled hη g hsmall
    (edgeRow hη g true (show (0:ℝ)<3 by norm_num) eM + sourceRow hη g true (show (0:ℝ)<3 by norm_num) L2)
    (edgeRow hη g false (show (0:ℝ)<1 by norm_num) eQ - sourceRow hη g false (show (0:ℝ)<1 by norm_num) L2)
    (edgeRow hη g true (show (0:ℝ)<1 by norm_num) eP + sourceRow hη g true (show (0:ℝ)<1 by norm_num) L1)
    hcM hcQ hcP using 1; simp only [add_assoc,sub_eq_add_neg]

end CriticalCollapse.Defs146
