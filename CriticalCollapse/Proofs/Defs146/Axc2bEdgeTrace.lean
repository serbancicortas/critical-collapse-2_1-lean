module

public import CriticalCollapse.Proofs.Defs146.Axc2bEdge

@[expose] public section

namespace CriticalCollapse.Defs146

open Set Bnc04b Bnc04c Bnc04d

/-- GT-CENTRE-THEOREM L.794–796: the prescribed trace on the
starting edge, constant along its characteristics. A zero value is assigned
when the edge point is c; every positive-power edge weight kills that value. -/
noncomputable def axc2bEdgeTrace {uEdge η : ℝ} (vertical : Bool)
    (f : QuadrantFields uEdge η) : QuadrantFields uEdge η :=
  ⟨fun p => axc2bRepresentative f (characteristicPoint uEdge vertical p 0),
    (bnc0904_boundedFields_iff _).mpr ⟨‖f‖,fun _p => (gtCtAxc2b_representative f).2 _⟩⟩

/-- Graph node GT-CT-AXC2b (L.794–806): the prescribed trace of a
bounded continuous off-corner field has the exact continuity needed for
the weighted edge row. No corner limit of the unweighted field is required. -/
theorem gtCtAxc2b_edgeTrace_continuous_off_corner
    {uEdge η m M : ℝ} {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (f : QuadrantFields uEdge η) (hf : Continuous (fun p => f p)) :
    ContinuousOn (fun p => axc2bEdgeTrace vertical f p)
      {p : bncPuncturedQuadrant uEdge η | r (characteristicPoint uEdge vertical p 0) ≠ 0} := by
  have hc : Continuous (fun p : bncPuncturedQuadrant uEdge η =>
      characteristicPoint uEdge vertical p 0) := by
    cases vertical <;> unfold characteristicPoint <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have hm : MapsTo (fun p : bncPuncturedQuadrant uEdge η => characteristicPoint uEdge vertical p 0)
      {p : bncPuncturedQuadrant uEdge η | r (characteristicPoint uEdge vertical p 0) ≠ 0}
      (bncPuncturedQuadrant uEdge η) := by
    intro p hp
    refine ⟨bnc0904_characteristicPoint_mem vertical p.property.1
      ⟨le_rfl,bnc0904_characteristicLength_nonneg vertical p.property.1⟩,?_⟩
    intro he
    apply hp
    change characteristicPoint uEdge vertical p 0 = (uEdge,uEdge) at he
    rw [he]
    exact g.corner
  exact (gtCtAxc2b_representative_continuous hf).comp hc.continuousOn hm

/-- Graph node GT-CT-AXC2b (L.794–806): every bounded continuous
actual mixed field supplies a continuous weighted edge term even if its
unweighted edge trace has no limit at the corner. -/
theorem gtCtAxc2b_actual_edge_forcing_continuous
    {uEdge η m M q : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) (vertical : Bool)
    (hq : 0 < q) (f : QuadrantFields uEdge η) (hf : Continuous (fun p => f p)) :
    Continuous (fun p => edgeRow hη g vertical hq (axc2bEdgeTrace vertical f) p) :=
  gtCtAxc2b_edgeRow_continuous_off_corner hη g vertical hq _
    (gtCtAxc2b_edgeTrace_continuous_off_corner g vertical f hf)

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.794–806): the
bounded continuous mixed field from the C1 step supplies its actual E1
trace to the unique bounded system. In particular, continuity of that
unweighted trace across the corner is not an extra premise. -/
theorem gtCtAxc2b_bounded_system_of_actual_edge
    {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (hsmall : Ready141.gtCtAxc2bFlatFactor*(M/m)^3 < 1)
    (M0 eQ eP L1 L2 : QuadrantFields uEdge η)
    (hM0 : Continuous (fun p => M0 p)) (heQ : Continuous (fun p => eQ p))
    (heP : Continuous (fun p => eP p)) (hL1 : Continuous (fun p => L1 p))
    (hL2 : Continuous (fun p => L2 p)) :
    ∃! Z : QuadrantFields uEdge η × QuadrantFields uEdge η × QuadrantFields uEdge η,
      (Z.1 = geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num) Z.2.1 +
        edgeRow hη g true (show (0:ℝ)<3 by norm_num) (axc2bEdgeTrace true M0) +
        sourceRow hη g true (show (0:ℝ)<3 by norm_num) L2 ∧
      Z.2.1 = geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) Z.1 +
        edgeRow hη g false (show (0:ℝ)<1 by norm_num) eQ -
        sourceRow hη g false (show (0:ℝ)<1 by norm_num) L2 ∧
      Z.2.2 = geometricRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) Z.1 +
        edgeRow hη g true (show (0:ℝ)<1 by norm_num) eP +
        sourceRow hη g true (show (0:ℝ)<1 by norm_num) L1) ∧
      Continuous (fun p => Z.1 p) ∧ Continuous (fun p => Z.2.1 p) ∧ Continuous (fun p => Z.2.2 p) := by
  have hcM := (gtCtAxc2b_actual_edge_forcing_continuous hη g true
    (show (0:ℝ)<3 by norm_num) M0 hM0).add (gtCtAxc2b_sourceRows_continuous hη g hL2).1
  have hcQ := (gtCtAxc2b_edgeRow_continuous hη g false (show (0:ℝ)<1 by norm_num) heQ).sub
    (gtCtAxc2b_sourceRows_continuous hη g hL2).2.1
  have hcP := (gtCtAxc2b_edgeRow_continuous hη g true (show (0:ℝ)<1 by norm_num) heP).add
    (gtCtAxc2b_sourceRows_continuous hη g hL1).2.2
  convert gtCtAxc2b_continuous_coupled hη g hsmall
    (edgeRow hη g true (show (0:ℝ)<3 by norm_num) (axc2bEdgeTrace true M0) +
      sourceRow hη g true (show (0:ℝ)<3 by norm_num) L2)
    (edgeRow hη g false (show (0:ℝ)<1 by norm_num) eQ -
      sourceRow hη g false (show (0:ℝ)<1 by norm_num) L2)
    (edgeRow hη g true (show (0:ℝ)<1 by norm_num) eP +
      sourceRow hη g true (show (0:ℝ)<1 by norm_num) L1)
    hcM hcQ hcP using 1
  simp only [add_assoc,sub_eq_add_neg]

end CriticalCollapse.Defs146
