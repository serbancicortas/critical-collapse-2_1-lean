module

public import CriticalCollapse.Proofs.Bnc04e.Carrier

@[expose] public section

namespace CriticalCollapse.Bnc04e

open Set Filter Topology MeasureTheory Bnc04b Bnc04c Bnc04d

/-- Zero extension from the closed quadrant, used only to express joint
Borel measurability of characteristic integrands;. -/
noncomputable def closedZero (uEdge η : ℝ) (F : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := by
  classical
  exact (bncQuadrant uEdge η).piecewise F (fun _ => 0)

/-- Graph node BNC09-04, : continuous
closed-domain fields have a Borel zero extension to the plane. -/
theorem bnc0904_closedZero_measurable {uEdge η : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (bncQuadrant uEdge η)) : Measurable (closedZero uEdge η F) := by
  classical
  exact hF.measurable_piecewise continuousOn_const (measurableSet_Icc.prod measurableSet_Icc)

/-- Graph node BNC09-04, : closed zero
extension leaves all points of the source quadrant unchanged. -/
@[simp] theorem bnc0904_closedZero_mem {uEdge η : ℝ} {F : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hp : p ∈ bncQuadrant uEdge η) : closedZero uEdge η F p = F p := by
  classical
  exact piecewise_eq_of_mem _ _ _ hp

/-- Graph node BNC09-04, : the full
characteristic parametrization is jointly Borel in its base point and time. -/
theorem bnc0904_characteristicPoint_measurable (uEdge η : ℝ) (vertical : Bool) :
    Measurable (fun z : bncPuncturedQuadrant uEdge η × ℝ =>
      characteristicPoint uEdge vertical z.1 z.2) := by
  cases vertical <;> dsimp [characteristicPoint] <;> fun_prop

/-- Graph node BNC09-04, : the total
characteristic map into D is jointly Borel, including the default branch
outside its integration segment. -/
theorem bnc0904_characteristicMap_measurable (uEdge η : ℝ) (vertical : Bool) :
    Measurable (fun z : bncPuncturedQuadrant uEdge η × ℝ =>
      characteristicMap uEdge η vertical z.1 z.2) := by
  classical
  apply (MeasurableEmbedding.subtype_coe (bnc0904_punctured_measurable uEdge η)).measurable_comp_iff.mp
  have hc := bnc0904_characteristicPoint_measurable uEdge η vertical
  have hs := hc (bnc0904_punctured_measurable uEdge η)
  have hm : Measurable (fun z : bncPuncturedQuadrant uEdge η × ℝ =>
      if characteristicPoint uEdge vertical z.1 z.2 ∈ bncPuncturedQuadrant uEdge η
      then characteristicPoint uEdge vertical z.1 z.2 else z.1.val) :=
    hc.piecewise hs (measurable_subtype_coe.comp measurable_fst)
  convert hm using 1
  funext z
  simp only [Function.comp_def,characteristicMap]
  split <;> simp_all


/-- The characteristic kernel with closed-domain coefficients extended by
zero,. It agrees with the original kernel on every
integration segment; its sole purpose is a total Borel expression. -/
noncomputable def measurableKernel (uEdge η : ℝ) (r : ℝ × ℝ → ℝ)
    (vertical : Bool) (p : ℝ × ℝ) (q lambda t : ℝ) : ℝ :=
  ((lambda*(closedZero uEdge η (crossSlope uEdge η r vertical)
      (characteristicPoint uEdge vertical p t))/2)*
    (closedZero uEdge η r (characteristicPoint uEdge vertical p t))^(q/2-1))/
      (closedZero uEdge η r p)^(q/2)

/-- Graph node BNC09-04, : the normalized
weighted kernel is jointly Borel under closed-quadrant C3 radius regularity. -/
theorem bnc0904_measurableKernel_measurable {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (q lambda : ℝ) :
    Measurable (fun z : bncPuncturedQuadrant uEdge η × ℝ =>
      measurableKernel uEdge η r vertical z.1 q lambda z.2) := by
  have hD := (bnc0904_closed_calculus uEdge hη).1
  have hr := bnc0904_closedZero_measurable g.regular.continuousOn
  have hs : ContinuousOn (crossSlope uEdge η r vertical) (bncQuadrant uEdge η) := by
    cases vertical
    · exact (DoubleNull.contDiffOn_partialV (n := 2) g.regular hD).continuousOn
    · exact (DoubleNull.contDiffOn_partialU (n := 2) g.regular hD).continuousOn.neg
  have hc := bnc0904_characteristicPoint_measurable uEdge η vertical
  exact (((measurable_const.mul ((bnc0904_closedZero_measurable hs).comp hc)).div_const 2).mul
    ((hr.comp hc).pow_const _)).div
    ((hr.comp (measurable_subtype_coe.comp measurable_fst)).pow_const _)

/-- Graph node BNC09-04, : the total
Borel kernel agrees with the ordinary source kernel on the closed segment. -/
theorem bnc0904_measurableKernel_eq {uEdge η : ℝ} {r : ℝ × ℝ → ℝ}
    (vertical : Bool) (p : bncPuncturedQuadrant uEdge η) (q lambda : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 (characteristicLength uEdge vertical p)) :
    measurableKernel uEdge η r vertical p q lambda t =
      characteristicKernel uEdge η r vertical p q lambda t := by
  have hm := bnc0904_characteristicPoint_mem vertical p.property.1 ht
  simp only [measurableKernel,bnc0904_closedZero_mem hm,
    bnc0904_closedZero_mem p.property.1,characteristicKernel]
  cases vertical <;> rfl

end CriticalCollapse.Bnc04e
