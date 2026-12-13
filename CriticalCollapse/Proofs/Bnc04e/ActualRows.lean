module

public import CriticalCollapse.Proofs.Bnc04e.Forcing

@[expose] public section

namespace CriticalCollapse.Bnc04e

open Set Filter Topology MeasureTheory Bnc04b Bnc04c Bnc04d

/-- A continuous closed-domain field gives a bounded Borel pointwise
field on D by compactness, . -/
noncomputable def closedBorelField {uEdge η : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (bncQuadrant uEdge η)) : QuadrantBorel uEdge η :=
  ⟨closedField hF,(hF.mono sdiff_subset).domRestrict.measurable⟩

/-- The actual prescribed edge profile is bounded Borel, including the
finite value at the closed corner; . -/
noncomputable def closedBorelEdgeField {uEdge η : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (bncQuadrant uEdge η)) (vertical : Bool) :
    QuadrantBorel uEdge η := by
  refine ⟨closedEdgeField hF vertical,?_⟩
  change Measurable (fun p : bncPuncturedQuadrant uEdge η => F (characteristicPoint uEdge vertical p 0))
  have hm : Measurable (fun p : bncPuncturedQuadrant uEdge η =>
      closedZero uEdge η F (characteristicPoint uEdge vertical p 0)) :=
    (bnc0904_closedZero_measurable hF).comp
    ((bnc0904_characteristicPoint_measurable uEdge η vertical).comp
      (measurable_id.prodMk measurable_const))
  convert hm using 1
  funext p
  exact (bnc0904_closedZero_mem (F := F) (bnc0904_characteristicPoint_mem vertical p.property.1
    (show (0:ℝ) ∈ Icc 0 (characteristicLength uEdge vertical p) from
      ⟨le_rfl,bnc0904_characteristicLength_nonneg vertical p.property.1⟩))).symm

/-- Graph node BNC09-04, : the ordinary
Borel row on an actual continuous field is the literal manuscript integral. -/
theorem bnc0904_borelRow_closed_integral {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda)
    {F : ℝ × ℝ → ℝ} (f : QuadrantBorel uEdge η)
    (hval : ∀ p : bncPuncturedQuadrant uEdge η, f p = F p)
    (p : bncPuncturedQuadrant uEdge η) :
    borelRow hη g vertical hq hlambda f p =
      (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        (lambda*characteristicCoefficient uEdge η vertical r p t/2)*
        (r (characteristicPoint uEdge vertical p t))^(q/2-1)*
        F (characteristicPoint uEdge vertical p t))/(r p)^(q/2) := by
  rw [show borelRow hη g vertical hq hlambda f p = rowValue r vertical q lambda f p from rfl,
    rowValue,← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr_Ioo_of_le
    (bnc0904_characteristicLength_nonneg vertical p.property.1)
  intro t ht
  have he := (hval (characteristicMap uEdge η vertical p t)).trans
    (congrArg F (bnc0904_characteristicMap_coe vertical p ht))
  change characteristicKernel uEdge η r vertical p q lambda t*f (characteristicMap uEdge η vertical p t) = _
  rw [he]
  dsimp [characteristicKernel]
  ring

/-- Graph node BNC09-04: the constructed source
forcing row equals the literal source L_ij integral on actual closed fields. -/
theorem bnc0904_borelSourceRow_closed_integral {uEdge η m M q : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (bncQuadrant uEdge η))
    (p : bncPuncturedQuadrant uEdge η) :
    borelSourceRow hη g vertical hq (closedBorelField hF) p =
      (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        (r (characteristicPoint uEdge vertical p t))^(q/2-1)*
          F (characteristicPoint uEdge vertical p t)/2)/(r p)^(q/2) := by
  rw [bnc0904_borelSourceRow_integral]
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le
    (bnc0904_characteristicLength_nonneg vertical p.property.1)
  intro t ht
  change (r (characteristicPoint uEdge vertical p t))^(q/2-1)*
    F (characteristicMap uEdge η vertical p t)/2 = _
  rw [bnc0904_characteristicMap_coe vertical p ht]


end CriticalCollapse.Bnc04e
