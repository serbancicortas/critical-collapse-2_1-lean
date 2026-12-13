module

public import CriticalCollapse.Proofs.Bnc04e.Rows

@[expose] public section

namespace CriticalCollapse.Bnc04e

open Set Filter Topology MeasureTheory Bnc04b Bnc04c Bnc04d

/-- Pointwise multiplication on bounded Borel functions, for the weighted
edge factors and reciprocal slopes in. -/
noncomputable def borelMultiplier {α : Type*} [MeasurableSpace α]
    (a : α → ℝ) (K : ℝ) (hK : 0 ≤ K) (ha : ∀ x, |a x| ≤ K)
    (hma : Measurable a) : BorelFields α →L[ℝ] BorelFields α :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨boundedMultiplier a K hK ha f.val,hma.mul f.property⟩
      map_add' := by intro f g; apply Subtype.ext; exact map_add _ _ _
      map_smul' := by intro c f; apply Subtype.ext; exact map_smul _ _ _ }
    K (fun f => ((boundedMultiplier a K hK ha).le_opNorm f.val).trans
      (mul_le_mul_of_nonneg_right (bnc0904_boundedMultiplier_norm a K hK ha) (norm_nonneg f)))

/-- Division of a bounded Borel source by the positive cross slope,
. No regularity of a scalar unknown is used. -/
noncomputable def borelDivideSlope {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) (vertical : Bool) :
    QuadrantBorel uEdge η →L[ℝ] QuadrantBorel uEdge η :=
  borelMultiplier (fun p => (crossSlope uEdge η r vertical p)⁻¹)
    (1/m) (one_div_nonneg.mpr g.lower_pos.le) (bnc0904_crossSlope_inv_bound g vertical)
    (((bnc0904_crossSlope_continuous hη g vertical).mono sdiff_subset).domRestrict.measurable.inv)

/-- The ordinary source integral row of, written
by cancelling the positive cross coefficient. -/
noncomputable def borelSourceRow {uEdge η m M q : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) :
    QuadrantBorel uEdge η →L[ℝ] QuadrantBorel uEdge η :=
  (borelRow hη g vertical hq (show (0:ℝ) ≤ 1 by norm_num)).comp (borelDivideSlope hη g vertical)

/-- Graph node BNC09-04, : on every
bounded Borel source the constructed source row is exactly the ordinary
unweighted source integral, including the punctured axes. -/
theorem bnc0904_borelSourceRow_integral {uEdge η m M q : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (f : QuadrantBorel uEdge η)
    (p : bncPuncturedQuadrant uEdge η) :
    borelSourceRow hη g vertical hq f p =
      (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        (r (characteristicPoint uEdge vertical p t))^(q/2-1)*
          f (characteristicMap uEdge η vertical p t)/2)/(r p)^(q/2) := by
  change rowValue r vertical q 1 (borelDivideSlope hη g vertical f) p = _
  rw [rowValue,← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr_Ioo_of_le
    (bnc0904_characteristicLength_nonneg vertical p.property.1)
  intro t ht
  have hm := bnc0904_characteristicPoint_mem vertical p.property.1 (Ioo_subset_Icc_self ht)
  have he := bnc0904_characteristicMap_coe vertical p ht
  have hne := (bnc0904_crossSlope_pos g vertical hm).ne'
  have hc : characteristicCoefficient uEdge η vertical r p t =
      crossSlope uEdge η r vertical (characteristicPoint uEdge vertical p t) := by
    cases vertical <;> rfl
  change characteristicKernel uEdge η r vertical p q 1 t *
    ((crossSlope uEdge η r vertical (characteristicMap uEdge η vertical p t))⁻¹ *
      f (characteristicMap uEdge η vertical p t)) = _
  dsimp only [characteristicKernel]
  rw [hc,he]
  field_simp [hne]

/-- Graph node BNC09-04, : weighted
edge factors are Borel functions on D under the source geometry. -/
theorem bnc0904_edgeWeight_measurable {uEdge η m M q : ℝ} (_hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) (vertical : Bool) :
    Measurable (fun p : bncPuncturedQuadrant uEdge η => edgeWeight uEdge r vertical q p) := by
  have hr := bnc0904_closedZero_measurable g.regular.continuousOn
  have hc : Measurable (fun p : bncPuncturedQuadrant uEdge η =>
      characteristicPoint uEdge vertical p 0) :=
    (bnc0904_characteristicPoint_measurable uEdge η vertical).comp
      (measurable_id.prodMk measurable_const)
  have hh := ((hr.comp hc).pow_const (q/2)).div
    ((hr.comp measurable_subtype_coe).pow_const (q/2))
  convert hh using 1
  funext p
  have hm := bnc0904_characteristicPoint_mem vertical p.property.1
    (show (0:ℝ) ∈ Icc 0 (characteristicLength uEdge vertical p) from
      ⟨le_rfl,bnc0904_characteristicLength_nonneg vertical p.property.1⟩)
  change edgeWeight uEdge r vertical q p =
    (closedZero uEdge η r (characteristicPoint uEdge vertical p 0))^(q/2)/
      (closedZero uEdge η r p)^(q/2)
  simp only [edgeWeight,bnc0904_closedZero_mem hm,bnc0904_closedZero_mem p.property.1]

/-- Weighted prescribed Borel edge profiles,.
The profile supplied on D is constant along its characteristic. -/
noncomputable def borelEdgeRow {uEdge η m M q : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) :
    QuadrantBorel uEdge η →L[ℝ] QuadrantBorel uEdge η :=
  borelMultiplier (fun p => edgeWeight uEdge r vertical q p) 1 (by norm_num)
    (bnc0904_edgeWeight_bound hη g vertical hq) (bnc0904_edgeWeight_measurable hη g vertical)

/-- The four ordinary Borel rows of, ordered
((T2,T3),(T1,T0)) with the maximum product norm,. -/
noncomputable def borelCornerOperator {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) :
    ((QuadrantBorel uEdge η × QuadrantBorel uEdge η) ×
      (QuadrantBorel uEdge η × QuadrantBorel uEdge η)) →L[ℝ]
    ((QuadrantBorel uEdge η × QuadrantBorel uEdge η) ×
      (QuadrantBorel uEdge η × QuadrantBorel uEdge η)) :=
  thirdBlock
    (thirdLoop (borelRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num))
      (borelRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)))
    (borelRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤3 by norm_num))
    (borelRow hη g true (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num))

/-- Ordinary affine forcing from bounded Borel edge profiles and sources,
. Horizontal orientation gives the minus sign. -/
noncomputable def borelCornerForcing {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (e : (QuadrantBorel uEdge η × QuadrantBorel uEdge η) ×
      (QuadrantBorel uEdge η × QuadrantBorel uEdge η))
    (L02 L11 L20 : QuadrantBorel uEdge η) :
    (QuadrantBorel uEdge η × QuadrantBorel uEdge η) ×
      (QuadrantBorel uEdge η × QuadrantBorel uEdge η) :=
  ((borelEdgeRow hη g true (show (0:ℝ)<5 by norm_num) e.1.1 +
      borelSourceRow hη g true (show (0:ℝ)<5 by norm_num) L02,
    borelEdgeRow hη g false (show (0:ℝ)<1 by norm_num) e.1.2 -
      borelSourceRow hη g false (show (0:ℝ)<1 by norm_num) L02),
   (borelEdgeRow hη g true (show (0:ℝ)<3 by norm_num) e.2.1 +
      borelSourceRow hη g true (show (0:ℝ)<3 by norm_num) L11,
    borelEdgeRow hη g true (show (0:ℝ)<1 by norm_num) e.2.2 +
      borelSourceRow hη g true (show (0:ℝ)<1 by norm_num) L20))

end CriticalCollapse.Bnc04e
