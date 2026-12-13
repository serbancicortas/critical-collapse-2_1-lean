module

public import CriticalCollapse.Proofs.Bnc04e.Measurability

@[expose] public section

namespace CriticalCollapse.Bnc04e

open Set Filter Topology MeasureTheory Bnc04b Bnc04c Bnc04d

/-- The ordinary normalized characteristic integral,,
with bounded Borel pointwise input as required by. -/
noncomputable def rowValue {uEdge η : ℝ} (r : ℝ × ℝ → ℝ)
    (vertical : Bool) (q lambda : ℝ) (f : QuadrantBorel uEdge η)
    (p : bncPuncturedQuadrant uEdge η) : ℝ :=
  ∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
    characteristicKernel uEdge η r vertical p q lambda t *
      f.val (characteristicMap uEdge η vertical p t)

/-- Graph node BNC09-04, : the ordinary
weighted integral exists for every bounded Borel input. -/
theorem bnc0904_row_integrable {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda)
    (f : QuadrantBorel uEdge η) (p : bncPuncturedQuadrant uEdge η) :
    IntervalIntegrable (fun t => characteristicKernel uEdge η r vertical p q lambda t *
      f.val (characteristicMap uEdge η vertical p t)) volume 0
      (characteristicLength uEdge vertical p) := by
  have hm : Measurable (fun t => f.val (characteristicMap uEdge η vertical p t)) :=
    f.property.comp ((bnc0904_characteristicMap_measurable uEdge η vertical).comp
      (measurable_const.prodMk measurable_id))
  have hh := bnc0904_characteristic_row_bound hη g vertical p.property hq hlambda
    (norm_nonneg f) hm.aestronglyMeasurable (fun t _ => bnc0904_borel_eval_bound f _)
  have hi := hh.1.div_const ((r p)^(q/2))
  convert hi using 1
  ext t
  dsimp only [characteristicKernel]
  ring

/-- Graph node BNC09-04, : the ordinary
row value is Borel measurable in its base point, including both axes. -/
theorem bnc0904_row_measurable {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (q lambda : ℝ) (f : QuadrantBorel uEdge η) :
    Measurable (rowValue r vertical q lambda f) := by
  let S : Set (bncPuncturedQuadrant uEdge η × ℝ) :=
    {z | z.2 ∈ Ioc 0 (characteristicLength uEdge vertical z.1)}
  have hlen : Measurable (fun p : bncPuncturedQuadrant uEdge η =>
      characteristicLength uEdge vertical p) := by
    cases vertical <;> dsimp [characteristicLength] <;> fun_prop
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hlen.comp measurable_fst))
  have hm : Measurable (fun z : bncPuncturedQuadrant uEdge η × ℝ =>
      measurableKernel uEdge η r vertical z.1 q lambda z.2 *
      f.val (characteristicMap uEdge η vertical z.1 z.2)) :=
    (bnc0904_measurableKernel_measurable hη g vertical q lambda).mul
    (f.property.comp (bnc0904_characteristicMap_measurable uEdge η vertical))
  have hi := (hm.indicator hS).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ)) |>.measurable
  convert hi using 1
  funext p
  rw [rowValue,intervalIntegral.integral_of_le
    (bnc0904_characteristicLength_nonneg vertical p.property.1)]
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  change (Ioc 0 (characteristicLength uEdge vertical p)).indicator
    (fun t => characteristicKernel uEdge η r vertical p q lambda t *
      f.val (characteristicMap uEdge η vertical p t)) t =
    S.indicator (fun z => measurableKernel uEdge η r vertical z.1 q lambda z.2 *
      f.val (characteristicMap uEdge η vertical z.1 z.2)) (p,t)
  by_cases ht : t ∈ Ioc 0 (characteristicLength uEdge vertical p)
  · have htS : (p,t) ∈ S := ht
    rw [indicator_of_mem ht,indicator_of_mem htS]
    change characteristicKernel uEdge η r vertical p q lambda t *
      f.val (characteristicMap uEdge η vertical p t) =
      measurableKernel uEdge η r vertical p q lambda t *
      f.val (characteristicMap uEdge η vertical p t)
    exact congrArg (fun z : ℝ => z*f.val (characteristicMap uEdge η vertical p t))
      (bnc0904_measurableKernel_eq vertical p q lambda ⟨ht.1.le,ht.2⟩).symm
  · have htS : (p,t) ∉ S := ht
    rw [indicator_of_notMem ht,indicator_of_notMem htS]


/-- Graph node BNC09-04, : the original
power-transport estimate gives the ordinary Borel row bound. -/
theorem bnc0904_rowValue_bound {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda)
    (f : QuadrantBorel uEdge η) (p : bncPuncturedQuadrant uEdge η) :
    |rowValue r vertical q lambda f p| ≤ (lambda*(M/m)/q)*‖f‖ := by
  have hm : Measurable (fun t => f.val (characteristicMap uEdge η vertical p t)) :=
    f.property.comp ((bnc0904_characteristicMap_measurable uEdge η vertical).comp
      (measurable_const.prodMk measurable_id))
  have hh := (bnc0904_characteristic_row_bound hη g vertical p.property hq hlambda
    (norm_nonneg f) hm.aestronglyMeasurable (fun t _ => bnc0904_borel_eval_bound f _)).2
  have he : rowValue r vertical q lambda f p =
    (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
      (lambda*characteristicCoefficient uEdge η vertical r p t/2)*
      (r (characteristicPoint uEdge vertical p t))^(q/2-1)*
      f.val (characteristicMap uEdge η vertical p t))/(r p)^(q/2) := by
    rw [rowValue,← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [characteristicKernel]
    ring
  rw [he]
  exact hh

/-- The linear map of ordinary characteristic integrals on B, before
attaching the norm estimate; . -/
noncomputable def borelRowLinear {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda) :
    QuadrantBorel uEdge η →ₗ[ℝ] QuadrantBorel uEdge η where
  toFun f := ⟨⟨rowValue r vertical q lambda f,
    memℓp_infty ⟨(lambda*(M/m)/q)*‖f‖,by
      rintro _ ⟨p,rfl⟩
      exact bnc0904_rowValue_bound hη g vertical hq hlambda f p⟩⟩,
    bnc0904_row_measurable hη g vertical q lambda f⟩
  map_add' f h := by
    apply Subtype.ext
    apply lp.ext
    funext p
    change rowValue r vertical q lambda (f+h) p =
      rowValue r vertical q lambda f p + rowValue r vertical q lambda h p
    dsimp only [rowValue]
    change (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
      characteristicKernel uEdge η r vertical p q lambda t *
      (f.val (characteristicMap uEdge η vertical p t)+h.val (characteristicMap uEdge η vertical p t))) = _
    simp_rw [mul_add]
    exact intervalIntegral.integral_add
      (bnc0904_row_integrable hη g vertical hq hlambda f p)
      (bnc0904_row_integrable hη g vertical hq hlambda h p)
  map_smul' c f := by
    apply Subtype.ext
    apply lp.ext
    funext p
    change rowValue r vertical q lambda (c • f) p = c*rowValue r vertical q lambda f p
    dsimp only [rowValue]
    change (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
      characteristicKernel uEdge η r vertical p q lambda t *
      (c*f.val (characteristicMap uEdge η vertical p t))) = _
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    ring

/-- The characteristic row as a bounded linear operator on B, defined
by ordinary weighted integrals throughout;,. -/
noncomputable def borelRow {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda) :
    QuadrantBorel uEdge η →L[ℝ] QuadrantBorel uEdge η :=
  (borelRowLinear hη g vertical hq hlambda).mkContinuous (lambda*(M/m)/q) (by
    intro f
    exact lp.norm_le_of_forall_le
      (mul_nonneg (div_nonneg (mul_nonneg hlambda (bnc0904_slope_ratio_nonneg hη g)) hq.le) (norm_nonneg f))
      (fun p => bnc0904_rowValue_bound hη g vertical hq hlambda f p))

/-- Graph node BNC09-04, : the constructed
operator is the ordinary characteristic integral on every allowed input. -/
@[simp] theorem bnc0904_borelRow_apply {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda)
    (f : QuadrantBorel uEdge η) (p : bncPuncturedQuadrant uEdge η) :
    (borelRow hη g vertical hq hlambda f).val p = rowValue r vertical q lambda f p := rfl

/-- Graph node BNC09-04, : the ordinary
Borel row has the source one-step operator norm bound. -/
theorem bnc0904_borelRow_norm {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda) :
    ‖borelRow hη g vertical hq hlambda‖ ≤ lambda*(M/m)/q :=
  LinearMap.mkContinuous_norm_le _
    (div_nonneg (mul_nonneg hlambda (bnc0904_slope_ratio_nonneg hη g)) hq.le) _

end CriticalCollapse.Bnc04e
