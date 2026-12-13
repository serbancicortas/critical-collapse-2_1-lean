module

public import CriticalCollapse.Proofs.Bnc04d.Slices
public import CriticalCollapse.Proofs.Bnc04d.KernelRows

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set Filter Topology MeasureTheory Bnc04b Bnc04c

/-- The actual normalized positive characteristic kernel of. The four rows use (vertical,q,lambda)=(true,5,1),
(false,1,5),(true,3,3),(true,1,5). -/
noncomputable def characteristicKernel (uEdge η : ℝ) (r : ℝ × ℝ → ℝ)
    (vertical : Bool) (p : ℝ × ℝ) (q lambda t : ℝ) : ℝ :=
  ((lambda*characteristicCoefficient uEdge η vertical r p t/2)*
    (r (characteristicPoint uEdge vertical p t))^(q/2-1))/(r p)^(q/2)

/-- Graph node BNC09-04: the genuine geometric
row kernel is integrable and has mass at most lambda*(M/m)/q. -/
theorem bnc0904_characteristicKernel_mass {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (p : bncPuncturedQuadrant uEdge η)
    (hq : 0 < q) (hlambda : 0 ≤ lambda) :
    Integrable (characteristicKernel uEdge η r vertical p q lambda)
      (volume.restrict (Ioc 0 (characteristicLength uEdge vertical p))) ∧
    0 ≤ᵐ[volume.restrict (Ioc 0 (characteristicLength uEdge vertical p))]
      characteristicKernel uEdge η r vertical p q lambda ∧
    (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
      characteristicKernel uEdge η r vertical p q lambda t) ≤ lambda*(M/m)/q := by
  have hL := bnc0904_characteristicLength_nonneg vertical p.property.1
  obtain ⟨hi,hb⟩ := bnc0904_characteristic_row_bound hη g vertical p.property hq hlambda
    (show (0:ℝ) ≤ 1 by norm_num) (f := fun _ => 1) aestronglyMeasurable_const
    (by intro t ht; norm_num)
  simp only [mul_one] at hi hb
  have hik : IntervalIntegrable (characteristicKernel uEdge η r vertical p q lambda)
      volume 0 (characteristicLength uEdge vertical p) := hi.div_const _
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp hik,?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hm := bnc0904_characteristicPoint_mem vertical p.property.1 ⟨ht.1.le,ht.2⟩
    have hs := bnc0904_characteristic_slopes g vertical p.property.1 ⟨ht.1.le,ht.2⟩
    have hr0 : 0 ≤ r (characteristicPoint uEdge vertical p t) := by
      have hgap : 0 ≤ (characteristicPoint uEdge vertical p t).2-
          (characteristicPoint uEdge vertical p t).1 := by linarith [hm.1.2,hm.2.1]
      exact (mul_nonneg g.lower_pos.le hgap).trans (bnc0904_radius_comparison g hm).1
    exact div_nonneg
      (mul_nonneg (div_nonneg (mul_nonneg hlambda (g.lower_pos.le.trans hs.2.2.1)) (by norm_num))
        (Real.rpow_nonneg hr0 _)) (Real.rpow_nonneg (bnc0904_radius_positive g p.property).le _)
  · have he : (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        characteristicKernel uEdge η r vertical p q lambda t) =
        (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
          (lambda*characteristicCoefficient uEdge η vertical r p t/2)*
            (r (characteristicPoint uEdge vertical p t))^(q/2-1))/(r p)^(q/2) :=
      intervalIntegral.integral_div _ _
    rw [he]
    exact (le_abs_self _).trans hb

/-- The characteristic restriction as a total map into the punctured
quadrant.; the arbitrary default is outside the open
integration segment only, so it does not change any classical integral. -/
noncomputable def characteristicMap (uEdge η : ℝ) (vertical : Bool)
    (p : bncPuncturedQuadrant uEdge η) (t : ℝ) : bncPuncturedQuadrant uEdge η := by
  classical
  exact if h : characteristicPoint uEdge vertical p t ∈ bncPuncturedQuadrant uEdge η
    then ⟨characteristicPoint uEdge vertical p t,h⟩ else p

/-- Graph node BNC09-04: on the open integration
segment, the total characteristic map is the actual source characteristic. -/
theorem bnc0904_characteristicMap_coe {uEdge η : ℝ} (vertical : Bool)
    (p : bncPuncturedQuadrant uEdge η) {t : ℝ}
    (ht : t ∈ Ioo 0 (characteristicLength uEdge vertical p)) :
    (characteristicMap uEdge η vertical p t : ℝ × ℝ) = characteristicPoint uEdge vertical p t := by
  simp only [characteristicMap,dite_eq_left
    (bnc0904_characteristicPoint_punctured vertical p.property.1 ht)]

/-- A genuine normalized geometric row functional on ALL bounded
quadrant fields,, extending its classical integral. -/
noncomputable def geometricRowFunctional {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda)
    (p : bncPuncturedQuadrant uEdge η) : QuadrantFields uEdge η →L[ℝ] ℝ :=
  let H := bnc0904_characteristicKernel_mass hη g vertical p hq hlambda
  (kernelFunctional (volume.restrict (Ioc 0 (characteristicLength uEdge vertical p)))
    (characteristicKernel uEdge η r vertical p q lambda) H.1 H.2.1).comp
    (boundedPullback (characteristicMap uEdge η vertical p))

/-- Graph node BNC09-04: the source geometry
alone gives the actual extended row functional's one-step norm bound. -/
theorem bnc0904_geometricRowFunctional_norm {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda)
    (p : bncPuncturedQuadrant uEdge η) :
    ‖geometricRowFunctional hη g vertical hq hlambda p‖ ≤ lambda*(M/m)/q := by
  have H := bnc0904_characteristicKernel_mass hη g vertical p hq hlambda
  have hL := bnc0904_characteristicLength_nonneg vertical p.property.1
  have he : (∫ t, characteristicKernel uEdge η r vertical p q lambda t
      ∂volume.restrict (Ioc 0 (characteristicLength uEdge vertical p))) =
      (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        characteristicKernel uEdge η r vertical p q lambda t) :=
    (intervalIntegral.integral_of_le hL).symm
  have hnorm := bnc0904_kernelFunctional_norm
    (volume.restrict (Ioc 0 (characteristicLength uEdge vertical p)))
    (characteristicKernel uEdge η r vertical p q lambda) H.1 H.2.1
  unfold geometricRowFunctional
  calc
    _ ≤ ‖kernelFunctional _ _ H.1 H.2.1‖ * ‖boundedPullback (characteristicMap uEdge η vertical p)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖kernelFunctional _ _ H.1 H.2.1‖ * 1 :=
      mul_le_mul_of_nonneg_left (bnc0904_boundedPullback_norm _) (norm_nonneg _)
    _ ≤ lambda*(M/m)/q := by rw [mul_one]; exact hnorm.trans (he ▸ H.2.2)

/-- The geometric characteristic row operator on the source bounded
Banach space,, with no regularity restriction on its input. -/
noncomputable def geometricRow {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda) :
    QuadrantFields uEdge η →L[ℝ] QuadrantFields uEdge η := by
  have hM : 0 ≤ M := by
    have hc : (uEdge,uEdge) ∈ bncQuadrant uEdge η :=
      ⟨⟨by linarith,le_rfl⟩,⟨le_rfl,by linarith⟩⟩
    exact g.lower_pos.le.trans ((g.slopes _ hc).1.trans (g.slopes _ hc).2.1)
  exact boundedRowOperator (geometricRowFunctional hη g vertical hq hlambda)
    (lambda*(M/m)/q) (div_nonneg (mul_nonneg hlambda (div_nonneg hM g.lower_pos.le)) hq.le)
    (bnc0904_geometricRowFunctional_norm hη g vertical hq hlambda)

/-- Graph node BNC09-04: actual source geometric
operators have the one-step norm bounds lambda*(M/m)/q. -/
theorem bnc0904_geometricRow_norm {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda) :
    ‖geometricRow hη g vertical hq hlambda‖ ≤ lambda*(M/m)/q := by
  unfold geometricRow
  exact bnc0904_boundedRowOperator_norm _ _ _ _

/-- Graph node BNC09-04: pointwise evaluation of
the actual geometric row functional on a bounded quadrant field. -/
@[simp] theorem bnc0904_geometricRow_apply {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda)
    (f : QuadrantFields uEdge η) (p : bncPuncturedQuadrant uEdge η) :
    geometricRow hη g vertical hq hlambda f p =
      geometricRowFunctional hη g vertical hq hlambda p f := rfl

/-- Graph node BNC09-04: geometric rows equal
the classical source integral for every weighted-integrable bounded input. -/
theorem bnc0904_geometricRow_integral {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda)
    (f : QuadrantFields uEdge η) (p : bncPuncturedQuadrant uEdge η)
    (hf : Integrable (fun t => characteristicKernel uEdge η r vertical p q lambda t *
      f (characteristicMap uEdge η vertical p t))
      (volume.restrict (Ioc 0 (characteristicLength uEdge vertical p)))) :
    geometricRow hη g vertical hq hlambda f p =
      ∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        characteristicKernel uEdge η r vertical p q lambda t *
          f (characteristicMap uEdge η vertical p t) := by
  rw [bnc0904_geometricRow_apply]
  unfold geometricRowFunctional
  rw [ContinuousLinearMap.comp_apply,bnc0904_kernelFunctional_integral _ _ _ _ _ hf]
  exact (intervalIntegral.integral_of_le
    (bnc0904_characteristicLength_nonneg vertical p.property.1)).symm

/-- Graph node BNC09-04: continuous-on-segment
bounded inputs are integrable against the actual geometric kernel, including
the integrable half-power singularity at the corner. -/
theorem bnc0904_geometricRow_integrable {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda)
    (f : QuadrantFields uEdge η) (p : bncPuncturedQuadrant uEdge η)
    (hf : ContinuousOn (fun t => f (characteristicMap uEdge η vertical p t))
      (Ioo 0 (characteristicLength uEdge vertical p))) :
    Integrable (fun t => characteristicKernel uEdge η r vertical p q lambda t *
      f (characteristicMap uEdge η vertical p t))
      (volume.restrict (Ioc 0 (characteristicLength uEdge vertical p))) := by
  have H := bnc0904_characteristicKernel_mass hη g vertical p hq hlambda
  have hi := IntegrableOn.mono_set H.1 Ioo_subset_Ioc_self
  have hfmeas : AEStronglyMeasurable (fun t => f (characteristicMap uEdge η vertical p t))
      (volume.restrict (Ioo 0 (characteristicLength uEdge vertical p))) :=
    hf.aestronglyMeasurable measurableSet_Ioo
  have hprod : IntegrableOn (fun t => characteristicKernel uEdge η r vertical p q lambda t *
      f (characteristicMap uEdge η vertical p t))
      (Ioo 0 (characteristicLength uEdge vertical p)) :=
    hi.mul_bdd hfmeas (ae_of_all _ (fun t =>
      lp.norm_apply_le_norm ENNReal.top_ne_zero f (characteristicMap uEdge η vertical p t)))
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (bnc0904_characteristicLength_nonneg vertical p.property.1)).mp
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le
        (bnc0904_characteristicLength_nonneg vertical p.property.1)).mpr hprod)

/-- Graph node BNC09-04: actual continuous
closed-domain fields are evaluated by the ordinary characteristic integral.
The generalized extension introduces no change to any actual scalar jet. -/
theorem bnc0904_geometricRow_closed_integral {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (bncQuadrant uEdge η))
    (f : QuadrantFields uEdge η)
    (hval : ∀ p : bncPuncturedQuadrant uEdge η, f p = F p)
    (p : bncPuncturedQuadrant uEdge η) :
    geometricRow hη g vertical hq hlambda f p =
      (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        (lambda*characteristicCoefficient uEdge η vertical r p t/2)*
        (r (characteristicPoint uEdge vertical p t))^(q/2-1)*
        F (characteristicPoint uEdge vertical p t))/(r p)^(q/2) := by
  have hc : Continuous (characteristicPoint uEdge vertical p) := by
    cases vertical
    · change Continuous (fun t : ℝ => (uEdge-t,p.val.2))
      fun_prop
    · change Continuous (fun t : ℝ => (p.val.1,uEdge+t))
      fun_prop
  have hm : MapsTo (characteristicPoint uEdge vertical p)
      (Ioo 0 (characteristicLength uEdge vertical p)) (bncQuadrant uEdge η) :=
    fun t ht => bnc0904_characteristicPoint_mem vertical p.property.1 (Ioo_subset_Icc_self ht)
  have heq : EqOn (fun t => f (characteristicMap uEdge η vertical p t))
      (fun t => F (characteristicPoint uEdge vertical p t))
      (Ioo 0 (characteristicLength uEdge vertical p)) := by
    intro t ht
    exact (hval (characteristicMap uEdge η vertical p t)).trans
      (congrArg F (bnc0904_characteristicMap_coe vertical p ht))
  have hcont := (hF.comp hc.continuousOn hm).congr heq
  rw [bnc0904_geometricRow_integral hη g vertical hq hlambda f p
    (bnc0904_geometricRow_integrable hη g vertical hq hlambda f p hcont)]
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr_Ioo_of_le (bnc0904_characteristicLength_nonneg vertical p.property.1)
  intro t ht
  calc
    _ = characteristicKernel uEdge η r vertical p q lambda t *
        F (characteristicPoint uEdge vertical p t) := congrArg (fun z : ℝ => _*z) (heq ht)
    _ = _ := by dsimp [characteristicKernel]; ring

end CriticalCollapse.Bnc04d
