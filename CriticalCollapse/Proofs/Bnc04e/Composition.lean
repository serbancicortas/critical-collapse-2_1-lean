module

public import CriticalCollapse.Proofs.Bnc04e.Profiles

@[expose] public section

namespace CriticalCollapse.Bnc04e

open Set Filter Topology MeasureTheory Real Bnc04b Bnc04c Bnc04d

/-- Graph node BNC09-04: ordinary positive integral rows
transfer pointwise inner-profile and actual outer-integral bounds to a
composition norm bound on bounded Borel functions. -/
theorem bnc0904_borel_composition_of_profiles {uEdge η m M q lambda C D : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda)
    (A : QuadrantBorel uEdge η →L[ℝ] QuadrantBorel uEdge η)
    (G : QuadrantFields uEdge η) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hinner : ∀ f p, |(A f).val p| ≤ C*G p*‖f‖)
    (hcont : ∀ p : bncPuncturedQuadrant uEdge η,
      ContinuousOn (fun t => G (characteristicMap uEdge η vertical p t))
        (Ioo 0 (characteristicLength uEdge vertical p)))
    (houter : ∀ p : bncPuncturedQuadrant uEdge η,
      (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        characteristicKernel uEdge η r vertical p q lambda t * G (characteristicMap uEdge η vertical p t)) ≤ D) :
    ‖(borelRow hη g vertical hq hlambda).comp A‖ ≤ C*D := by
  apply bnc0904_borel_opNorm _ (mul_nonneg hC hD)
  intro f p
  have hG : ∀ x, |(A f).val x| ≤ ((C*‖f‖) • G) x := by
    intro x
    change |(A f).val x| ≤ (C*‖f‖)*G x
    nlinarith only [hinner f x]
  have hc : ContinuousOn (fun t => (((C*‖f‖) • G) (characteristicMap uEdge η vertical p t)))
      (Ioo 0 (characteristicLength uEdge vertical p)) := (hcont p).const_mul _
  have hh := bnc0904_borelRow_integral_majorant hη g vertical hq hlambda hG p hc
  have he : (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
      characteristicKernel uEdge η r vertical p q lambda t *
        (((C*‖f‖) • G) (characteristicMap uEdge η vertical p t))) =
      (C*‖f‖)*(∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        characteristicKernel uEdge η r vertical p q lambda t * G (characteristicMap uEdge η vertical p t)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    change _*((C*‖f‖)*_) = _
    ring
  rw [he] at hh
  have hm := mul_le_mul_of_nonneg_left (houter p) (mul_nonneg hC (norm_nonneg f))
  change |(borelRow hη g vertical hq hlambda (A f)).val p| ≤ _
  nlinarith only [hh,hm]

/-- Graph node BNC09-04: the first genuine
geometric loop composition has norm at most 0.367 rho^4. -/
theorem bnc0904_borel_composition23_norm {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) :
    ‖(borelRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num)).comp
      (borelRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num))‖ ≤
      (0.367:ℝ)*(M/m)^4 := by
  have hρ := bnc0904_slope_ratio_nonneg hη g
  have hh := bnc0904_borel_composition_of_profiles hη g true (show (0:ℝ)<5 by norm_num)
    (show (0:ℝ)≤1 by norm_num)
    (borelRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num))
    (flatProfileField uEdge η false) hρ (show 0 ≤ (367/1000:ℝ)*(M/m)^3 by positivity)
    (bnc0904_borelRow32_profile hη g)
    (bnc0904_characteristicMap_continuous_field true (bnc0904_flatProfile_continuous false) _ (fun _ => rfl))
    (bnc0904_outer23_profile_bound hη g)
  convert hh using 1; ring

/-- Graph node BNC09-04: the reverse genuine
geometric loop composition has norm at most 0.396 rho^4. -/
theorem bnc0904_borel_composition32_norm {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) :
    ‖(borelRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)).comp
      (borelRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num))‖ ≤
      (0.396:ℝ)*(M/m)^4 := by
  have hρ := bnc0904_slope_ratio_nonneg hη g
  have hh := bnc0904_borel_composition_of_profiles hη g false (show (0:ℝ)<1 by norm_num)
    (show (0:ℝ)≤5 by norm_num)
    (borelRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num))
    (flatProfileField uEdge η true) (pow_nonneg hρ 3) (show 0 ≤ (396/1000:ℝ)*(M/m) by positivity)
    (bnc0904_borelRow23_profile hη g)
    (bnc0904_characteristicMap_continuous_field false (bnc0904_flatProfile_continuous true) _ (fun _ => rfl))
    (bnc0904_outer32_profile_bound hη g)
  convert hh using 1; ring


end CriticalCollapse.Bnc04e
