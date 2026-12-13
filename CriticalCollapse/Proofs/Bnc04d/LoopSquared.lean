module

public import CriticalCollapse.Proofs.Bnc04d.LoopComparison

@[expose] public section

namespace CriticalCollapse.Bnc04d

open Set Filter Topology MeasureTheory Real Bnc04b Bnc04c

/-- Graph node BNC09-04: the common geometric
slope ratio is nonnegative, without any assumption on the scalar jet. -/
theorem bnc0904_slope_ratio_nonneg {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) : 0 ≤ M/m := by
  have hc : (uEdge,uEdge) ∈ bncQuadrant uEdge η :=
    ⟨⟨by linarith,le_rfl⟩,⟨le_rfl,by linarith⟩⟩
  exact div_nonneg (g.lower_pos.le.trans ((g.slopes _ hc).1.trans (g.slopes _ hc).2.1)) g.lower_pos.le

/-- Graph node BNC09-04: actual vertical
integration of the horizontal flat mass profile has the sharp 0.367 bound. -/
theorem bnc0904_outer23_profile_bound {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (p : bncPuncturedQuadrant uEdge η) :
    (∫ t in (0:ℝ)..characteristicLength uEdge true p,
      characteristicKernel uEdge η r true p 5 1 t *
        flatProfileField uEdge η false (characteristicMap uEdge η true p t)) ≤
      (367/1000:ℝ)*(M/m)^3 := by
  have hx : 0 ≤ uEdge-p.val.1 := sub_nonneg.mpr p.property.1.1.2
  have hy : 0 ≤ p.val.2-uEdge := sub_nonneg.mpr p.property.1.2.1
  have hp : 0 < (uEdge-p.val.1)+(p.val.2-uEdge) := by linarith [bnc0904_punctured_gap p.property]
  have hρ := bnc0904_slope_ratio_nonneg hη g
  have hc := bnc0904_characteristicMap_continuous_field true (bnc0904_flatProfile_continuous false)
    (flatProfileField uEdge η false) (fun _ => rfl) p
  have hi := bnc0904_geometricRow_integrable hη g true (show (0:ℝ)<5 by norm_num)
    (show (0:ℝ)≤1 by norm_num) (flatProfileField uEdge η false) p hc
  have hL := bnc0904_characteristicLength_nonneg true p.property.1
  have hiA := (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr hi
  have hiF := bnc0904_flat_composition_integrable (q := 5) (lambda := 1) (qi := 1) (lambdai := 5)
    hx hy hp (by norm_num) (by norm_num) (by norm_num)
  have heq (t : ℝ) (ht : t ∈ Ioo 0 (characteristicLength uEdge true p)) :
      flatProfileField uEdge η false (characteristicMap uEdge η true p t) =
        flatMass t (uEdge-p.val.1) 1 5 := by
    change flatProfile uEdge false (characteristicMap uEdge η true p t : ℝ × ℝ) = _
    rw [bnc0904_characteristicMap_coe true p ht]
    simp only [flatProfile,characteristicPoint,ite_true,Bool.false_eq_true,ite_false,add_sub_cancel_left]
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hL hiA (hiF.const_mul ((M/m)^3)) (by
    intro t ht
    rw [heq t ht]
    have hpos := (bnc0904_flatMass_bounds ht.1.le hx (show 0 < t+(uEdge-p.val.1) by linarith [ht.1])
      (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)).1
    have hh := mul_le_mul_of_nonneg_right (bnc0904_characteristicKernel23_flat g p ht) hpos
    convert hh using 1; ring)
  rw [intervalIntegral.integral_const_mul] at hmono
  have hh := mul_le_mul_of_nonneg_left (bnc0904_flat_composition23 hx hy hp) (pow_nonneg hρ 3)
  simp only [characteristicLength,ite_true] at hmono ⊢
  nlinarith only [hmono,hh]

/-- Graph node BNC09-04: actual horizontal
integration of the vertical flat mass profile has the sharp 0.396 bound. -/
theorem bnc0904_outer32_profile_bound {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (p : bncPuncturedQuadrant uEdge η) :
    (∫ t in (0:ℝ)..characteristicLength uEdge false p,
      characteristicKernel uEdge η r false p 1 5 t *
        flatProfileField uEdge η true (characteristicMap uEdge η false p t)) ≤
      (396/1000:ℝ)*(M/m) := by
  have hx : 0 ≤ uEdge-p.val.1 := sub_nonneg.mpr p.property.1.1.2
  have hy : 0 ≤ p.val.2-uEdge := sub_nonneg.mpr p.property.1.2.1
  have hp : 0 < (p.val.2-uEdge)+(uEdge-p.val.1) := by linarith [bnc0904_punctured_gap p.property]
  have hp' : 0 < (uEdge-p.val.1)+(p.val.2-uEdge) := by linarith
  have hρ := bnc0904_slope_ratio_nonneg hη g
  have hc := bnc0904_characteristicMap_continuous_field false (bnc0904_flatProfile_continuous true)
    (flatProfileField uEdge η true) (fun _ => rfl) p
  have hi := bnc0904_geometricRow_integrable hη g false (show (0:ℝ)<1 by norm_num)
    (show (0:ℝ)≤5 by norm_num) (flatProfileField uEdge η true) p hc
  have hL := bnc0904_characteristicLength_nonneg false p.property.1
  have hiA := (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr hi
  have hiF := bnc0904_flat_composition_integrable (q := 1) (lambda := 5) (qi := 5) (lambdai := 1)
    hy hx hp (by norm_num) (by norm_num) (by norm_num)
  have heq (t : ℝ) (ht : t ∈ Ioo 0 (characteristicLength uEdge false p)) :
      flatProfileField uEdge η true (characteristicMap uEdge η false p t) =
        flatMass t (p.val.2-uEdge) 5 1 := by
    change flatProfile uEdge true (characteristicMap uEdge η false p t : ℝ × ℝ) = _
    rw [bnc0904_characteristicMap_coe false p ht]
    simp only [flatProfile,characteristicPoint,ite_true,Bool.false_eq_true,ite_false,sub_sub_cancel]
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hL hiA (hiF.const_mul (M/m)) (by
    intro t ht
    rw [heq t ht]
    have hpos := (bnc0904_flatMass_bounds ht.1.le hy (show 0 < t+(p.val.2-uEdge) by linarith [ht.1])
      (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num)).1
    have hh := mul_le_mul_of_nonneg_right (bnc0904_characteristicKernel32_flat g p ht) hpos
    convert hh using 1; ring)
  rw [intervalIntegral.integral_const_mul] at hmono
  have hh := mul_le_mul_of_nonneg_left (bnc0904_flat_composition32 hx hy hp') hρ
  simp only [characteristicLength,Bool.false_eq_true,ite_false] at hmono ⊢
  nlinarith only [hmono,hh]

/-- Graph node BNC09-04: positive row extensions
transfer pointwise inner-profile and actual outer-integral bounds to a
composition norm bound on ALL bounded functions. -/
theorem bnc0904_composition_of_profiles {uEdge η m M q lambda C D : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda)
    (A : QuadrantFields uEdge η →L[ℝ] QuadrantFields uEdge η)
    (G : QuadrantFields uEdge η) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hinner : ∀ f p, |A f p| ≤ C*G p*‖f‖)
    (hcont : ∀ p : bncPuncturedQuadrant uEdge η,
      ContinuousOn (fun t => G (characteristicMap uEdge η vertical p t))
        (Ioo 0 (characteristicLength uEdge vertical p)))
    (houter : ∀ p : bncPuncturedQuadrant uEdge η,
      (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        characteristicKernel uEdge η r vertical p q lambda t * G (characteristicMap uEdge η vertical p t)) ≤ D) :
    ‖(geometricRow hη g vertical hq hlambda).comp A‖ ≤ C*D := by
  apply bnc0904_boundedFields_opNorm _ (mul_nonneg hC hD)
  intro f p
  have hG : ∀ x, |A f x| ≤ ((C*‖f‖) • G) x := by
    intro x
    change |A f x| ≤ (C*‖f‖)*G x
    nlinarith only [hinner f x]
  have hc : ContinuousOn (fun t => (((C*‖f‖) • G) (characteristicMap uEdge η vertical p t)))
      (Ioo 0 (characteristicLength uEdge vertical p)) := (hcont p).const_mul _
  have hh := bnc0904_geometricRow_integral_majorant hη g vertical hq hlambda hG p hc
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
  change |geometricRow hη g vertical hq hlambda (A f) p| ≤ _
  nlinarith only [hh,hm]

/-- Graph node BNC09-04: the first genuine
geometric loop composition has norm at most 0.367 rho^4. -/
theorem bnc0904_geometric_composition23_norm {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) :
    ‖(geometricRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num)).comp
      (geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num))‖ ≤
      (0.367:ℝ)*(M/m)^4 := by
  have hρ := bnc0904_slope_ratio_nonneg hη g
  have hh := bnc0904_composition_of_profiles hη g true (show (0:ℝ)<5 by norm_num)
    (show (0:ℝ)≤1 by norm_num)
    (geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num))
    (flatProfileField uEdge η false) hρ (show 0 ≤ (367/1000:ℝ)*(M/m)^3 by positivity)
    (bnc0904_loopRow32_profile hη g)
    (bnc0904_characteristicMap_continuous_field true (bnc0904_flatProfile_continuous false) _ (fun _ => rfl))
    (bnc0904_outer23_profile_bound hη g)
  convert hh using 1; ring

/-- Graph node BNC09-04: the reverse genuine
geometric loop composition has norm at most 0.396 rho^4. -/
theorem bnc0904_geometric_composition32_norm {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) :
    ‖(geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)).comp
      (geometricRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num))‖ ≤
      (0.396:ℝ)*(M/m)^4 := by
  have hρ := bnc0904_slope_ratio_nonneg hη g
  have hh := bnc0904_composition_of_profiles hη g false (show (0:ℝ)<1 by norm_num)
    (show (0:ℝ)≤5 by norm_num)
    (geometricRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num))
    (flatProfileField uEdge η true) (pow_nonneg hρ 3) (show 0 ≤ (396/1000:ℝ)*(M/m) by positivity)
    (bnc0904_loopRow23_profile hη g)
    (bnc0904_characteristicMap_continuous_field false (bnc0904_flatProfile_continuous true) _ (fun _ => rfl))
    (bnc0904_outer32_profile_bound hη g)
  convert hh using 1; ring

end CriticalCollapse.Bnc04d
