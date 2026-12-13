module

public import CriticalCollapse.Proofs.Defs146.Axc2bFlat
public import CriticalCollapse.Proofs.Bnc04d.LoopSquared

@[expose] public section

namespace CriticalCollapse.Defs146

open Set MeasureTheory Real Bnc04b Bnc04c Bnc04d

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.799–806):
the variable M-row kernel is at most rho squared times its flat kernel. -/
theorem gtCtAxc2b_kernelM_compare {m M A rE rI fE fI : ℝ}
    (hm : 0 < m) (hM : m ≤ M) (_hA : 0 ≤ A) (hAM : A ≤ M)
    (hfE : 0 < fE) (_hfI : 0 ≤ fI)
    (hrE : m*fE ≤ rE) (_hrI0 : 0 ≤ rI) (hrI : rI ≤ M*fI) :
    A*sqrt rI/(2*rE*sqrt rE) ≤
      (M/m)^2*(sqrt fI/(2*fE*sqrt fE)) := by
  have hMp : 0 < M := hm.trans_le hM
  have hrEp : 0 < rE := (mul_pos hm hfE).trans_le hrE
  have hsE : sqrt m*sqrt fE ≤ sqrt rE := by
    rw [← sqrt_mul hm.le]
    exact sqrt_le_sqrt hrE
  have hsI : sqrt rI ≤ sqrt M*sqrt fI := by
    rw [← sqrt_mul hMp.le]
    exact sqrt_le_sqrt hrI
  have hroot : m*sqrt M ≤ M*sqrt m := by
    apply le_of_sq_le_sq _ (mul_nonneg hMp.le (sqrt_nonneg _))
    rw [mul_pow,mul_pow,sq_sqrt hMp.le,sq_sqrt hm.le]
    nlinarith only [mul_le_mul_of_nonneg_left hM (mul_nonneg hm.le hMp.le)]
  have hnum : A*sqrt rI ≤ (M*sqrt M)*sqrt fI := by
    calc
      _ ≤ M*(sqrt M*sqrt fI) := by gcongr
      _ = _ := by ring
  have hden : (m*sqrt m)*(2*fE*sqrt fE) ≤ 2*rE*sqrt rE := by
    have hh : 2*(m*fE)*(sqrt m*sqrt fE) ≤ 2*rE*sqrt rE := by gcongr
    convert hh using 1; ring
  have hconst : (M*sqrt M)/(m*sqrt m) ≤ (M/m)^2 := by
    rw [div_le_iff₀ (show 0 < m*sqrt m by positivity)]
    have he : (M/m)^2*(m*sqrt m)=M^2*sqrt m/m := by field_simp
    rw [he,le_div_iff₀ hm]
    nlinarith only [mul_le_mul_of_nonneg_left hroot hMp.le]
  calc
    _ ≤ ((M*sqrt M)*sqrt fI)/((m*sqrt m)*(2*fE*sqrt fE)) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = ((M*sqrt M)/(m*sqrt m))*(sqrt fI/(2*fE*sqrt fE)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hconst (by positivity)

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.795,L.806):
comparison of the actual normalized vertical M kernel with its flat kernel. -/
theorem gtCtAxc2b_characteristicM_flat {uEdge η m M : ℝ}
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (p : bncPuncturedQuadrant uEdge η) {t : ℝ}
    (ht : t ∈ Ioo 0 (characteristicLength uEdge true p)) :
    characteristicKernel uEdge η r true p 3 1 t ≤
      (M/m)^2*flatKernel (uEdge-p.val.1) (p.val.2-uEdge) 3 1 t := by
  let z := characteristicPoint uEdge true p t
  have hz := bnc0904_characteristicPoint_punctured true p.property.1 ht
  have hs := bnc0904_characteristic_slopes g true p.property.1 (Ioo_subset_Icc_self ht)
  have hMM := (g.slopes p p.property.1).1.trans (g.slopes p p.property.1).2.1
  have hgp := bnc0904_punctured_gap p.property
  have hgz := bnc0904_punctured_gap hz
  have hrp := bnc0904_radius_positive g p.property
  have hrz := bnc0904_radius_positive g hz
  have hcomp := gtCtAxc2b_kernelM_compare g.lower_pos hMM (g.lower_pos.le.trans hs.2.2.1) hs.2.2.2
    hgp hgz.le (bnc0904_radius_comparison g p.property.1).1 hrz.le
    (bnc0904_radius_comparison g hz.1).2
  have hleft : characteristicKernel uEdge η r true p 3 1 t =
      characteristicCoefficient uEdge η true r p t*sqrt (r z)/(2*r p*sqrt (r p)) := by
    dsimp only [characteristicKernel]
    rw [show (3/2:ℝ)-1=1/2 by norm_num,← sqrt_eq_rpow,
      (bnc0904_half_powers hrp.le).2.1]
    dsimp [z]
    ring
  have hright : flatKernel (uEdge-p.val.1) (p.val.2-uEdge) 3 1 t =
      sqrt (z.2-z.1)/(2*(p.val.2-p.val.1)*sqrt (p.val.2-p.val.1)) := by
    have he : (uEdge-p.val.1)+(p.val.2-uEdge)=p.val.2-p.val.1 := by ring
    have hi : (uEdge-p.val.1)+t=z.2-z.1 := by dsimp [z,characteristicPoint]; ring
    dsimp [flatKernel]
    rw [he,hi,show (3/2:ℝ)-1=1/2 by norm_num,← sqrt_eq_rpow,
      (bnc0904_half_powers hgp.le).2.1]
    field_simp
  rw [hleft,hright]
  exact hcomp

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.796,L.806):
comparison of the actual horizontal Q1 kernel with its flat kernel. -/
theorem gtCtAxc2b_characteristicQ_flat {uEdge η m M : ℝ}
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (p : bncPuncturedQuadrant uEdge η) {t : ℝ}
    (ht : t ∈ Ioo 0 (characteristicLength uEdge false p)) :
    characteristicKernel uEdge η r false p 1 3 t ≤
      (M/m)*flatKernel (p.val.2-uEdge) (uEdge-p.val.1) 1 3 t := by
  have h := bnc0904_characteristicKernel32_flat g p ht
  have he₁ : characteristicKernel uEdge η r false p 1 3 t =
      (3/5:ℝ)*characteristicKernel uEdge η r false p 1 5 t := by
    dsimp [characteristicKernel]; ring
  have he₂ : flatKernel (p.val.2-uEdge) (uEdge-p.val.1) 1 3 t =
      (3/5:ℝ)*flatKernel (p.val.2-uEdge) (uEdge-p.val.1) 1 5 t := by
    dsimp [flatKernel]; ring
  rw [he₁,he₂]
  nlinarith only [mul_le_mul_of_nonneg_left h (show (0:ℝ)≤3/5 by norm_num)]

/-- The exact flat Q1 mass profile, GT-CENTRE-THEOREM L.800, retained
as a function of the source coordinates for the M-row composition. -/
noncomputable def axc2bQProfile (uEdge : ℝ) (p : ℝ × ℝ) : ℝ :=
  flatMass (p.2-uEdge) (uEdge-p.1) 1 3

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.800): the Q1 profile
is bounded between zero and three on the punctured quadrant. -/
theorem gtCtAxc2b_QProfile_bounds {uEdge η : ℝ} (p : bncPuncturedQuadrant uEdge η) :
    0 ≤ axc2bQProfile uEdge p ∧ axc2bQProfile uEdge p ≤ 3 := by
  have hpos : 0 < (p.val.2-uEdge)+(uEdge-p.val.1) := by
    linarith [bnc0904_punctured_gap p.property]
  simpa only [axc2bQProfile,div_one] using
    bnc0904_flatMass_bounds (sub_nonneg.mpr p.property.1.2.1)
      (sub_nonneg.mpr p.property.1.1.2) hpos
      (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num)

/-- The source Q1 mass profile as a bounded function, L.800. -/
noncomputable def axc2bQProfileField (uEdge η : ℝ) : QuadrantFields uEdge η :=
  ⟨fun p => axc2bQProfile uEdge p,(bnc0904_boundedFields_iff _).mpr
    ⟨3,fun p => by
      rw [abs_of_nonneg (gtCtAxc2b_QProfile_bounds p).1]
      exact (gtCtAxc2b_QProfile_bounds p).2⟩⟩

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.800): continuity of
the Q1 mass profile away from the deleted corner. -/
theorem gtCtAxc2b_QProfile_continuous {uEdge η : ℝ} :
    ContinuousOn (axc2bQProfile uEdge) (bncPuncturedQuadrant uEdge η) := by
  apply bnc0904_flatMass_continuousOn (by fun_prop) (by fun_prop) (show (0:ℝ)<1 by norm_num)
  intro p hp
  linarith [bnc0904_punctured_gap hp]

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.800,L.806): the
actual Q1 row is bounded by rho times the exact flat mass profile. -/
theorem gtCtAxc2b_QRow_profile {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (f : QuadrantFields uEdge η) (p : bncPuncturedQuadrant uEdge η) :
    |geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num) f p| ≤
      ((M/m)*axc2bQProfile uEdge p)*‖f‖ := by
  have hx : 0 ≤ uEdge-p.val.1 := sub_nonneg.mpr p.property.1.1.2
  have hy : 0 ≤ p.val.2-uEdge := sub_nonneg.mpr p.property.1.2.1
  have hp : 0 < (p.val.2-uEdge)+(uEdge-p.val.1) := by linarith [bnc0904_punctured_gap p.property]
  have H := bnc0904_characteristicKernel_mass hη g false p (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num)
  obtain ⟨hi,he⟩ := bnc0904_flatKernel_mass (lambda := 3) hy hx hp (show (0:ℝ)<1 by norm_num)
  have hL := bnc0904_characteristicLength_nonneg false p.property.1
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hL
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr H.1)
    (hi.const_mul (M/m)) (fun t ht => gtCtAxc2b_characteristicQ_flat g p ht)
  rw [intervalIntegral.integral_const_mul] at hmono
  simp only [characteristicLength,Bool.false_eq_true,ite_false] at hmono
  rw [he] at hmono
  exact (bnc0904_geometricRow_mass_bound hη g false (show (0:ℝ)<1 by norm_num)
    (show (0:ℝ)≤3 by norm_num) f p).trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg f))

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.801–806): integration
of the Q1 mass profile against the actual M kernel costs at most rho squared. -/
theorem gtCtAxc2b_outer_profile_bound {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (p : bncPuncturedQuadrant uEdge η) :
    (∫ t in (0:ℝ)..characteristicLength uEdge true p,
      characteristicKernel uEdge η r true p 3 1 t *
        axc2bQProfileField uEdge η (characteristicMap uEdge η true p t)) ≤
      Ready141.gtCtAxc2bFlatFactor*(M/m)^2 := by
  have hx : 0 ≤ uEdge-p.val.1 := sub_nonneg.mpr p.property.1.1.2
  have hy : 0 ≤ p.val.2-uEdge := sub_nonneg.mpr p.property.1.2.1
  have hp : 0 < (uEdge-p.val.1)+(p.val.2-uEdge) := by linarith [bnc0904_punctured_gap p.property]
  have hc := bnc0904_characteristicMap_continuous_field true gtCtAxc2b_QProfile_continuous
    (axc2bQProfileField uEdge η) (fun _ => rfl) p
  have hi := bnc0904_geometricRow_integrable hη g true (show (0:ℝ)<3 by norm_num)
    (show (0:ℝ)≤1 by norm_num) (axc2bQProfileField uEdge η) p hc
  have hL := bnc0904_characteristicLength_nonneg true p.property.1
  have hiA := (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr hi
  have hiF := bnc0904_flat_composition_integrable (q := 3) (lambda := 1) (qi := 1) (lambdai := 3)
    hx hy hp (by norm_num) (by norm_num) (by norm_num)
  have heq (t : ℝ) (ht : t ∈ Ioo 0 (characteristicLength uEdge true p)) :
      axc2bQProfileField uEdge η (characteristicMap uEdge η true p t) =
        flatMass t (uEdge-p.val.1) 1 3 := by
    change axc2bQProfile uEdge (characteristicMap uEdge η true p t : ℝ × ℝ) = _
    rw [bnc0904_characteristicMap_coe true p ht]
    simp only [axc2bQProfile,characteristicPoint,ite_true,add_sub_cancel_left]
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hL hiA (hiF.const_mul ((M/m)^2)) (by
    intro t ht
    rw [heq t ht]
    have hpos := (bnc0904_flatMass_bounds ht.1.le hx (show 0 < t+(uEdge-p.val.1) by linarith [ht.1])
      (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num)).1
    have hh := mul_le_mul_of_nonneg_right (gtCtAxc2b_characteristicM_flat g p ht) hpos
    convert hh using 1; ring)
  rw [intervalIntegral.integral_const_mul] at hmono
  have hh := mul_le_mul_of_nonneg_left (gtCtAxc2b_flatMass_le hx hy hp) (sq_nonneg (M/m))
  simp only [characteristicLength,ite_true] at hmono ⊢
  dsimp only [axc2bFlatTwoStepMass] at hh
  nlinarith only [hmono,hh]

/-- Graph node GT-CT-AXC2b (GT-CENTRE-THEOREM L.799–806): the actual
two-step bounded-function operator has norm at most kappa_2 rho cubed.
At equal slopes this gives exactly the source's flat contraction factor. -/
theorem gtCtAxc2b_twoStep_norm {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M) :
    ‖(geometricRow hη g true (show (0:ℝ)<3 by norm_num) (show (0:ℝ)≤1 by norm_num)).comp
      (geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num))‖ ≤
      Ready141.gtCtAxc2bFlatFactor*(M/m)^3 := by
  have hρ := bnc0904_slope_ratio_nonneg hη g
  have hh := bnc0904_composition_of_profiles hη g true (show (0:ℝ)<3 by norm_num)
    (show (0:ℝ)≤1 by norm_num)
    (geometricRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤3 by norm_num))
    (axc2bQProfileField uEdge η) hρ
    (mul_nonneg Ready141.gtCtAxc2bFlatFactor_bounds.1.le (sq_nonneg (M/m)))
    (gtCtAxc2b_QRow_profile hη g)
    (bnc0904_characteristicMap_continuous_field true gtCtAxc2b_QProfile_continuous _ (fun _ => rfl))
    (gtCtAxc2b_outer_profile_bound hη g)
  convert hh using 1; ring

end CriticalCollapse.Defs146
