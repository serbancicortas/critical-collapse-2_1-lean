module

public import CriticalCollapse.Proofs.Bnc04e.PositiveRows

@[expose] public section

namespace CriticalCollapse.Bnc04e

open Set Filter Topology MeasureTheory Real Bnc04b Bnc04c Bnc04d

/-- Graph node BNC09-04: the actual vertical
loop row obeys the sharp flat mass profile with its rho^3 comparison factor. -/
theorem bnc0904_borelRow23_profile {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (f : QuadrantBorel uEdge η) (p : bncPuncturedQuadrant uEdge η) :
    |(borelRow hη g true (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num) f).val p| ≤
      ((M/m)^3*flatProfile uEdge true p)*‖f‖ := by
  have hx : 0 ≤ uEdge-p.val.1 := sub_nonneg.mpr p.property.1.1.2
  have hy : 0 ≤ p.val.2-uEdge := sub_nonneg.mpr p.property.1.2.1
  have hp : 0 < (uEdge-p.val.1)+(p.val.2-uEdge) := by linarith [bnc0904_punctured_gap p.property]
  have H := bnc0904_characteristicKernel_mass hη g true p (show (0:ℝ)<5 by norm_num) (show (0:ℝ)≤1 by norm_num)
  obtain ⟨hi,he⟩ := bnc0904_flatKernel_mass (lambda := 1) hx hy hp (show (0:ℝ)<5 by norm_num)
  have hL := bnc0904_characteristicLength_nonneg true p.property.1
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hL
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr H.1)
    (hi.const_mul ((M/m)^3)) (fun t ht => bnc0904_characteristicKernel23_flat g p ht)
  rw [intervalIntegral.integral_const_mul] at hmono
  simp only [characteristicLength,ite_true] at hmono
  rw [he] at hmono
  exact (bnc0904_borelRow_mass_bound hη g true (show (0:ℝ)<5 by norm_num)
    (show (0:ℝ)≤1 by norm_num) f p).trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg f))

/-- Graph node BNC09-04: the actual horizontal
loop row obeys the sharp flat mass profile with its rho comparison factor. -/
theorem bnc0904_borelRow32_profile {uEdge η m M : ℝ} (hη : 0 < η)
    {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (f : QuadrantBorel uEdge η) (p : bncPuncturedQuadrant uEdge η) :
    |(borelRow hη g false (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num) f).val p| ≤
      ((M/m)*flatProfile uEdge false p)*‖f‖ := by
  have hx : 0 ≤ uEdge-p.val.1 := sub_nonneg.mpr p.property.1.1.2
  have hy : 0 ≤ p.val.2-uEdge := sub_nonneg.mpr p.property.1.2.1
  have hp : 0 < (p.val.2-uEdge)+(uEdge-p.val.1) := by linarith [bnc0904_punctured_gap p.property]
  have H := bnc0904_characteristicKernel_mass hη g false p (show (0:ℝ)<1 by norm_num) (show (0:ℝ)≤5 by norm_num)
  obtain ⟨hi,he⟩ := bnc0904_flatKernel_mass (lambda := 5) hy hx hp (show (0:ℝ)<1 by norm_num)
  have hL := bnc0904_characteristicLength_nonneg false p.property.1
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hL
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mpr H.1)
    (hi.const_mul (M/m)) (fun t ht => bnc0904_characteristicKernel32_flat g p ht)
  rw [intervalIntegral.integral_const_mul] at hmono
  simp only [characteristicLength,Bool.false_eq_true,ite_false] at hmono
  rw [he] at hmono
  exact (bnc0904_borelRow_mass_bound hη g false (show (0:ℝ)<1 by norm_num)
    (show (0:ℝ)≤5 by norm_num) f p).trans (mul_le_mul_of_nonneg_right hmono (norm_nonneg f))


end CriticalCollapse.Bnc04e
