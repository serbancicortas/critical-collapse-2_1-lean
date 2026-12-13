module

public import CriticalCollapse.Proofs.Bnc04e.Rows

@[expose] public section

namespace CriticalCollapse.Bnc04e

open Set Filter Topology MeasureTheory Bnc04b Bnc04c Bnc04d

/-- Graph node BNC09-04, : an ordinary
positive integral row obeys every continuous bounded majorant. -/
theorem bnc0904_borelRow_integral_majorant {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda)
    {f : QuadrantBorel uEdge η} {G : QuadrantFields uEdge η}
    (hfg : ∀ x, |f.val x| ≤ G x) (p : bncPuncturedQuadrant uEdge η)
    (hG : ContinuousOn (fun t => G (characteristicMap uEdge η vertical p t))
      (Ioo 0 (characteristicLength uEdge vertical p))) :
    |(borelRow hη g vertical hq hlambda f).val p| ≤
      ∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        characteristicKernel uEdge η r vertical p q lambda t *
          G (characteristicMap uEdge η vertical p t) := by
  have H := bnc0904_characteristicKernel_mass hη g vertical p hq hlambda
  have hL := bnc0904_characteristicLength_nonneg vertical p.property.1
  have hi := bnc0904_geometricRow_integrable hη g vertical hq hlambda G p hG
  rw [bnc0904_borelRow_apply,rowValue,intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_of_le hL]
  rw [← Real.norm_eq_abs]
  apply MeasureTheory.norm_integral_le_of_norm_le hi
  filter_upwards [H.2.1] with t ht
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (hfg _) ht

/-- Graph node BNC09-04, : each ordinary
row is bounded by its actual kernel mass times the input supremum norm. -/
theorem bnc0904_borelRow_mass_bound {uEdge η m M q lambda : ℝ}
    (hη : 0 < η) {r : ℝ × ℝ → ℝ} (g : CornerGeometry uEdge η r m M)
    (vertical : Bool) (hq : 0 < q) (hlambda : 0 ≤ lambda)
    (f : QuadrantBorel uEdge η) (p : bncPuncturedQuadrant uEdge η) :
    |(borelRow hη g vertical hq hlambda f).val p| ≤
      (∫ t in (0:ℝ)..characteristicLength uEdge vertical p,
        characteristicKernel uEdge η r vertical p q lambda t)*‖f‖ := by
  have H := bnc0904_characteristicKernel_mass hη g vertical p hq hlambda
  have hL := bnc0904_characteristicLength_nonneg vertical p.property.1
  rw [bnc0904_borelRow_apply,rowValue,intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_of_le hL,← integral_mul_const]
  rw [← Real.norm_eq_abs]
  apply MeasureTheory.norm_integral_le_of_norm_le (H.1.mul_const ‖f‖)
  filter_upwards [H.2.1] with t ht
  simp only [norm_mul,Real.norm_eq_abs,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (bnc0904_borel_eval_bound f _) ht

/-- Graph node BNC09-04, : pointwise
bounds prove an operator norm bound on the Borel supremum carrier. -/
theorem bnc0904_borel_opNorm {uEdge η : ℝ}
    (A : QuadrantBorel uEdge η →L[ℝ] QuadrantBorel uEdge η) {K : ℝ} (hK : 0 ≤ K)
    (hA : ∀ f p, |(A f).val p| ≤ K*‖f‖) : ‖A‖ ≤ K := by
  apply A.opNorm_le_bound hK
  intro f
  exact lp.norm_le_of_forall_le (mul_nonneg hK (norm_nonneg f)) (hA f)

end CriticalCollapse.Bnc04e
