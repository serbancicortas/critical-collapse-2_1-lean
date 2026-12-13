module

public import CriticalCollapse.Proofs.Ext.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-LOC#gronwall-linearisation,:
the actual scalar Grönwall implication after the source linearisation has been
established. This helper does not claim the still-open linearisation of R1-R6. -/
theorem bpPertLoc_gronwall_step (p : ℕ) {C lam sigma : ℝ}
    (hC : 0 ≤ C) {Z : ℝ → ℝ} (hZ : ContinuousOn Z (Icc 0 sigma))
    (hlinear : ∀ v ∈ Icc 0 sigma,
      Z v ≤ C * ∫ t in (0 : ℝ)..v, (|lam| * t ^ p + Z t)) :
    ∀ v ∈ Icc 0 sigma,
      Z v ≤ C * |lam| * v ^ (p + 1) * Real.exp (C * v) / (p + 1) := by
  let a : ℝ → ℝ := fun v => C * |lam| * v ^ (p + 1) / (p + 1)
  have ha : ContinuousOn a (Icc 0 sigma) := by dsimp [a]; fun_prop
  have hamono : MonotoneOn a (Icc 0 sigma) := by
    intro v hv w hw hvw
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.1 hvw _) (by positivity)
  have hineq : ∀ v ∈ Icc 0 sigma,
      Z v ≤ a v + ∫ t in (0 : ℝ)..v, C * Z t := by
    intro v hv
    have hzi : IntervalIntegrable Z volume 0 v :=
      (hZ.mono (Icc_subset_Icc_right hv.2)).intervalIntegrable_of_Icc hv.1
    have hpi : IntervalIntegrable (fun t : ℝ => |lam| * t ^ p) volume 0 v :=
      (show Continuous (fun t : ℝ => |lam| * t ^ p) by fun_prop).intervalIntegrable _ _
    have h := hlinear v hv
    rw [intervalIntegral.integral_add hpi hzi,
      intervalIntegral.integral_const_mul, integral_pow] at h
    simp only [zero_pow (Nat.succ_ne_zero p), sub_zero] at h
    simpa only [a, intervalIntegral.integral_const_mul, mul_add, mul_div_assoc, mul_assoc] using h
  have hmain := Ext.gronwall_integral_of_monotoneOn hZ ha hamono continuousOn_const
    (fun _ _ => hC) hineq
  intro v hv
  have h := hmain v hv
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  simpa only [a, div_mul_eq_mul_div, mul_comm v C] using h

end CriticalCollapse.BpChainB
