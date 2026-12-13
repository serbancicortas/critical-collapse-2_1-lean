module

public import CriticalCollapse.Proofs.BpChainB.LogarithmicWeights
public import CriticalCollapse.Proofs.BpChainB.TermIIIPowers
public import CriticalCollapse.Proofs.BpChainB.PowerIntegrals

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-b#terms,: the Piece A
logarithmic/power estimate, with P1/P3 at the fixed target height. Keeping
s fixed during integration gives denominator 2p+5 >= 9, a stronger bound
than the source's 8.9 denominator. -/
theorem termIIA_integrated_weight {p : ℕ} (hp : 2 ≤ p) {v U z s : ℝ}
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hU : 0 < U) (hz : 0 < z)
    (hzU : z ≤ U) (hs : 0 ≤ s) (hP1 : v^p ≤ z)
    (hP3 : v^(1/(10*p) : ℝ)*s ≤ 1) :
    s^2*Real.log (U/z)*(∫ t in (0 : ℝ)..v, t^(2*p+4)) ≤
      (1/9 : ℝ)*(max 0 (Real.log U)+p)*v^3*v^(2*p+3/2 : ℝ) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hlog0 : 0 ≤ Real.log (U/z) := Real.log_nonneg ((one_le_div hz).mpr hzU)
  have hden := integral_power_le_denominator (n := 2*p+4) hv (by norm_num : (0 : ℝ)<9)
    (by push_cast; linarith only [hpR])
  have hi := mul_le_mul_of_nonneg_left hden (show 0 ≤ s^2*Real.log (U/z) by positivity)
  rcases eq_or_lt_of_le hv with rfl | hv
  · norm_num
  have ht : (1/(10*p) : ℝ) ≤ 1/20 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ)<10*p)).mpr
    linarith only [hpR]
  have hpow : v^(2*p+5)*s^2 ≤ v^(2*p+49/10 : ℝ) := by
    rw [← Real.rpow_natCast]
    apply source_p3_power hv.le hv1 hs (by positivity) (by positivity) ?_ hP3
    push_cast
    linarith only [ht]
  have hlog := source_logarithm_bound hU hz hv hP1
  have hlogPos : 0 ≤ max 0 (Real.log U)+p*Real.log (1/v) := hlog0.trans hlog
  have hprod := mul_le_mul hpow hlog hlog0 (Real.rpow_nonneg hv.le _)
  have hsplit : v^(2*p+49/10 : ℝ) = v^(2*p+3/2 : ℝ)*v^(17/5 : ℝ) := by
    rw [← Real.rpow_add hv]
    congr 1
    ring
  rw [hsplit] at hprod
  have hred := mul_le_mul_of_nonneg_left
    (termII_logarithmic_power (p := p) hv.le hv1 (le_max_left 0 (Real.log U)))
    (Real.rpow_nonneg hv.le (2*p+3/2 : ℝ))
  calc
    _ ≤ _ := hi
    _ = (1/9 : ℝ)*((v^(2*p+5)*s^2)*Real.log (U/z)) := by
      rw [show 2*p+4+1 = 2*p+5 by omega]
      ring
    _ ≤ (1/9 : ℝ)*(v^(2*p+49/10 : ℝ)*(max 0 (Real.log U)+p*Real.log (1/v))) := by
      gcongr
    _ ≤ (1/9 : ℝ)*(v^(2*p+3/2 : ℝ)*(v^3*(max 0 (Real.log U)+p))) := by
      rw [hsplit]
      have hm := mul_le_mul_of_nonneg_left hred (by norm_num : (0 : ℝ) ≤ 1/9)
      simpa only [mul_assoc] using hm
    _ = _ := by ring

/-- BP-PERT-b#terms,: integration of an
actual continuous Piece A density against the source logarithmic majorant.
The squared Cauchy-Schwarz/cone estimate is an analytic input to this helper,
not a named predecessor or a claim to have completed the graph node. -/
theorem termIIA_integrate_density {p : ℕ} (hp : 2 ≤ p)
    {v U z s C lam : ℝ} {F : ℝ → ℝ}
    (hv : 0 ≤ v) (hv1 : v ≤ 1) (hU : 0 < U) (hz : 0 < z) (hzU : z ≤ U)
    (hs : 0 ≤ s) (hC : 0 ≤ C) (hP1 : v^p ≤ z)
    (hP3 : v^(1/(10*p) : ℝ)*s ≤ 1)
    (hF : ContinuousOn F (Icc 0 v))
    (hbound : ∀ t ∈ Icc 0 v, F t ≤ C*lam^2*t^(2*p+4)*s^2*Real.log (U/z)) :
    (∫ t in (0 : ℝ)..v, F t) ≤
      (C/9)*(max 0 (Real.log U)+p)*v^3*(lam^2*v^(2*p+3/2 : ℝ)) := by
  have hc : ContinuousOn (fun t => C*lam^2*t^(2*p+4)*s^2*Real.log (U/z)) (Icc 0 v) := by fun_prop
  have hi := intervalIntegral.integral_mono_on hv (hF.intervalIntegrable_of_Icc (μ := volume) hv)
    (hc.intervalIntegrable_of_Icc (μ := volume) hv) hbound
  have heq : (∫ t in (0 : ℝ)..v, C*lam^2*t^(2*p+4)*s^2*Real.log (U/z)) =
      C*lam^2*(s^2*Real.log (U/z)*(∫ t in (0 : ℝ)..v, t^(2*p+4))) := by
    simp_rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]
    ring
  rw [heq] at hi
  have hw := mul_le_mul_of_nonneg_left
    (termIIA_integrated_weight hp hv hv1 hU hz hzU hs hP1 hP3)
    (show 0 ≤ C*lam^2 by positivity)
  exact hi.trans (by convert hw using 1 <;> ring)

end CriticalCollapse.BpChainB
