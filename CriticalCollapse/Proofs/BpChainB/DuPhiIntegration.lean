module

public import CriticalCollapse.Proofs.BpChainB.ThetaEnergy
public import CriticalCollapse.Proofs.BpChainB.DuPhiIntegrand

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-a#du-phi,:
BG3 implies the exact outgoing L1 scalar bound, including zero height. -/
theorem scalar_background_L1 {L z gamma v : ℝ} {theta : ℝ → ℝ}
    (hL : 0 ≤ L) (hz : 0 ≤ z) (hg : 0 ≤ gamma) (hv : 0 ≤ v)
    (hc : ContinuousOn theta (Icc 0 v))
    (hBG3 : (∫ t in (0 : ℝ)..v, theta t^2) ≤ 40000*L*v*z*gamma) :
    (∫ t in (0 : ℝ)..v, |theta t|) ≤ 200*Real.sqrt L*v*Real.sqrt (z*gamma) := by
  have hcs := interval_cross_energy hv hc (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc 0 v))
  simp only [abs_one,mul_one,one_pow,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hcs
  have h := mul_le_mul_of_nonneg_right hBG3 hv
  have hs : (200*Real.sqrt L*v*Real.sqrt (z*gamma))^2 = 40000*L*v^2*z*gamma := by
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hL,Real.sq_sqrt (mul_nonneg hz hg)]
    ring
  apply (sq_le_sq₀ (intervalIntegral.integral_nonneg hv (fun _ _ => abs_nonneg _)) (by positivity)).mp
  rw [hs]
  nlinarith only [hcs,h]

/-- BP-PERT-a#du-phi,:
the actual four-term scalar bound integrates against BG3 and K4.
Here D and Q are slice majorants for a1 and a4, supplied by those estimates. -/
theorem scalar_integrated_majorant {p : ℕ} {L z gamma v e lam D Q : ℝ}
    {F theta delta : ℝ → ℝ}
    (hL : 0 ≤ L) (hz : 0 < z) (hg : 0 ≤ gamma) (hv : 0 ≤ v)
    (he : 0 ≤ e) (hD : 0 ≤ D) (hQ : 0 ≤ Q)
    (hFc : ContinuousOn F (Icc 0 v)) (htc : ContinuousOn theta (Icc 0 v))
    (hdc : ContinuousOn delta (Icc 0 v))
    (hBG3 : (∫ t in (0 : ℝ)..v, theta t^2) ≤ 40000*L*v*z*gamma)
    (hK4 : (∫ t in (0 : ℝ)..v, |delta t|) ≤ 10*|lam| *v^(p+1)/e)
    (hbound : ∀ t ∈ Icc 0 v, |F t| ≤
      (e/z)*|delta t|+|theta t| *((2*e/z^2)*(v*D)+(e/z)*Q+(2/z)*D))
    (he0 : e ≠ 0) :
    |∫ t in (0 : ℝ)..v, F t| ≤
      10*(|lam| *v^(p+1)/z)+
      (400*Real.sqrt L*v*Real.sqrt (z*gamma)/z*D)*(1+e*v/z)+
      200*Real.sqrt L*v*e*Real.sqrt (z*gamma)/z*Q := by
  let C := (2*e/z^2)*(v*D)+(e/z)*Q+(2/z)*D
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hi := intervalIntegral.integral_mono_on hv
    (hFc.abs.intervalIntegrable_of_Icc (μ := volume) hv)
    (((hdc.abs.const_mul (e/z)).add (htc.abs.mul_const C)).intervalIntegrable_of_Icc (μ := volume) hv) hbound
  dsimp only [Pi.add_apply] at hi
  rw [intervalIntegral.integral_add
    (hdc.abs.intervalIntegrable_of_Icc (μ := volume) hv |>.const_mul (e/z))
    (htc.abs.intervalIntegrable_of_Icc (μ := volume) hv |>.mul_const C),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const] at hi
  have h1 := mul_le_mul_of_nonneg_left hK4 (div_nonneg he hz.le)
  have h2 := mul_le_mul_of_nonneg_right (scalar_background_L1 hL hz.le hg hv htc hBG3) hC
  have habs := intervalIntegral.abs_integral_le_integral_abs (f := F) (μ := volume) hv
  calc
    _ ≤ _ := habs.trans hi
    _ ≤ (e/z)*(10*|lam| *v^(p+1)/e)+(200*Real.sqrt L*v*Real.sqrt (z*gamma))*C := add_le_add h1 h2
    _ = _ := by dsimp [C]; field_simp; ring

end CriticalCollapse.BpChainB
