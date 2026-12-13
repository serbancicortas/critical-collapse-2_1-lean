module

public import CriticalCollapse.Proofs.BpChainB.InitialData
public import CriticalCollapse.Proofs.BpChainB.LinearisationAlgebra

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/--: integrate a monomial with the source
lower bound on its denominator. This includes the zero-height endpoint. -/
theorem integral_power_le_denominator {v k : ℝ} {n : ℕ}
    (hv : 0 ≤ v) (hk : 0 < k) (hn : k ≤ (n : ℝ) + 1) :
    (∫ t in (0 : ℝ)..v, t ^ n) ≤ v ^ (n + 1) / k := by
  rw [integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero n), sub_zero]
  exact div_le_div_of_nonneg_left (pow_nonneg hv _) hk hn

/--: the three monomial integrals in the
six-term radius estimate, with the exact p>=2 denominator bounds. -/
theorem integral_radius_powers {p : ℕ} (hp : 2 ≤ p) {v : ℝ} (hv : 0 ≤ v) :
    (∫ t in (0 : ℝ)..v, t ^ (p+2)) ≤ v ^ (p+3) / 5 ∧
    (∫ t in (0 : ℝ)..v, t ^ (2*p+2)) ≤ v ^ (2*p+3) / 7 ∧
    (∫ t in (0 : ℝ)..v, t ^ (p+1)) ≤ v ^ (p+2) / 4 ∧
    (∫ t in (0 : ℝ)..v, t ^ (2*p+1)) ≤ v ^ (2*p+2) / 6 := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    apply integral_power_le_denominator hv (by norm_num)
    push_cast
    linarith only [hpR]

/--: a polynomial majorant for an actual
continuous integrand integrates with all four source denominators retained. -/
theorem integral_six_terms {p : ℕ} (hp : 2 ≤ p) {v a b c d e f : ℝ}
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 v))
    (hbound : ∀ t ∈ Icc 0 v, |F t| ≤
      a*t^(p+2)+b*t^(2*p+2)+c*t^(p+1)+d*t^(2*p+1)+e*t^(p+1)+f*t^(2*p+1)) :
    |∫ t in (0 : ℝ)..v, F t| ≤
      a*v^(p+3)/5+b*v^(2*p+3)/7+c*v^(p+2)/4+
        d*v^(2*p+2)/6+e*v^(p+2)/4+f*v^(2*p+2)/6 := by
  have hpow (n : ℕ) : IntervalIntegrable (fun t : ℝ => t^n) volume 0 v :=
    (continuous_pow n).intervalIntegrable 0 v
  have hi := intervalIntegral.integral_mono_on hv (hF.abs.intervalIntegrable_of_Icc hv)
    ((((((hpow (p+2)).const_mul a).add ((hpow (2*p+2)).const_mul b)).add
      ((hpow (p+1)).const_mul c)).add ((hpow (2*p+1)).const_mul d)).add
      ((hpow (p+1)).const_mul e) |>.add ((hpow (2*p+1)).const_mul f)) hbound
  have ia := (hpow (p+2)).const_mul a
  have ib := (hpow (2*p+2)).const_mul b
  have ic := (hpow (p+1)).const_mul c
  have id := (hpow (2*p+1)).const_mul d
  have ie := (hpow (p+1)).const_mul e
  have iff := (hpow (2*p+1)).const_mul f
  rw [intervalIntegral.integral_add ((((ia.add ib).add ic).add id).add ie) iff,
    intervalIntegral.integral_add (((ia.add ib).add ic).add id) ie,
    intervalIntegral.integral_add ((ia.add ib).add ic) id,
    intervalIntegral.integral_add (ia.add ib) ic,
    intervalIntegral.integral_add ia ib] at hi
  simp only [intervalIntegral.integral_const_mul] at hi
  obtain ⟨h1,h2,h3,h4⟩ := integral_radius_powers hp hv
  have h1' := mul_le_mul_of_nonneg_left h1 ha
  have h2' := mul_le_mul_of_nonneg_left h2 hb
  have h3' := mul_le_mul_of_nonneg_left h3 hc
  have h4' := mul_le_mul_of_nonneg_left h4 hd
  have h5' := mul_le_mul_of_nonneg_left h3 he
  have h6' := mul_le_mul_of_nonneg_left h4 hf
  have habs := intervalIntegral.abs_integral_le_integral_abs (f := F) (μ := volume) hv
  linarith only [hi,habs,h1',h2',h3',h4',h5',h6']

end CriticalCollapse.BpChainB
