module

public import CriticalCollapse.Proofs.Upg277.H4RiiKernel

@[expose] public section
namespace CriticalCollapse.Upg277
open Set MeasureTheory

/-- Graph node H4-RII#exponent-bookkeeping, upper-end integration
: for a>-1 and c<=0, a monomial's U integral
has the source fixed-u factor U^(a+1) and exponent b+gamma*c. All
coefficients are fixed before the actual cone coordinates U,W,V. -/
theorem h4Rii_positive_monomial_bound (a b c γ c0 : ℝ)
    (ha : -1 < a) (hc : c ≤ 0) (hc0 : 0 < c0) :
    ∀ U W V : ℝ, 0 < V → c0*V^γ ≤ W → W ≤ U →
      V^b*W^c*(∫ x in W..U, x^a) ≤
        (c0^c/(a+1))*U^(a+1)*V^(b+γ*c) := by
  intro U W V hV hcurve hWU
  have hbase : 0 < c0*V^γ := by positivity
  have hW := hbase.trans_le hcurve
  have hU : 0 < U := hW.trans_le hWU
  have ha1 : 0 < a+1 := by linarith only [ha]
  have hi : (∫ x in W..U, x^a) ≤ U^(a+1)/(a+1) := by
    rw [integral_rpow (Or.inl ha)]
    exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg hW.le _)) ha1.le
  have hw := Real.rpow_le_rpow_of_nonpos hbase hcurve hc
  rw [Real.mul_rpow hc0.le (Real.rpow_nonneg hV.le _),← Real.rpow_mul hV.le] at hw
  calc _ ≤ V^b*W^c*(U^(a+1)/(a+1)) := mul_le_mul_of_nonneg_left hi (by positivity)
       _ ≤ V^b*(c0^c*V^(γ*c))*(U^(a+1)/(a+1)) := by gcongr
       _ = (c0^c/(a+1))*U^(a+1)*V^(b+γ*c) := by rw [Real.rpow_add hV]; ring

/-- Graph node H4-RII#exponent-bookkeeping, lower-end integration
: for a<-1 and c<=0 the lower C-curve endpoint
produces exactly exponent b+gamma*(c+a+1), with no fixed-u factor.
The coefficient uses only the source curve comparability and exponents. -/
theorem h4Rii_negative_monomial_bound (a b c γ c0 : ℝ)
    (ha : a < -1) (hc : c ≤ 0) (hc0 : 0 < c0) :
    ∀ U W V : ℝ, 0 < V → c0*V^γ ≤ W → W ≤ U →
      V^b*W^c*(∫ x in W..U, x^a) ≤
        (c0^(c+a+1)/(-a-1))*V^(b+γ*(c+a+1)) := by
  intro U W V hV hcurve hWU
  have hbase : 0 < c0*V^γ := by positivity
  have hW := hbase.trans_le hcurve
  have hU : 0 < U := hW.trans_le hWU
  have hk : 0 < -a-1 := by linarith only [ha]
  have hexp : a+1+(-a-1)=0 := by ring
  have hi := RiiX2.l94K_innerPower (e := a) (κ := -a-1) hk (by rw [hexp]) hW hWU
  have hi' : (∫ x in W..U, x^a) ≤ W^(a+1)/(-a-1) := by
    rw [hexp,Real.rpow_zero,one_mul,show -(-a-1)=a+1 by ring] at hi
    exact hi
  have hc' : c+a+1 ≤ 0 := by linarith only [ha,hc]
  have hw := Real.rpow_le_rpow_of_nonpos hbase hcurve hc'
  rw [Real.mul_rpow hc0.le (Real.rpow_nonneg hV.le _),← Real.rpow_mul hV.le] at hw
  calc _ ≤ V^b*W^c*(W^(a+1)/(-a-1)) := mul_le_mul_of_nonneg_left hi' (by positivity)
       _ = V^b*W^(c+a+1)/(-a-1) := by rw [show c+a+1=c+(a+1) by ring,Real.rpow_add hW c (a+1)]; ring
       _ ≤ V^b*(c0^(c+a+1)*V^(γ*(c+a+1)))/(-a-1) := by gcongr
       _ = (c0^(c+a+1)/(-a-1))*V^(b+γ*(c+a+1)) := by rw [Real.rpow_add hV]; ring

end CriticalCollapse.Upg277
