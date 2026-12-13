module

public import CriticalCollapse.Proofs.RrChainE.RayIntegration

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

/-- Graph nodes RM61 and RM61-omega (EXTE-CLOSE §3.2, C0-r):
the incoming-radius derivative difference and exact corner radius matching
give the cubic source radius difference. All endpoint derivatives are
within the closed incoming interval; the coefficient is uniform in epsilon. -/
theorem rm61_radiusFromIncoming {a b B eps eta : ℝ} {r rE d dE : ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0) (hB : 0 ≤ B) (he : 0 ≤ eps) (heta : eta ≤ 1)
    (hr : ∀ x ∈ Icc a b, HasDerivWithinAt r (d x) (Icc a b) x)
    (hrE : ∀ x ∈ Icc a b, HasDerivWithinAt rE (dE x) (Icc a b) x)
    (hd : ContinuousOn d (Icc a b)) (hdE : ContinuousOn dE (Icc a b))
    (hcorner : rE b = r b)
    (hdiff : ∀ x ∈ Icc a b, |dE x-d x| ≤ B*eps*|x|^(2-eta)) :
    |rE a-r a| ≤ B*eps*|a|^(3-eta) := by
  have hcont : ContinuousOn (fun x => rE x-r x) (Icc a b) :=
    fun x hx => ((hrE x hx).sub (hr x hx)).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
    (fun x hx => ((hrE x ⟨hx.1.le,hx.2.le⟩).sub
      (hr x ⟨hx.1.le,hx.2.le⟩)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    ((hdE.sub hd).intervalIntegrable_of_Icc hab)
  rw [hcorner,sub_self,zero_sub] at hFTC
  have hrho : 0 < 3-eta := by linarith only [heta]
  have hc : ContinuousOn (fun x : ℝ => |x|^(2-eta)) (Icc a b) :=
    continuous_abs.continuousOn.rpow_const
      (fun x hx => Or.inl (abs_pos.mpr (hx.2.trans_lt hb).ne).ne')
  have hInt := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun x => dE x-d x) (μ := volume) hab
    (Filter.Eventually.of_forall (fun x hx => by
      simpa only [Real.norm_eq_abs] using hdiff x ⟨hx.1.le,hx.2⟩))
    ((hc.const_mul (B*eps)).intervalIntegrable_of_Icc hab)
  rw [Real.norm_eq_abs,hFTC,abs_neg,intervalIntegral.integral_const_mul] at hInt
  have hpow := rm61omega_integralPower hab hb hrho
  have heq : (3-eta)-1 = 2-eta := by ring
  rw [heq] at hpow
  rw [hpow] at hInt
  calc
    _ ≤ B*eps*((|a|^(3-eta)-|b|^(3-eta))/(3-eta)) := hInt
    _ ≤ B*eps*(|a|^(3-eta)/(3-eta)) := by gcongr; exact sub_le_self _ (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hB he)
      exact div_le_self (by positivity) (by linarith only [heta])

end CriticalCollapse.RrChainE
