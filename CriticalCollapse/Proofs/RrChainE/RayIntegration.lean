module

public import CriticalCollapse.Proofs.RrChainE.RayU

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, Integrand): the exact
integral of the source error weight on a closed negative incoming interval.
The positive exponent rho is 2-alpha-eta in the application. -/
theorem rm61omega_integralPower {a b rho : ℝ}
    (hab : a ≤ b) (hb : b < 0) (hrho : 0 < rho) :
    (∫ x in a..b, |x|^(rho-1)) = (|a|^rho-|b|^rho)/rho := by
  have hd : ∀ x ∈ Icc a b, HasDerivAt (fun y : ℝ => -(|y|^rho)/rho)
      (|x|^(rho-1)) x := by
    intro x hx
    have hx0 : x < 0 := hx.2.trans_lt hb
    have hh := (((hasDerivAt_abs_neg hx0).rpow_const (p := rho)
      (Or.inl (abs_pos.mpr hx0.ne).ne')).neg).div_const rho
    convert hh using 1
    field_simp [hrho.ne']
  have hc : ContinuousOn (fun x : ℝ => |x|^(rho-1)) (Icc a b) :=
    continuous_abs.continuousOn.rpow_const (fun x hx =>
      Or.inl (abs_pos.mpr (hx.2.trans_lt hb).ne).ne')
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x ⟨hx.1.le,hx.2.le⟩) (hc.intervalIntegrable_of_Icc hab)
  exact h.trans (by ring)

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, Integrand): an error
bounded by M epsilon |u|^(rho-1) has an epsilon-uniform integral bound.
There is no inverse-cutoff logarithm in this remainder estimate. -/
theorem rm61omega_integralError {a b rho M eps : ℝ} {err : ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0) (ha1 : -1 ≤ a)
    (hrho : 0 < rho) (hM : 0 ≤ M) (he : 0 ≤ eps)
    (herr : ∀ x ∈ Icc a b, |err x| ≤ M*eps*|x|^(rho-1)) :
    |∫ x in a..b, err x| ≤ M*eps/rho := by
  have hc : ContinuousOn (fun x : ℝ => |x|^(rho-1)) (Icc a b) :=
    continuous_abs.continuousOn.rpow_const (fun x hx =>
      Or.inl (abs_pos.mpr (hx.2.trans_lt hb).ne).ne')
  have hbound := intervalIntegral.norm_integral_le_of_norm_le (f := err) (μ := volume) hab
    (Filter.Eventually.of_forall (fun x hx => by
      simpa only [Real.norm_eq_abs] using herr x ⟨hx.1.le,hx.2⟩))
    ((hc.const_mul (M*eps)).intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_const_mul,rm61omega_integralPower hab hb hrho,
    Real.norm_eq_abs] at hbound
  have ha : a < 0 := hab.trans_lt hb
  have hpow : |a|^rho ≤ 1 := Real.rpow_le_one (abs_nonneg a)
    (by rw [abs_of_neg ha]; linarith only [ha1]) hrho.le
  have hnon := Real.rpow_nonneg (abs_nonneg b) rho
  calc
    _ ≤ M*eps*((|a|^rho-|b|^rho)/rho) := hbound
    _ ≤ M*eps*(1/rho) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM he)
      exact (div_le_div_iff_of_pos_right hrho).mpr (by linarith only [hpow,hnon])
    _ = _ := by ring

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, Cancellation and Conclusion):
integrating Ray u yields the exact cutoff-log cancellation and both the
logarithmic and eta-power estimates, from the local integrand and radius
ratio bounds. This is an analytic assembly lemma; its inputs must still
be derived from the full BD/background/corner source conclusions. -/
theorem rm61omega_rayRemainder {a b eps c rho M B eta : ℝ}
    {delta ratio err : ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0) (ha1 : -1 ≤ a)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (hc : c^2 ≤ 1)
    (hrho : 0 < rho) (hM : 0 ≤ M) (hB : 0 ≤ B) (heta : 0 < eta)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt delta
      (eps*c^2*(2-eps)/x+err x) (Icc a b) x)
    (hint : IntervalIntegrable err volume a b)
    (herr : ∀ x ∈ Icc a b, |err x| ≤ M*eps*|x|^(rho-1))
    (hcorner : delta b = eps*c^2*(2-eps)*Real.log |b|+ratio b)
    (hratio : ∀ x ∈ Icc a b, |ratio x| ≤ B*eps) :
    delta a = eps*c^2*(2-eps)*Real.log |a|+ratio b-∫ x in a..b, err x ∧
    |ratio a-delta a| ≤ (2+2*B+M/rho)*eps*(1+Real.log (1/|a|)) ∧
    |ratio a-delta a| ≤
      (2+2*B+M/rho)*(1+(Real.exp 1*eta)⁻¹)*eps*|a|^(-eta) := by
  have hidentity := rm61omega_integratedCancellation hab hb hd hint
  rw [hcorner] at hidentity
  have hcancel : delta a = eps*c^2*(2-eps)*Real.log |a|+ratio b-∫ x in a..b, err x := by
    linarith only [hidentity]
  have herror := rm61omega_integralError hab hb ha1 hrho hM he0 herr
  have hra := hratio a (left_mem_Icc.mpr hab)
  have hrb := hratio b (right_mem_Icc.mpr hab)
  have ha : a < 0 := hab.trans_lt hb
  have hU : 0 < |a| := abs_pos.mpr ha.ne
  have hU1 : |a| ≤ 1 := by rw [abs_of_neg ha]; linarith only [ha1]
  have hlog : |Real.log (|a|)| = Real.log (1/|a|) := by
    rw [abs_of_nonpos (Real.log_nonpos hU.le hU1),
      Real.log_div one_ne_zero hU.ne',Real.log_one]
    ring
  have hl0 : 0 ≤ Real.log (1/|a|) := by rw [← hlog]; positivity
  have hk0 : 0 ≤ eps*c^2*(2-eps) :=
    mul_nonneg (mul_nonneg he0 (sq_nonneg c)) (by linarith only [he1])
  have hk : eps*c^2*(2-eps) ≤ 2*eps := by
    have hh := mul_le_mul_of_nonneg_left hc (mul_nonneg he0 (show 0 ≤ 2-eps by linarith))
    nlinarith only [hh,sq_nonneg eps]
  have hlead : |eps*c^2*(2-eps)*Real.log (|a|)| ≤ 2*eps*Real.log (1/|a|) := by
    rw [abs_mul,abs_of_nonneg hk0,hlog]
    exact mul_le_mul_of_nonneg_right hk hl0
  have htriangle := abs_add_le (eps*c^2*(2-eps)*Real.log |a|+ratio b)
    (-(∫ x in a..b, err x))
  have htriangle2 := abs_add_le (eps*c^2*(2-eps)*Real.log |a|) (ratio b)
  have htri3 := abs_sub (ratio a) (delta a)
  rw [abs_neg] at htriangle
  have hmain : |ratio a-delta a| ≤ (2+2*B+M/rho)*eps*(1+Real.log (1/|a|)) := by
    rw [hcancel] at htri3 ⊢
    simp only [sub_eq_add_neg] at htri3 htriangle htriangle2 hlead ⊢
    have hp := mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2*B+M/rho) he0) hl0
    have herror' : |∫ x in a..b, err x| ≤ (M/rho)*eps := by
      convert herror using 1; ring
    calc
      _ ≤ B*eps+(2*eps*Real.log (1/|a|)+B*eps)+(M/rho)*eps := by
        linarith only [htri3,htriangle,htriangle2,herror',hra,hrb,hlead]
      _ ≤ _ := by nlinarith only [hp,he0]
  exact ⟨hcancel,hmain,rm61omega_logPower (by positivity) heta _ _ _ hU hU1 he0 hmain⟩

end CriticalCollapse.RrChainE
