module

public import CriticalCollapse.Proofs.GT03.ConstraintPropagation
import CriticalCollapse.Proofs.Model2.Displays

/-!
Ray-u on the closed zero edge and integration of its leading term and error.
The proof replays the calculations in RrChainE/RayU, RayTrace, RayIntegration
and ZeroEdgeRadius, with the final logarithmic weight from Rrx294.
-/

@[expose] public section

namespace CriticalCollapse.Cond

open Set MeasureTheory DoubleNull

/-- Graph node RM61-omega (EXTE-CLOSE §6.1): Ray u gives the exact
logarithmic derivative of N = (Omega squared) inverse times minus r_u.
All derivatives are the frozen within-domain derivatives of the solution. -/
private theorem rm61omega_rayU {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution k Λ D Ω r φ)
    {p : ℝ × ℝ} (hp : p ∈ D) (hru : partialU D r p < 0) :
    partialU D (fun q => Real.log ((Ω q)⁻¹ * (-partialU D r q))) p =
      r p * (partialU D φ p)^2 / (-partialU D r p) := by
  have hD := hsol.2.1
  have hΩ : ContDiffOn ℝ 1 Ω D :=
    hsol.2.2.1.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hr : ContDiffOn ℝ 2 r D :=
    hsol.2.2.2.1.of_le (by have hk := hsol.1; norm_cast at hk ⊢; omega)
  have hΩp := hsol.2.2.2.2.2.1 p hp
  have dΩ := hΩ.differentiableOn (by norm_num) p hp
  have dru := differentiableWithinAt_partialU hr hD hp
  have dprod := (dΩ.inv hΩp.ne').mul dru
  have hN : 0 < (Ω p)⁻¹ * (-partialU D r p) :=
    mul_pos (inv_pos.mpr hΩp) (neg_pos.mpr hru)
  have dN : DifferentiableWithinAt ℝ
      (fun q => (Ω q)⁻¹ * (-partialU D r q)) D p :=
    (dΩ.inv hΩp.ne').mul dru.neg
  rw [GT03.partialU_log (hD p hp) dN hN.ne']
  have heq : (fun q => (Ω q)⁻¹ * (-partialU D r q)) =
      (fun q => (-1 : ℝ) * ((Ω q)⁻¹ * partialU D r q)) := by
    funext q
    ring
  have hderiv : partialU D (fun q => (Ω q)⁻¹ * (-partialU D r q)) p =
      (Ω p)⁻¹ * r p * (partialU D φ p)^2 := by
    rw [heq, GT03.partialU_const_mul (g := fun q => (Ω q)⁻¹ * partialU D r q)
      (-1) (hD p hp) dprod]
    have hSystem := (Model2.pDoubleNullSystem_iff.mp hsol).2.2.2.2.2.2 p hp
    have h := (Model2.doubleNullSystemAt_iff.mp hSystem).2.2.2.1
    rw [h]
    ring
  rw [hderiv]
  field_simp [hΩp.ne', hru.ne]

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, conclusion): the lapse
logarithm is recovered exactly from the two Ray-u variables and the
incoming-radius ratio. Positivity is inherited from the source solution. -/
theorem rm61omega_logIdentity {Ω ΩE ru ruE : ℝ}
    (hΩ : 0 < Ω) (hΩE : 0 < ΩE) (hru : ru < 0) (hruE : ruE < 0) :
    Real.log ΩE - Real.log Ω = Real.log (ruE / ru) -
      (Real.log (ΩE⁻¹ * (-ruE)) - Real.log (Ω⁻¹ * (-ru))) := by
  have hratio : ruE / ru = (-ruE) / (-ru) := by ring
  rw [hratio, Real.log_div (neg_ne_zero.mpr hruE.ne) (neg_ne_zero.mpr hru.ne),
    Real.log_mul (inv_ne_zero hΩE.ne') (neg_ne_zero.mpr hruE.ne),
    Real.log_mul (inv_ne_zero hΩ.ne') (neg_ne_zero.mpr hru.ne),
    Real.log_inv, Real.log_inv]
  ring

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, Identity and Cancellation):
integrate the source Ray-u difference after subtracting its leading logarithm.
The derivative is taken within the full closed incoming interval. -/
private theorem rm61omega_integratedCancellation {a b kappa : ℝ} {delta err : ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt delta (kappa/x + err x) (Icc a b) x)
    (hint : IntervalIntegrable err MeasureTheory.volume a b) :
    delta a - kappa * Real.log |a| = delta b - kappa * Real.log |b| -
      ∫ x in a..b, err x := by
  have hdiff : ∀ x ∈ Icc a b, HasDerivWithinAt
      (fun y => delta y - kappa * Real.log |y|) (err x) (Icc a b) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_lt (lt_of_le_of_lt hx.2 hb)
    have hlog : HasDerivWithinAt (fun y : ℝ => Real.log |y|) x⁻¹ (Icc a b) x := by
      simpa only [Real.log_abs] using (Real.hasDerivAt_log hx0).hasDerivWithinAt
    convert (hd x hx).sub (hlog.const_mul kappa) using 1
    simp only [div_eq_mul_inv]
    ring
  have hcont : ContinuousOn (fun y => delta y - kappa * Real.log |y|) (Icc a b) :=
    fun x hx => (hdiff x hx).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
    (fun x hx => (hdiff x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)) hint
  linarith

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, Identity): Ray u
on the frozen solution carrier restricts to the exact logarithmic ODE
on any closed incoming zero-edge segment, including both endpoints. -/
private theorem rm61omega_zeroEdgeDerivative {Λ a b x : ℝ} {D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hline : ∀ y ∈ Icc a b, (y,0) ∈ D) (hx : x ∈ Icc a b)
    (hru : partialU D r (x,0) < 0) :
    HasDerivWithinAt
      (fun y => Real.log ((Ω (y,0))⁻¹ * (-partialU D r (y,0))))
      (r (x,0)*(partialU D φ (x,0))^2/(-partialU D r (x,0))) (Icc a b) x := by
  have hp := hline x hx
  have hΩp := hsol.2.2.2.2.2.1 _ hp
  have hΩ := hsol.2.2.1.differentiableOn (by norm_num) _ hp
  have hr := differentiableWithinAt_partialU
    (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1 hp
  have hN : 0 < (Ω (x,0))⁻¹ * (-partialU D r (x,0)) :=
    mul_pos (inv_pos.mpr hΩp) (neg_pos.mpr hru)
  have hf : DifferentiableWithinAt ℝ
      (fun q => Real.log ((Ω q)⁻¹ * (-partialU D r q))) D (x,0) :=
    ((hΩ.inv hΩp.ne').mul hr.neg).log hN.ne'
  have hpath : HasDerivWithinAt (fun y : ℝ => ((y,0) : ℝ × ℝ))
      (1,0) (Icc a b) x := by
    simpa using (hasDerivWithinAt_id x (Icc a b)).prodMk
      (hasDerivWithinAt_const x (Icc a b) (0 : ℝ))
  have H : HasDerivWithinAt
      (fun y => Real.log ((Ω (y,0))⁻¹ * (-partialU D r (y,0))))
      (partialU D (fun q => Real.log ((Ω q)⁻¹ * (-partialU D r q))) (x,0))
      (Icc a b) x := by
    simpa only [partialU,Function.comp_def] using
      hf.hasFDerivWithinAt.comp_hasDerivWithinAt x hpath hline
  rwa [rm61omega_rayU hsol hp hru] at H

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, Integrand): the two
actual Ray-u logarithms have derivative exactly equal to the difference
of their source quotients. Both charts retain their own frozen domains. -/
theorem rm61omega_zeroEdgeDifference {Λ a b x : ℝ} {D DE : Set (ℝ × ℝ)}
    {Ω r φ ΩE rE φE : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hsolE : IsDoubleNullSolution 3 Λ DE ΩE rE φE)
    (hline : ∀ y ∈ Icc a b, (y,0) ∈ D)
    (hlineE : ∀ y ∈ Icc a b, (y,0) ∈ DE)
    (hx : x ∈ Icc a b) (hru : partialU D r (x,0) < 0)
    (hruE : partialU DE rE (x,0) < 0) :
    HasDerivWithinAt
      (fun y => Real.log ((ΩE (y,0))⁻¹ * (-partialU DE rE (y,0)))-
        Real.log ((Ω (y,0))⁻¹ * (-partialU D r (y,0))))
      (rE (x,0)*(partialU DE φE (x,0))^2/(-partialU DE rE (x,0))-
        r (x,0)*(partialU D φ (x,0))^2/(-partialU D r (x,0))) (Icc a b) x :=
  (rm61omega_zeroEdgeDerivative hsolE hlineE hx hruE).sub
    (rm61omega_zeroEdgeDerivative hsol hline hx hru)

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, Integrand): the exact
integral of the source error weight on a closed negative incoming interval.
The positive exponent rho is 2-alpha-eta in the application. -/
private theorem rm61omega_integralPower {a b rho : ℝ}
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

/-- Integrating a remainder with positive exponent `rho` gives a bound
of `M * eps / rho` on any closed incoming interval in `[-1, 0)`. -/
private theorem rm61omega_integralError {a b rho M eps : ℝ} {err : ℝ → ℝ}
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

/-- Integrate Ray u using the prescribed corner value, then control the
lapse difference by the integral remainder and radius ratio. -/
theorem rm61omega_rayRemainder {a b eps c rho M B : ℝ}
    {delta ratio err : ℝ → ℝ}
    (hab : a ≤ b) (hb : b < 0) (ha1 : -1 ≤ a)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) (hc : c^2 ≤ 1)
    (hrho : 0 < rho) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt delta
      (eps*c^2*(2-eps)/x+err x) (Icc a b) x)
    (hint : IntervalIntegrable err volume a b)
    (herr : ∀ x ∈ Icc a b, |err x| ≤ M*eps*|x|^(rho-1))
    (hcorner : delta b = eps*c^2*(2-eps)*Real.log |b|+ratio b)
    (hratio : ∀ x ∈ Icc a b, |ratio x| ≤ B*eps) :
    delta a = eps*c^2*(2-eps)*Real.log |a|+ratio b-∫ x in a..b, err x ∧
    |ratio a-delta a| ≤ (2+2*B+M/rho)*eps*(1+Real.log (1/|a|)) := by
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
  exact ⟨hcancel, hmain⟩

/-- Integrate the incoming-radius derivative difference from the matched
corner to obtain the radius error with one additional power of `|u|`. -/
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

/-- Graph node RR-P, item P3(i):
the sharp logarithm-versus-power constant, valid on the source positive interval. -/
private theorem rrP_logPower {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    Real.log (1 / x) ≤ (Real.exp 1 * t)⁻¹ * x ^ (-t) := by
  have h := Real.add_one_le_exp (t * Real.log (1 / x) - 1)
  have heq : Real.exp (t * Real.log (1 / x) - 1) = x ^ (-t) / Real.exp 1 := by
    rw [Real.exp_sub, Real.rpow_def_of_pos hx, Real.log_div one_ne_zero hx.ne', Real.log_one]
    congr 2
    ring
  rw [heq] at h
  have hmul : t * Real.log (1 / x) ≤ x ^ (-t) / Real.exp 1 := by linarith
  have hg : Real.log (1 / x) ≤ (x ^ (-t) / Real.exp 1) / t := by
    exact (le_div_iff₀ ht).2 (by nlinarith only [hmul])
  convert hg using 1
  field_simp

/-- Graph node RM61-omega: the remaining
logarithmic loss is absorbed into the source eta power with its explicit coefficient. -/
theorem rm61omega_logWeight {U eta eps C : ℝ} (hU : 0 < U) (hU1 : U ≤ 1)
    (heta : 0 < eta) (heps : 0 ≤ eps) (hC : 0 ≤ C) :
    C * eps * (1 + Real.log (1 / U)) ≤
      C * (1 + (Real.exp 1 * eta)⁻¹) * eps * U ^ (-eta) := by
  have hp : 1 ≤ U ^ (-eta) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hU hU1 (by linarith)
  have hl := rrP_logPower hU heta
  have hsum : 1 + Real.log (1 / U) ≤ (1 + (Real.exp 1 * eta)⁻¹) * U ^ (-eta) := by
    nlinarith
  have h := mul_le_mul_of_nonneg_left hsum (mul_nonneg hC heps)
  nlinarith

end CriticalCollapse.Cond
