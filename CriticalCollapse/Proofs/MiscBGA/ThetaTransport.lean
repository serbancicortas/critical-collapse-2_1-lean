module

public import CriticalCollapse.Proofs.MiscBGA.ThetaIntegral

@[expose] public section
namespace CriticalCollapse.MiscBGA
open Set MeasureTheory

private theorem theta_powerLog_integrable {a U : ℝ} (ha : 0 < a) (haU : a ≤ U)
    (p : ℝ) : IntervalIntegrable (fun s => s^p*thetaEll s) volume a U := by
  have hne : ∀ x ∈ uIcc a U, x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le haU] at hx
    exact (ha.trans_le hx.1).ne'
  apply ContinuousOn.intervalIntegrable
  have hr : ContinuousOn (fun s : ℝ => s^p) (uIcc a U) := by
    intro s hs
    exact (Real.continuousAt_rpow_const s p (Or.inl (hne s hs))).continuousWithinAt
  exact hr.mul (continuousOn_const.add
    ((continuousOn_const.div continuousOn_id hne).log
      (by intro x hx; exact div_ne_zero one_ne_zero (hne x hx))))

/-- Graph node BTHETA: integrate
the four source monomials with their actual lower endpoint. The two
scale-invariant terms share one logarithmic integral. No integrability
assumption is imposed on the source: its positive continuous majorant
suffices for the estimate (and the total integral is zero if undefined). -/
theorem btheta_transportIntegral {a U d t A B D E : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (haU : a ≤ U) (hU1 : U ≤ 1)
    (hd : 7/8 ≤ d) (ht : 0 < t) (ht1 : t ≤ 1/3)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hf : ∀ s ∈ Icc a U, f s ≤
      (A*s^(d-1/2)+B*s⁻¹+D*s^(d+1/2)+E*s⁻¹)*thetaEll s) :
    (∫ s in a..U, f s) ≤
      A*(1+t⁻¹)*thetaEll U*U^(d+1/2)+
      (B+E)*(1+t⁻¹)*a^(-t)/t+
      D*(1+t⁻¹)*thetaEll U*U^(d+3/2) := by
  have hU : 0 < U := ha.trans_le haU
  have hell : 0 ≤ thetaEll U := by
    have := Real.log_nonneg (show 1 ≤ 1/U by rw [le_div_iff₀ hU]; simpa using hU1)
    dsimp [thetaEll]; linarith
  have hright : 0 ≤ A*(1+t⁻¹)*thetaEll U*U^(d+1/2)+
      (B+E)*(1+t⁻¹)*a^(-t)/t+D*(1+t⁻¹)*thetaEll U*U^(d+3/2) := by positivity
  by_cases hi : IntervalIntegrable f volume a U
  swap
  · rw [intervalIntegral.integral_undef hi]
    exact hright
  have iA := theta_powerLog_integrable ha haU (d-1/2)
  have iB := theta_powerLog_integrable ha haU (-1)
  have iD := theta_powerLog_integrable ha haU (d+1/2)
  have hAint : (∫ s in a..U, s^(d-1/2)*thetaEll s) ≤
      (1+t⁻¹)*thetaEll U*U^(d+1/2) := by
    have hh := btheta_powerLogIntegral (p := d-1/2) ha haU hU1 ht (by linarith)
    rw [show d-1/2+1=d+1/2 by ring] at hh
    exact hh.trans (div_le_self (by positivity) (by linarith))
  have hDint : (∫ s in a..U, s^(d+1/2)*thetaEll s) ≤
      (1+t⁻¹)*thetaEll U*U^(d+3/2) := by
    have hh := btheta_powerLogIntegral (p := d+1/2) ha haU hU1 ht (by linarith)
    rw [show d+1/2+1=d+3/2 by ring] at hh
    exact hh.trans (div_le_self (by positivity) (by linarith))
  have hBint : (∫ s in a..U, s^(-1:ℝ)*thetaEll s) ≤
      (1+t⁻¹)*a^(-t)/t := by
    rw [show (fun s : ℝ => s^(-1:ℝ)*thetaEll s) =
      (fun s : ℝ => s⁻¹*thetaEll s) by funext; rw [Real.rpow_neg_one]] at iB ⊢
    apply btheta_logIntegral ha haU ht (by positivity) iB
    intro s hs
    exact btheta_logWeight (ha.trans_le hs.1) (hs.2.trans hU1) ht
  have hmaj : IntervalIntegrable (fun s =>
      A*(s^(d-1/2)*thetaEll s)+(B+E)*(s^(-1:ℝ)*thetaEll s)+
      D*(s^(d+1/2)*thetaEll s)) volume a U :=
    ((iA.const_mul A).add (iB.const_mul (B+E))).add (iD.const_mul D)
  have hm := intervalIntegral.integral_mono_on haU hi hmaj (fun s hs => by
    have hh := hf s hs
    simpa only [Real.rpow_neg_one] using (show f s ≤
      A*(s^(d-1/2)*thetaEll s)+(B+E)*(s⁻¹*thetaEll s)+D*(s^(d+1/2)*thetaEll s) by
        nlinarith only [hh]))
  rw [intervalIntegral.integral_add ((iA.const_mul A).add (iB.const_mul (B+E)))
    (iD.const_mul D), intervalIntegral.integral_add (iA.const_mul A) (iB.const_mul (B+E)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hm
  have hma := mul_le_mul_of_nonneg_left hAint hA
  have hmb := mul_le_mul_of_nonneg_left hBint (add_nonneg hB hE)
  have hmd := mul_le_mul_of_nonneg_left hDint hD
  simp only [div_eq_mul_inv] at hm hma hmb hmd ⊢
  nlinarith only [hm,hma,hmb,hmd]

end CriticalCollapse.MiscBGA
