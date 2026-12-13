module

public import CriticalCollapse.Proofs.GT03.ConstraintPropagation
public import CriticalCollapse.Proofs.Rrx294.LogPower

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set DoubleNull

/-- Graph node RM61-omega (EXTE-CLOSE §6.1): Ray u gives the exact
logarithmic derivative of N = (Omega squared) inverse times minus r_u.
All derivatives are the frozen within-domain derivatives of the solution. -/
theorem rm61omega_rayU {k : ℕ} {Λ : ℝ} {D : Set (ℝ × ℝ)}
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
    have h := (hsol.2.2.2.2.2.2 p hp).2.2.2.1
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

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, Cancellation): the two
corner logarithms cancel exactly, before taking absolute values. -/
theorem rm61omega_cancelCorner {U T eps c : ℝ} (hU : 0 < U) (hT : 0 < T) :
    eps * c^2 * (2-eps) * Real.log T +
      eps * (2-eps) * (c^2 * Real.log (U/T)) =
        eps * c^2 * (2-eps) * Real.log U := by
  rw [Real.log_div hU.ne' hT.ne']
  ring

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, Identity and Cancellation):
integrate the source Ray-u difference after subtracting its leading logarithm.
The derivative is taken within the full closed incoming interval. -/
theorem rm61omega_integratedCancellation {a b kappa : ℝ} {delta err : ℝ → ℝ}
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

/-- Graph node RM61-omega (EXTE-CLOSE §6.1, conclusion): convert the
logarithmic bound to the eta loss using the sharp landed logarithm bound.
The coefficient is fixed before U and epsilon, and does not contain T. -/
theorem rm61omega_logPower {C eta : ℝ} (hC : 0 ≤ C) (heta : 0 < eta) :
    ∀ U eps omega : ℝ, 0 < U → U ≤ 1 → 0 ≤ eps →
      |omega| ≤ C * eps * (1 + Real.log (1/U)) →
      |omega| ≤ C * (1 + (Real.exp 1 * eta)⁻¹) * eps * U^(-eta) := by
  intro U eps omega hU hU1 he homega
  have hlog := Rrx294.rrP_logPower hU heta
  have hpow : 1 ≤ U^(-eta) := by
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hU hU1 (by linarith)
  have hweight : 1 + Real.log (1/U) ≤
      (1 + (Real.exp 1 * eta)⁻¹) * U^(-eta) := by nlinarith
  exact homega.trans (by nlinarith [mul_le_mul_of_nonneg_left hweight (mul_nonneg hC he)])

end CriticalCollapse.RrChainE
