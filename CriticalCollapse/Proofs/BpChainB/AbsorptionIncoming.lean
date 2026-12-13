module

public import CriticalCollapse.Proofs.BpChainB.AbsorptionConeIntegrals
public import CriticalCollapse.Proofs.BpChainB.AbsorptionTheta

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set MeasureTheory

/-- BP-PERT-a#absorption (3.7),:
integrate all six terms of the incoming product majorant. The three
lambda-linear/quadratic coefficients and the complete T coefficient are
retained exactly, before the final numerical absorption. -/
theorem absorption_incoming_integral {p : ℕ}
    {u0 u L A U s lam v T : ℝ} {gamma b x P : ℝ → ℝ}
    (hu : u0 ≤ u) (hL : 0 < L) (hA : 0 ≤ A) (hU : 0 ≤ U)
    (hv : 0 ≤ v) (hT : 0 ≤ T)
    (hgc : ContinuousOn gamma (Icc u0 u)) (hbc : ContinuousOn b (Icc u0 u))
    (hxc : ContinuousOn x (Icc u0 u)) (hPc : ContinuousOn P (Icc u0 u))
    (hg : ∀ t ∈ Icc u0 u, 0 ≤ gamma t)
    (hI1 : (∫ t in u0..u, gamma t*Real.exp (-b t)) ≤ 4*A*s)
    (hI2 : (∫ t in u0..u, t^2*gamma t^2*Real.exp (-b t)) ≤ (32*A/L)*s)
    (hI3 : (∫ t in u0..u, gamma t*Real.exp (-b t)*x t) ≤ 2*A*U*x u)
    (hI4 : (∫ t in u0..u, (|t| *gamma t)^(3/2 : ℝ)) = x u)
    (hI5 : (∫ t in u0..u, gamma t) ≤ 2*A*U*Real.exp (b u))
    (hI6 : (∫ t in u0..u, |t| *gamma t*Real.exp (b t)) ≤ (4/L)*Real.exp (b u))
    (hbound : ∀ t ∈ Icc u0 u, P t ≤
      (2*v*T)*(gamma t*Real.exp (-b t)) +
      (80000*L*T*v)*(t^2*gamma t^2*Real.exp (-b t)) +
      (2*M1 L*|lam| *v^(p+2))*(gamma t*Real.exp (-b t)*x t) +
      (4200*Real.sqrt L*|lam| *v^(p+1))*((|t| *gamma t)^(3/2 : ℝ)) +
      (400*lam^2*v^(2*p+2))*gamma t +
      (2*(50+16000000*L*A*U*v)*lam^2*v^(2*p+1))*(|t| *gamma t*Real.exp (b t))) :
    (∫ t in u0..u, P t) ≤
      (8+2560000)*A*T*(v*s) +
      (4*A*U*M1 L*v+4200*Real.sqrt L)*|lam| *v^(p+1)*x u +
      (800*A*U*v+8*(50+16000000*L*A*U*v)/L)*lam^2*v^(2*p+1)*Real.exp (b u) := by
  have i1 := (hgc.mul hbc.neg.rexp).intervalIntegrable_of_Icc (μ := volume) hu
  have i2 := (((continuousOn_id.pow 2).mul (hgc.pow 2)).mul hbc.neg.rexp).intervalIntegrable_of_Icc (μ := volume) hu
  have i3 := ((hgc.mul hbc.neg.rexp).mul hxc).intervalIntegrable_of_Icc (μ := volume) hu
  have i4 : IntervalIntegrable (fun t => (|t| *gamma t)^(3/2 : ℝ)) volume u0 u :=
    ((continuousOn_id.abs.mul hgc).rpow_const (by intro t ht; right; norm_num)).intervalIntegrable_of_Icc (μ := volume) hu
  have i5 := hgc.intervalIntegrable_of_Icc (μ := volume) hu
  have i6 := ((continuousOn_id.abs.mul hgc).mul hbc.rexp).intervalIntegrable_of_Icc (μ := volume) hu
  have j1 := i1.const_mul (2*v*T)
  have j2 := i2.const_mul (80000*L*T*v)
  have j3 := i3.const_mul (2*M1 L*|lam| *v^(p+2))
  have j4 := i4.const_mul (4200*Real.sqrt L*|lam| *v^(p+1))
  have j5 := i5.const_mul (400*lam^2*v^(2*p+2))
  have j6 := i6.const_mul (2*(50+16000000*L*A*U*v)*lam^2*v^(2*p+1))
  have hi := intervalIntegral.integral_mono_on hu (hPc.intervalIntegrable_of_Icc (μ := volume) hu)
    (((((j1.add j2).add j3).add j4).add j5).add j6) hbound
  rw [intervalIntegral.integral_add ((((j1.add j2).add j3).add j4).add j5) j6,
    intervalIntegral.integral_add (((j1.add j2).add j3).add j4) j5,
    intervalIntegral.integral_add ((j1.add j2).add j3) j4,
    intervalIntegral.integral_add (j1.add j2) j3,
    intervalIntegral.integral_add j1 j2] at hi
  simp only [intervalIntegral.integral_const_mul] at hi
  dsimp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,id_eq] at hi
  rw [hI4] at hi
  have h1 := mul_le_mul_of_nonneg_left hI1 (show 0 ≤ 2*v*T by positivity)
  have h2 := mul_le_mul_of_nonneg_left hI2 (show 0 ≤ 80000*L*T*v by positivity)
  have h3 := mul_le_mul_of_nonneg_left hI3 (show 0 ≤ 2*M1 L*|lam| *v^(p+2) by unfold M1; positivity)
  have h5 := mul_le_mul_of_nonneg_left hI5 (show 0 ≤ 400*lam^2*v^(2*p+2) by positivity)
  have h6 := mul_le_mul_of_nonneg_left hI6 (show 0 ≤ 2*(50+16000000*L*A*U*v)*lam^2*v^(2*p+1) by positivity)
  have he1 : v^(p+2) = v^(p+1)*v := by rw [show p+2=(p+1)+1 by omega,pow_succ]
  have he2 : v^(2*p+2) = v^(2*p+1)*v := by rw [show 2*p+2=(2*p+1)+1 by omega,pow_succ]
  rw [he1] at hi h3
  rw [he2] at hi h5
  have h2' : 80000*L*T*v*((32*A/L)*s) = 2560000*A*T*(v*s) := by field_simp; ring
  rw [h2'] at h2
  simp only [div_eq_mul_inv] at h6 ⊢
  nlinarith only [hi,h1,h2,h3,h5,h6]

end CriticalCollapse.BpChainB
