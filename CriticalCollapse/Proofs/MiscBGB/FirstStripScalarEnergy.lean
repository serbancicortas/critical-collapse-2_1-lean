module

public import CriticalCollapse.Proofs.RiiOwnerB.ScalarEnergy
public import CriticalCollapse.Proofs.MiscBGB.MonomialBounds

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set MeasureTheory

/-- IIF-PHI horizontal transport (II-F-CLOSE section 4.4, H₁):
Cauchy–Schwarz and the actual first-strip width exponent convert
the B1 outgoing flux into the required Q exponent. This is the
energy term alone, prior to the scalar transport assembly. -/
theorem iifPhi_Q_energy_term {n : ℕ}
    {a U eps theta Z M x y : ℝ} {P : ℝ → ℝ}
    (ha : a = 1 - 1 / (2 * (n : ℝ))) (hU : 0 < U) (he : 0 ≤ eps)
    (hZ : 0 ≤ Z) (hM : 0 ≤ M) (hxy : x ≤ y)
    (hP : ContinuousOn P (Icc x y))
    (hwidth : y-x ≤ Z * U^((a+2)/(2*(n:ℝ))))
    (hflux : (∫ t in x..y, (P t)^2) ≤ M*eps^2*U^(a*(a+1)+a-1-4*theta)) :
    U⁻¹ * (∫ t in x..y, |P t|) ≤ (Real.sqrt Z * Real.sqrt M)*eps *
      U^((a-1)/2-2*theta) := by
  let β := (a+2)/(2*(n:ℝ))
  let d := a*(a+1)+a-1-4*theta
  have hβ : β = (a+2)*(1-a) := by
    have heq : 1-a = 1/(2*(n:ℝ)) := by rw [ha]; ring
    rw [heq,mul_one_div]
  have hexp : (-1:ℝ)+β/2+d/2 = (a-1)/2-2*theta := by
    rw [hβ]
    dsimp [d]
    ring
  have hFlux := RiiOwnerB.integral_abs_le_sqrt_energy hxy hP hflux
  have hwidth' : Real.sqrt (y-x) ≤ Real.sqrt Z * U^(β/2) := by
    apply (Real.sqrt_le_sqrt hwidth).trans_eq
    rw [Real.sqrt_mul hZ,Real.sqrt_eq_rpow (U^β),← Real.rpow_mul hU.le]
    rw [show β * (1/2:ℝ) = β/2 by ring]
  have hE : Real.sqrt (M*eps^2*U^d) = Real.sqrt M * eps * U^(d/2) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ M*eps^2),
      Real.sqrt_mul hM, Real.sqrt_sq he,Real.sqrt_eq_rpow (U^d),← Real.rpow_mul hU.le]
    rw [show d * (1/2:ℝ) = d/2 by ring]
  have hh := hFlux.trans (mul_le_mul hwidth' hE.le (Real.sqrt_nonneg _) (by positivity))
  calc
    _ ≤ U⁻¹ * ((Real.sqrt Z * U^(β/2)) * (Real.sqrt M * eps * U^(d/2))) :=
      mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hU.le)
    _ = (Real.sqrt Z * Real.sqrt M)*eps * ((U^(-1:ℝ) * U^(β/2)) * U^(d/2)) := by
      rw [Real.rpow_neg_one]
      ring
    _ = _ := by rw [← Real.rpow_add hU,← Real.rpow_add hU,hexp]

end CriticalCollapse.MiscBGB
