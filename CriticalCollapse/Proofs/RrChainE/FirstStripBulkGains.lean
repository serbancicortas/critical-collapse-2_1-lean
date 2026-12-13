module

public import CriticalCollapse.Proofs.RrChainE.FirstStripBulkCauchy

@[expose] public section
namespace CriticalCollapse.RrChainE
open Set MeasureTheory

/-- Graph node RR-64-C1 (RR-63D-64C1 §2.7, (b1)).
The radius drift is controlled by the existing dissipative bulk on
the matching triangle, with the full gain in the incoming coordinate. -/
theorem rr64c1_driftBulk {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    {P drift : ℝ × ℝ → ℝ} (hP : ContinuousOn P S) (hDrift : ContinuousOn drift S)
    {U K a theta : ℝ} (hK : 0 ≤ K) (hExp : 0 ≤ a+1-theta)
    (hCoord : ∀ p ∈ S, 0 < |p.1| ∧ |p.1| ≤ U)
    (hBound : ∀ p ∈ S, |drift p| ≤ K*|p.1|^(a-theta)) :
    (∫ p in S, |drift p| *(P p)^2) ≤
      K*U^(a+1-theta)*(∫ p in S, (P p)^2/|p.1|) := by
  have hAbs : ContinuousOn (fun p : ℝ × ℝ => |p.1|) S :=
    continuous_fst.abs.continuousOn
  have hDiss := (hP.pow 2).div hAbs (fun p hp => (hCoord p hp).1.ne')
  rw [← integral_const_mul]
  apply setIntegral_mono_on
    ((hDrift.abs.mul (hP.pow 2)).integrableOn_compact hS)
    ((hDiss.const_mul _).integrableOn_compact hS) hS.measurableSet
  intro p hp
  change |drift p| *(P p)^2 ≤ K*U^(a+1-theta)*((P p)^2/|p.1|)
  have hp0 := (hCoord p hp).1
  have hPower := Real.rpow_le_rpow hp0.le (hCoord p hp).2 hExp
  have hD : |drift p| *|p.1| ≤ K*U^(a+1-theta) := calc
    _ ≤ (K*|p.1|^(a-theta))*|p.1| :=
      mul_le_mul_of_nonneg_right (hBound p hp) hp0.le
    _ = K*|p.1|^(a+1-theta) := by
      have hPowerExact := (Real.rpow_add hp0 (a-theta) 1).symm
      rw [Real.rpow_one, show a-theta+1 = a+1-theta by ring] at hPowerExact
      rw [mul_assoc,hPowerExact]
    _ ≤ _ := mul_le_mul_of_nonneg_left hPower hK
  calc
    _ = (|drift p| *|p.1|)*((P p)^2/|p.1|) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hD (by positivity)

/-- Graph node RR-64-C1 (RR-63D-64C1 §§2.7–2.8, (b2), (b3), (q1)).
Taking the two weighted square roots in the bulk estimate preserves the
two bootstrap coefficients and averages the two incoming exponents. -/
theorem rr64c1_bulkFromSquaredBounds {S : Set (ℝ × ℝ)}
    (hS : IsCompact S) (hNeg : ∀ p ∈ S, p.1 < 0)
    {P F : ℝ × ℝ → ℝ} (hP : ContinuousOn P S) (hF : ContinuousOn F S)
    {U eps M K d e : ℝ} (hU : 0 < U) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hDiss : (∫ p in S, (P p)^2/|p.1|) ≤ M*eps^2*U^d)
    (hForce : (∫ p in S, |p.1| *(F p)^2) ≤ K*eps^2*U^e) :
    (∫ p in S, |P p| *|F p|) ≤ Real.sqrt (M*K)*eps^2*U^((d+e)/2) := by
  refine (rr64c1_dissipativeBulkCauchy hS hNeg hP hF).trans ?_
  calc
    _ ≤ Real.sqrt (M*eps^2*U^d)*Real.sqrt (K*eps^2*U^e) :=
      mul_le_mul (Real.sqrt_le_sqrt hDiss) (Real.sqrt_le_sqrt hForce)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← Real.sqrt_mul (show 0 ≤ M*eps^2*U^d by positivity)]
      rw [show M*eps^2*U^d*(K*eps^2*U^e) =
        (M*K)*(eps^2)^2*(U^d*U^e) by ring]
      rw [Real.sqrt_mul (show 0 ≤ M*K*(eps^2)^2 by positivity),
        Real.sqrt_mul (mul_nonneg hM hK), Real.sqrt_sq (sq_nonneg eps),
        ← Real.rpow_add hU, Real.sqrt_eq_rpow (U^(d+e)), ← Real.rpow_mul hU.le]
      congr 2
      ring

end CriticalCollapse.RrChainE
