module

public import CriticalCollapse.Proofs.Rrx294.BoundaryWeights

@[expose] public section
namespace CriticalCollapse.RrChainA
open Elem Rrx294

/-- Graph node R63B-2, finite-sum intermediate (RR-63B-STEPS L90–126,
review correction K-1): all source monomials transfer with the same 2^50
coefficient, so the coefficient does not grow with the number of summands. -/
theorem r63b2_finiteSumConversion {ι : Type*} (s : Finset ι)
    {rho0 rho u0 U v eps C Qbg Qeps coeff : ℝ}
    (a p pE q qE : ι → ℝ)
    (hr0 : 0 ≤ rho0) (hrr : rho0 ≤ rho) (hu0 : 0 ≤ u0) (huU : u0 ≤ U)
    (hU : 0 < U) (hv : 0 < v) (heps : 0 < eps)
    (hUcut : |uEps eps| ≤ U) (hU1 : U ≤ 1)
    (hvwidth : eps * |Real.log v| ≤ 4 * Real.log 2)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hpchange : ∀ i ∈ s, |p i-pE i| ≤ 10*eps)
    (hqchange : ∀ i ∈ s, |q i-qE i| ≤ 10*eps)
    (hC : 0 ≤ C) (hcoeff : |coeff| ≤ 1) (hscale : Qeps = coeff*Qbg)
    (hQ : |Qbg| ≤ C * ∑ i ∈ s, rho0^(a i)*u0^(p i)*v^(q i)) :
    |Qeps| ≤ (2 : ℝ)^(50 : ℕ)*C * ∑ i ∈ s, rho^(a i)*U^(pE i)*v^(qE i) := by
  have hterm : ∀ i ∈ s, rho0^(a i)*u0^(p i)*v^(q i) ≤
      (2 : ℝ)^(50 : ℕ)*(rho^(a i)*U^(pE i)*v^(qE i)) := by
    intro i hi
    have hw : 0 ≤ rho0^(a i)*u0^(p i)*v^(q i) := by positivity
    have h := r63b2_monomialConversion hr0 hrr hu0 huU hU hv (ha i hi) (hp i hi)
      heps hUcut hU1 hvwidth (hpchange i hi) (hqchange i hi)
      (C := 1) (Q := rho0^(a i)*u0^(p i)*v^(q i)) (coeff := 1)
      (by norm_num) (by norm_num) (by simpa only [one_mul,abs_of_nonneg hw] using (le_rfl :
        rho0^(a i)*u0^(p i)*v^(q i) ≤ rho0^(a i)*u0^(p i)*v^(q i)))
    simpa only [one_mul,mul_one,abs_of_nonneg hw] using h
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hcoeffQ : |Qeps| ≤ |Qbg| := by
    rw [hscale,abs_mul]
    exact (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg Qbg)).trans_eq (one_mul _)
  calc
    |Qeps| ≤ C * ∑ i ∈ s, rho0^(a i)*u0^(p i)*v^(q i) := hcoeffQ.trans hQ
    _ ≤ C * ((2 : ℝ)^(50 : ℕ) * ∑ i ∈ s, rho^(a i)*U^(pE i)*v^(qE i)) :=
      mul_le_mul_of_nonneg_left hsum hC
    _ = _ := by ring

/-- Graph node R63B-2, radius-weight intermediate (RR-63B-STEPS L120–126,
review correction K-1): converting every gap radius to r_epsilon costs 4^5
once for a finite sum, giving the exact common coefficient 2^60. -/
theorem r63b2_finiteSumRadiusConversion {ι : Type*} (s : Finset ι)
    {rho r U v C Q : ℝ} (a p q : ι → ℝ)
    (hrho : 0 ≤ rho) (hr : 0 ≤ r) (hradius : rho ≤ 4*r)
    (hU : 0 ≤ U) (hv : 0 ≤ v)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha5 : ∀ i ∈ s, a i ≤ 5) (hC : 0 ≤ C)
    (hQ : |Q| ≤ (2 : ℝ)^(50 : ℕ)*C*∑ i ∈ s, rho^(a i)*U^(p i)*v^(q i)) :
    |Q| ≤ (2 : ℝ)^(60 : ℕ)*C*∑ i ∈ s, r^(a i)*U^(p i)*v^(q i) := by
  have hsum : (∑ i ∈ s, rho^(a i)*U^(p i)*v^(q i)) ≤
      (4 : ℝ)^(5 : ℕ)*∑ i ∈ s, r^(a i)*U^(p i)*v^(q i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have h := r63b2_radiusConversion hrho hr hradius (ha0 i hi) (ha5 i hi)
    have h1 := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hU (p i))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hv (q i))
    simpa only [mul_assoc] using h2
  calc
    |Q| ≤ (2 : ℝ)^(50 : ℕ)*C*∑ i ∈ s, rho^(a i)*U^(p i)*v^(q i) := hQ
    _ ≤ (2 : ℝ)^(50 : ℕ)*C*((4 : ℝ)^(5 : ℕ)*∑ i ∈ s, r^(a i)*U^(p i)*v^(q i)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by norm_num; ring

end CriticalCollapse.RrChainA
