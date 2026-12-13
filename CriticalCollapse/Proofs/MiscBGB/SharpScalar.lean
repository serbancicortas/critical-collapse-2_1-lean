module

public import CriticalCollapse.Proofs.MiscBGB.EndpointLibrary

@[expose] public section

namespace CriticalCollapse.MiscBGB

/-- S2-K20 weighted arithmetic (BDFAM-CLOSE section 2.6): a larger
power gives a smaller majorant on the source range 0<U<=1. -/
theorem weighted_weaken {U C x a b : ℝ} (hU : 0 < U) (hU1 : U ≤ 1)
    (hC : 0 ≤ C) (hab : b ≤ a) (hx : |x| ≤ C * U ^ a) :
    |x| ≤ C * U ^ b :=
  hx.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hU hU1 hab) hC)

/-- S2-K20 scalar arithmetic (BDFAM-CLOSE section 2.6): the sharp
source numerator exponents, the inverse Jacobian and the proved quotient
identities give both radial scalar fields and their outgoing slopes.
All coefficients depend only on M, before the evaluated jets. -/
theorem sharp_scalar_jets {U M phi1 phi2 phi3 r1 r2 r3 iv P Q PV QV : ℝ}
    (hU : 0 < U) (hU1 : U ≤ 1) (hM : 1 ≤ M)
    (hphi1 : |phi1| ≤ M * U ^ (37 / 64 : ℝ))
    (hphi2 : |phi2| ≤ M * U ^ (7 / 32 : ℝ))
    (hphi3 : |phi3| ≤ M * U ^ (-9 / 64 : ℝ))
    (hr1 : |r1| ≤ M * U ^ (161 / 64 : ℝ))
    (hr2 : |r2| ≤ M * U ^ (69 / 32 : ℝ))
    (hr3 : |r3| ≤ M * U ^ (115 / 64 : ℝ))
    (hiv : |iv| ≤ M * U ^ (-3 : ℝ))
    (eP : P = phi1 * iv)
    (eQ : Q = phi2 * iv ^ 2 - r2 * phi1 * iv ^ 3)
    (ePV : PV = Q * r1)
    (eQV : QV = phi3 * iv ^ 2 - 3 * phi2 * r2 * iv ^ 3 -
      phi1 * r3 * iv ^ 3 + 3 * phi1 * r2 ^ 2 * iv ^ 4) :
    |P| ≤ M ^ 2 * U ^ (-155 / 64 : ℝ) ∧
    |Q| ≤ (M ^ 3 + M ^ 5) * U ^ (-401 / 64 : ℝ) ∧
    |PV| ≤ (M ^ 4 + M ^ 6) * U ^ (-240 / 64 : ℝ) ∧
    |QV| ≤ (M ^ 3 + 4 * M ^ 5 + 3 * M ^ 7) * U ^ (-486 / 64 : ℝ) := by
  have hM0 : 0 ≤ M := by linarith
  have hP : |P| ≤ M ^ 2 * U ^ (-155 / 64 : ℝ) := by
    rw [eP]
    convert weighted_mul hU hphi1 hiv using 1 <;> ring_nf
  have ht1 : |phi2 * iv ^ 2| ≤ M ^ 3 * U ^ (-370 / 64 : ℝ) := by
    convert weighted_mul hU hphi2 (weighted_pow hU hiv 2) using 1 <;> ring_nf
  have ht2 : |r2 * phi1 * iv ^ 3| ≤ M ^ 5 * U ^ (-401 / 64 : ℝ) := by
    convert weighted_mul hU (weighted_mul hU hr2 hphi1) (weighted_pow hU hiv 3) using 1 <;> ring_nf
  have hQ : |Q| ≤ (M ^ 3 + M ^ 5) * U ^ (-401 / 64 : ℝ) := by
    rw [eQ]
    exact weighted_sub (weighted_weaken hU hU1 (by positivity) (by norm_num) ht1) ht2
  have hPV : |PV| ≤ (M ^ 4 + M ^ 6) * U ^ (-240 / 64 : ℝ) := by
    rw [ePV]
    convert weighted_mul hU hQ hr1 using 1 <;> ring_nf
  have htwo : |(3 : ℝ)| ≤ 3 * U ^ (0 : ℝ) := by norm_num
  have ht3 : |phi3 * iv ^ 2| ≤ M ^ 3 * U ^ (-393 / 64 : ℝ) := by
    convert weighted_mul hU hphi3 (weighted_pow hU hiv 2) using 1 <;> ring_nf
  have ht4 : |3 * phi2 * r2 * iv ^ 3| ≤ (3 * M ^ 5) * U ^ (-424 / 64 : ℝ) := by
    convert weighted_mul hU (weighted_mul hU (weighted_mul hU htwo hphi2) hr2)
      (weighted_pow hU hiv 3) using 1 <;> ring_nf
  have ht5 : |phi1 * r3 * iv ^ 3| ≤ M ^ 5 * U ^ (-424 / 64 : ℝ) := by
    convert weighted_mul hU (weighted_mul hU hphi1 hr3) (weighted_pow hU hiv 3) using 1 <;> ring_nf
  have ht6 : |3 * phi1 * r2 ^ 2 * iv ^ 4| ≤ (3 * M ^ 7) * U ^ (-455 / 64 : ℝ) := by
    convert weighted_mul hU (weighted_mul hU (weighted_mul hU htwo hphi1)
      (weighted_pow hU hr2 2)) (weighted_pow hU hiv 4) using 1 <;> ring_nf
  refine ⟨hP, hQ, hPV, ?_⟩
  rw [eQV]
  convert weighted_add
    (weighted_sub
      (weighted_sub (weighted_weaken (b := (-486 / 64 : ℝ)) hU hU1 (by positivity) (by norm_num) ht3)
        (weighted_weaken (b := (-486 / 64 : ℝ)) hU hU1 (by positivity) (by norm_num) ht4))
      (weighted_weaken (b := (-486 / 64 : ℝ)) hU hU1 (by positivity) (by norm_num) ht5))
    (weighted_weaken (b := (-486 / 64 : ℝ)) hU hU1 (by positivity) (by norm_num) ht6) using 1 <;> ring_nf

end CriticalCollapse.MiscBGB
