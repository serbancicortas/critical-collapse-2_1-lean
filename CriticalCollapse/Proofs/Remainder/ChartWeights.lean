module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.Remainder
open Set

/-- Graph node R1F-INIT#V-form (REGION-I-FOURTH L303): the complete
polynomial-chart derivative coefficient formula within any unique-differentiability domain. -/
theorem chart_derivatives (n m : ℕ) {I : Set ℝ} (hI : UniqueDiffOn ℝ I)
    {V : ℝ} (hV : V ∈ I) (hm : m ≤ 2*n) :
    |iteratedDerivWithin m (fun t : ℝ => -(t^(2*n))) I V| =
      ((2*n).descFactorial m : ℝ)*|V|^((2*n:ℝ)-(m:ℝ)) := by
  rw [iteratedDerivWithin_fun_neg, iteratedDerivWithin_pow hV hI,
    abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
  rw [← Real.rpow_natCast]
  congr 2
  push_cast [Nat.cast_sub hm]
  ring

/-- Graph node R1F-INIT#V-form (REGION-I-FOURTH L304–306): a product
of two weighted jets has the sum of the exponents. -/
theorem weighted_mul {X a b A B f g : ℝ} (hX : 0 < X)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : |f| ≤ A*X^a) (hg : |g| ≤ B*X^b) :
    |f*g| ≤ (A*B)*X^(a+b) := by
  rw [abs_mul]
  calc
    _ ≤ (A*X^a)*(B*X^b) := mul_le_mul hf hg (abs_nonneg _) (by positivity)
    _ = _ := by rw [Real.rpow_add hX]; ring

/-- Graph node R1F-INIT#V-form (REGION-I-FOURTH L304–306): a power
of a weighted jet multiplies its exponent by the degree. -/
theorem weighted_pow {X a A f : ℝ} (hX : 0 < X)
    (hA : 0 ≤ A) (hf : |f| ≤ A*X^a) (k : ℕ) :
    |f^k| ≤ A^k*X^(a*(k:ℝ)) := by
  rw [abs_pow]
  calc
    _ ≤ (A*X^a)^k := pow_le_pow_left₀ (abs_nonneg _) hf k
    _ = _ := by rw [mul_pow, ← Real.rpow_natCast (X^a), ← Real.rpow_mul hX.le]

/-- Graph node R1F-INIT#V-form (REGION-I-FOURTH L304–306): all five
third-order chain-rule monomials have weight X^(n-4), and so does their sum. -/
theorem chart_weight_sum {X N C a b c d v1 v2 v3 v4 g0 g1 g2 g3 : ℝ}
    (hX : 0 < X) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hv1 : |v1| ≤ a*X^(2*N-1)) (hv2 : |v2| ≤ b*X^(2*N-2))
    (hv3 : |v3| ≤ c*X^(2*N-3)) (hv4 : |v4| ≤ d*X^(2*N-4))
    (hg0 : |g0| ≤ C*X^(-N)) (hg1 : |g1| ≤ C*X^(-3*N))
    (hg2 : |g2| ≤ C*X^(-5*N)) (hg3 : |g3| ≤ C*X^(-7*N)) :
    |v4*g0| ≤ d*C*X^(N-4) ∧
    |v1*v3*g1| ≤ a*c*C*X^(N-4) ∧
    |v2^2*g1| ≤ b^2*C*X^(N-4) ∧
    |v1^2*v2*g2| ≤ a^2*b*C*X^(N-4) ∧
    |v1^4*g3| ≤ a^4*C*X^(N-4) ∧
    |v4*g0+(4*v1*v3+3*v2^2)*g1+6*v1^2*v2*g2+v1^4*g3| ≤
      (d*C+4*a*c*C+3*b^2*C+6*a^2*b*C+a^4*C)*X^(N-4) := by
  have t0 := weighted_mul hX hd hC hv4 hg0
  have t1 := weighted_mul hX (mul_nonneg ha hc) hC (weighted_mul hX ha hc hv1 hv3) hg1
  have t2 := weighted_mul hX (pow_nonneg hb 2) hC (weighted_pow hX hb hv2 2) hg1
  have t3 := weighted_mul hX (mul_nonneg (pow_nonneg ha 2) hb) hC
    (weighted_mul hX (pow_nonneg ha 2) hb (weighted_pow hX ha hv1 2) hv2) hg2
  have t4 := weighted_mul hX (pow_nonneg ha 4) hC (weighted_pow hX ha hv1 4) hg3
  have e0 : (2*N-4)+ -N = N-4 := by ring
  have e1 : ((2*N-1)+(2*N-3))+ -3*N = N-4 := by ring
  have e2 : (2*N-2)*(2:ℝ)+ -3*N = N-4 := by ring
  have e3 : ((2*N-1)*(2:ℝ)+(2*N-2))+ -5*N = N-4 := by ring
  have e4 : (2*N-1)*(4:ℝ)+ -7*N = N-4 := by ring
  norm_num only [Nat.cast_ofNat] at t2 t3 t4
  rw [e0] at t0
  rw [e1] at t1
  rw [e2] at t2
  rw [e3] at t3
  rw [e4] at t4
  refine ⟨t0,t1,t2,t3,t4,?_⟩
  have hsum : |v4*g0+(4*v1*v3+3*v2^2)*g1+6*v1^2*v2*g2+v1^4*g3| ≤
      |v4*g0|+4*|v1*v3*g1|+3*|v2^2*g1|+6*|v1^2*v2*g2|+|v1^4*g3| := by
    rw [show v4*g0+(4*v1*v3+3*v2^2)*g1+6*v1^2*v2*g2+v1^4*g3 =
      v4*g0+4*(v1*v3*g1)+3*(v2^2*g1)+6*(v1^2*v2*g2)+v1^4*g3 by ring]
    calc
      _ ≤ |v4*g0+4*(v1*v3*g1)+3*(v2^2*g1)+6*(v1^2*v2*g2)|+|v1^4*g3| := abs_add_le _ _
      _ ≤ (|v4*g0+4*(v1*v3*g1)+3*(v2^2*g1)|+|6*(v1^2*v2*g2)|)+|v1^4*g3| := by gcongr; exact abs_add_le _ _
      _ ≤ ((|v4*g0+4*(v1*v3*g1)|+|3*(v2^2*g1)|)+|6*(v1^2*v2*g2)|)+|v1^4*g3| := by gcongr; exact abs_add_le _ _
      _ ≤ (((|v4*g0|+|4*(v1*v3*g1)|)+|3*(v2^2*g1)|)+|6*(v1^2*v2*g2)|)+|v1^4*g3| := by gcongr; exact abs_add_le _ _
      _ = _ := by norm_num [abs_mul]
  linarith

end CriticalCollapse.Remainder
