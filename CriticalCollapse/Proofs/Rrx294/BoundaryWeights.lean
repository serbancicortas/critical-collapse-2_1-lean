module

public import CriticalCollapse.Proofs.Rrx294.Parameters

@[expose] public section
namespace CriticalCollapse.Rrx294
open Elem

/-- Graph nodes RR-P / R63B-2: a source logarithmic width bound transfers
an exponent perturbation, with its uniform coefficient explicit. -/
theorem r63b2_exponentTransfer {x eps p q L B : ℝ} (hx : 0 < x)
    (hL : 0 ≤ L) (hwidth : eps * |Real.log x| ≤ B)
    (hdiff : |p-q| ≤ L*eps) :
    x ^ p ≤ Real.exp (L*B) * x ^ q := by
  have h1 := mul_le_mul_of_nonneg_left hdiff (abs_nonneg (Real.log x))
  have h2 := mul_le_mul_of_nonneg_left hwidth hL
  have h3 := le_abs_self (Real.log x * (p-q))
  rw [abs_mul] at h3
  have hexp : Real.log x * (p-q) ≤ L*B := by nlinarith only [h1,h2,h3]
  have hpow : x ^ (p-q) ≤ Real.exp (L*B) := by
    rw [Real.rpow_def_of_pos hx, Real.exp_le_exp]
    exact hexp
  calc
    x ^ p = x ^ (p-q) * x ^ q := by rw [← Real.rpow_add hx]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx.le _)

/-- Graph node R63B-2 (reviewed K-1):
the literal monomial conversion for Table T2 has coefficient 2^50 (L=5).
The radius here is the source gap weight; conversion to r_epsilon is the
separate factor 4^5 recorded in the contract. -/
theorem r63b2_monomialConversion {rho0 rho u0 U v eps a p pE q qE C Q coeff : ℝ}
    (hr0 : 0 ≤ rho0) (hrr : rho0 ≤ rho) (hu0 : 0 ≤ u0) (huU : u0 ≤ U)
    (hU : 0 < U) (hv : 0 < v) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (heps : 0 < eps) (hUcut : |uEps eps| ≤ U) (hU1 : U ≤ 1)
    (hvwidth : eps * |Real.log v| ≤ 4 * Real.log 2)
    (hpchange : |p-pE| ≤ 10*eps) (hqchange : |q-qE| ≤ 10*eps)
    (hC : 0 ≤ C) (hcoeff : |coeff| ≤ 1)
    (hQ : |Q| ≤ C * rho0 ^ a * u0 ^ p * v ^ q) :
    |coeff * Q| ≤ (2 : ℝ) ^ (50 : ℕ) * C * (rho ^ a * U ^ pE * v ^ qE) := by
  have huwidth := rrP_logWidth heps hUcut hU1
  have hUp := r63b2_exponentTransfer hU (by norm_num : (0 : ℝ) ≤ 10) huwidth hpchange
  have hvp := r63b2_exponentTransfer hv (by norm_num : (0 : ℝ) ≤ 10) hvwidth hqchange
  have he10 : Real.exp (10 * Real.log 2) = (2 : ℝ) ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have he40 : Real.exp (10 * (4 * Real.log 2)) = (2 : ℝ) ^ (40 : ℕ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [he10] at hUp
  rw [he40] at hvp
  have hrho : 0 ≤ rho := hr0.trans hrr
  have hrp := Real.rpow_le_rpow hr0 hrr ha
  have hup := Real.rpow_le_rpow hu0 huU hp
  have hult := hup.trans hUp
  have hval : |coeff*Q| ≤ |Q| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg Q)).trans_eq (one_mul _)
  calc
    |coeff*Q| ≤ C * rho0 ^ a * u0 ^ p * v ^ q := hval.trans hQ
    _ ≤ C * rho ^ a * ((2 : ℝ) ^ (10 : ℕ) * U ^ pE) *
        ((2 : ℝ) ^ (40 : ℕ) * v ^ qE) := by
      gcongr
    _ = _ := by norm_num; ring

/-- Graph node R63B-2 (reviewed K-1):
reading the source radius weight as the actual epsilon radius costs at most 4^5. -/
theorem r63b2_radiusConversion {rho r a : ℝ} (hrho : 0 ≤ rho) (hr : 0 ≤ r)
    (hbound : rho ≤ 4*r) (ha0 : 0 ≤ a) (ha5 : a ≤ 5) :
    rho ^ a ≤ (4 : ℝ) ^ (5 : ℕ) * r ^ a := by
  calc
    rho ^ a ≤ (4*r) ^ a := Real.rpow_le_rpow hrho hbound ha0
    _ = (4 : ℝ) ^ a * r ^ a := Real.mul_rpow (by norm_num) hr
    _ ≤ (4 : ℝ) ^ (5 : ℝ) * r ^ a := by
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha5) (Real.rpow_nonneg hr _)
    _ = _ := by norm_num

end CriticalCollapse.Rrx294
