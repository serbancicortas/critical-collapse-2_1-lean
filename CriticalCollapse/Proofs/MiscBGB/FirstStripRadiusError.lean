module

public import CriticalCollapse.Proofs.MiscBGB.SourceAlgebra
public import CriticalCollapse.Proofs.Rrx294.LogPower

@[expose] public section

namespace CriticalCollapse.MiscBGB
open Set Gt36

/-- IIF-R perturbation estimate (II-F-CLOSE sections 3.1 and 3.4):
a bounded logarithmic error and a linear radius error control the whole
multiplicative bracket. Neither error must tend to zero independently
of the product epsilon times its logarithmic weight. -/
theorem exp_linear_factor_error {x b eps ell M B L : ℝ}
    (hM : 0 ≤ M)
    (hScale : eps * ell ≤ L)
    (hx : |x| ≤ M * eps * ell) (hb : |b| ≤ B * eps * ell) :
    |Real.exp x * (1 + b) - 1| ≤
      (Real.exp (M * L) * (M + B)) * eps * ell := by
  have hxL : |x| ≤ M * L :=
    hx.trans (by nlinarith only [mul_le_mul_of_nonneg_left hScale hM])
  have hExp := Rrx294.rrP_exp_sub_one hxL
  have hExpU : Real.exp x ≤ Real.exp (M * L) :=
    Real.exp_le_exp.mpr ((le_abs_self x).trans hxL)
  have htri := abs_add_le (Real.exp x - 1) (Real.exp x * b)
  have heq : Real.exp x - 1 + Real.exp x * b = Real.exp x * (1 + b) - 1 := by ring
  rw [heq, abs_mul, abs_of_pos (Real.exp_pos x)] at htri
  have hfirst : |Real.exp x - 1| ≤ Real.exp (M * L) * (M * eps * ell) :=
    hExp.trans (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)
  have hsecond : Real.exp x * |b| ≤ Real.exp (M * L) * (B * eps * ell) :=
    (mul_le_mul_of_nonneg_right hExpU (abs_nonneg b)).trans
      (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
  nlinarith only [htri, hfirst, hsecond]

/-- IIF-R own-chart product bound (II-F-CLOSE equation 3.4.1):
the two logarithmic bootstrap rows and relative radius error imply the
quantitative estimate for gamma_e*r_e*r_{V_e}-gamma*r*r_V. The
coefficient is explicit and independent of the point and epsilon. -/
theorem iifR_product_log_bound {g ge r re v ve U a eps ell M B L A : ℝ}
    (hg : 0 < g) (hge : 0 < ge) (hr : 0 < r) (hv : 0 < v) (hve : 0 < ve)
    (hU : 0 < U) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hScale : eps * ell ≤ L)
    (hGamma : |Real.log (ge / g)| ≤ M * eps * ell)
    (hRadial : |Real.log ve - Real.log v| ≤ M * eps * ell)
    (hRadius : |(re - r) / r| ≤ B * eps * ell)
    (hrU : r ≤ U) (hLapse : g * v ≤ A * U ^ a) :
    |ge * re * ve - g * r * v| ≤
      (A * Real.exp (2 * M * L) * (2 * M + B)) * eps * ell * U ^ (a + 1) := by
  let x := Real.log (ge / g) + (Real.log ve - Real.log v)
  let b := (re - r) / r
  have hx : |x| ≤ (2 * M) * eps * ell := by
    have h := abs_add_le (Real.log (ge / g)) (Real.log ve - Real.log v)
    dsimp only [x]
    linarith only [h, hGamma, hRadial]
  have hb : |b| ≤ B * eps * ell := hRadius
  have hbound := exp_linear_factor_error (by linarith : 0 ≤ 2 * M) hScale hx hb
  have hid : ge * re * ve - g * r * v = g * r * v * (Real.exp x * (1 + b) - 1) := by
    dsimp only [x, b]
    rw [Real.exp_add, Real.exp_log (div_pos hge hg), Real.exp_sub,
      Real.exp_log hve, Real.exp_log hv]
    field_simp
    ring
  have hbase : g * r * v ≤ A * U ^ (a + 1) := by
    calc
      _ = (g * v) * r := by ring
      _ ≤ (A * U ^ a) * U := mul_le_mul hLapse hrU hr.le (by positivity)
      _ = _ := by rw [Real.rpow_add hU, Real.rpow_one]; ring
  rw [hid, abs_mul, abs_of_pos (by positivity : 0 < g * r * v)]
  have hCoeff : 0 ≤ (Real.exp (2 * M * L) * (2 * M + B)) * eps * ell :=
    (abs_nonneg _).trans hbound
  have h := (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ g * r * v)).trans
    (mul_le_mul_of_nonneg_right hbase hCoeff)
  convert h using 1
  ring

/-- IIF-R (f3) quantitative proof step (II-F-CLOSE section 3.4):
the frozen wave equations, the two log bootstrap rows and the already
obtained relative radius estimate give the strengthened mixed-radius
bound without a |V| term. The logarithm is absorbed with exactly the
source theta inverse. This does not assert (f1) or (f2). -/
theorem iifR_mixed_bound_from_log_inputs {Lambda eps U a theta M B L A : ℝ}
    {D De : Set (ℝ × ℝ)} {O r phi Oe re phie : ℝ × ℝ → ℝ}
    {p pe : ℝ × ℝ}
    (hs : IsDoubleNullSolution 2 Lambda D O r phi)
    (hse : IsDoubleNullSolution 2 Lambda De Oe re phie)
    (hp : p ∈ D) (hpe : pe ∈ De)
    (hi : p ∈ closure (interior D)) (hie : pe ∈ closure (interior De))
    (hr : 0 < r p) (hv : 0 < partialV D r p) (hve : 0 < partialV De re pe)
    (hU : 0 < U) (hU1 : U ≤ 1)
    (ht : 0 < theta) (ht1 : theta ≤ 1)
    (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hScale : eps * (1 + Real.log (1 / U)) ≤ L)
    (hGamma : |Real.log (bondiGamma De Oe re pe / bondiGamma D O r p)| ≤
      M * eps * (1 + Real.log (1 / U)))
    (hRadial : |Real.log (partialV De re pe) - Real.log (partialV D r p)| ≤
      M * eps * (1 + Real.log (1 / U)))
    (hRadius : |(re pe - r p) / r p| ≤ B * eps * (1 + Real.log (1 / U)))
    (hrU : r p ≤ U) (hLapse : O p ≤ A * U ^ a) :
    |partialV De (partialU De re) pe - partialV D (partialU D r) p| ≤
      (|Lambda| / 2 * A * Real.exp (2 * M * L) * (2 * M + B)) *
        theta⁻¹ * eps * U ^ (a + 1 - theta) := by
  have hg : 0 < bondiGamma D O r p := div_pos (hs.2.2.2.2.2.1 p hp) hv
  have hge : 0 < bondiGamma De Oe re pe := div_pos (hse.2.2.2.2.2.1 pe hpe) hve
  have hLapse' : bondiGamma D O r p * partialV D r p ≤ A * U ^ a := by
    simpa only [bondiGamma, div_mul_cancel₀ _ hv.ne'] using hLapse
  have hprod := iifR_product_log_bound hg hge hr hv hve hU hM hA
    hScale hGamma hRadial hRadius hrU hLapse'
  have hLog := Rrx294.rrP_one_add_log_le (one_div_pos.mpr hU) ht ht1
  have hInv : (1 / U) ^ theta = U ^ (-theta) := by
    rw [one_div, Real.inv_rpow hU.le, Real.rpow_neg hU.le]
  rw [hInv] at hLog
  have hid : partialV De (partialU De re) pe - partialV D (partialU D r) p =
      Lambda / 2 * (bondiGamma De Oe re pe * re pe * partialV De re pe -
        bondiGamma D O r p * r p * partialV D r p) := by
    have hw := (hs.2.2.2.2.2.2 p hp).2.1
    have hwe := (hse.2.2.2.2.2.2 pe hpe).2.1
    rw [DoubleNull.partialU_partialV_comm (hs.2.2.2.1.of_le (by norm_num)) hs.2.1 hp hi] at hw
    rw [DoubleNull.partialU_partialV_comm (hse.2.2.2.1.of_le (by norm_num)) hse.2.1 hpe hie] at hwe
    simp only [bondiGamma]
    field_simp [hv.ne', hve.ne']
    nlinarith only [hw, hwe]
  have hCoeff : 0 ≤ (A * Real.exp (2 * M * L) * (2 * M + B)) * eps := by
    have hh := (abs_nonneg _).trans hprod
    have hEllPos : 0 < 1 + Real.log (1 / U) := by
      have hh' := Real.log_nonneg ((one_le_div hU).2 hU1)
      linarith only [hh']
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left hh (Real.rpow_pos_of_pos hU _)) hEllPos
  have hmul := mul_le_mul_of_nonneg_left hLog hCoeff
  have hlast : U ^ (-theta) * U ^ (a + 1) = U ^ (a + 1 - theta) := by
    rw [← Real.rpow_add hU]
    congr 1
    ring
  rw [hid, abs_mul, abs_div]
  norm_num only [show |(2 : ℝ)| = 2 by norm_num]
  calc
    _ ≤ |Lambda| / 2 * ((A * Real.exp (2 * M * L) * (2 * M + B)) * eps *
        (1 + Real.log (1 / U)) * U ^ (a + 1)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ |Lambda| / 2 * (((A * Real.exp (2 * M * L) * (2 * M + B)) * eps *
        (theta⁻¹ * U ^ (-theta))) * U ^ (a + 1)) := by gcongr
    _ = _ := by rw [mul_assoc _ _ (U ^ (a + 1)), mul_assoc (theta⁻¹) _ _, hlast]; ring

end CriticalCollapse.MiscBGB
