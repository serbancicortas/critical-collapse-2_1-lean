module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripRadiusError
public import CriticalCollapse.Proofs.NCData.DifferenceOperators

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Gt36

/-- Graph node IIF-R, common-chart logarithm (II-F-CLOSE section 3.1):
subtracting the logarithm of the actual chart multiplier converts the
own-chart radial bootstrap into the common-chart radial bootstrap. -/
theorem iifR_common_radial_log {v ve mu eps ell M N T : ℝ}
    (hve : 0 < ve) (hmu : 0 < mu)
    (hM : 0 ≤ M) (he : 0 ≤ eps) (hell : ell ≤ T)
    (hOwn : |Real.log (mu * ve) - Real.log v| ≤ M * eps * ell)
    (hChart : |Real.log mu| ≤ N * eps * T) :
    |Real.log ve - Real.log v| ≤ (M + N) * eps * T := by
  have htri := abs_sub (Real.log (mu * ve) - Real.log v) (Real.log mu)
  rw [Real.log_mul hmu.ne' hve.ne'] at htri
  have heq : Real.log mu + Real.log ve - Real.log v - Real.log mu =
      Real.log ve - Real.log v := by ring
  rw [heq] at htri
  have hOwn' := hOwn.trans (mul_le_mul_of_nonneg_left hell (mul_nonneg hM he))
  rw [Real.log_mul hmu.ne' hve.ne'] at hOwn'
  linarith only [htri, hOwn', hChart]

/-- Graph node IIF-R, radius derivative majorant (II-F-CLOSE section
3.2): the positive radial Jacobians and the logarithmic bootstrap give
the absolute derivative difference. No derivative estimate is assumed. -/
theorem iifR_radial_difference_log {v ve eps ell M L A X Y : ℝ}
    (hv : 0 < v) (hve : 0 < ve) (hM : 0 ≤ M)
    (he : 0 ≤ eps) (hell : 0 ≤ ell)
    (hScale : eps * ell ≤ L)
    (hRadial : |Real.log ve - Real.log v| ≤ M * eps * ell)
    (hBackground : v ≤ A * (X + Y)) :
    |ve - v| ≤ (A * Real.exp (M * L) * M) * eps * ((X + Y) * ell) := by
  have hBound : |Real.log ve - Real.log v| ≤ M * L :=
    hRadial.trans (by nlinarith only [mul_le_mul_of_nonneg_left hScale hM])
  have hh := Rrx294.rrP_exp_sub_one hBound
  have hid : ve - v = v * (Real.exp (Real.log ve - Real.log v) - 1) := by
    rw [Real.exp_sub, Real.exp_log hve, Real.exp_log hv]
    field_simp
  rw [hid, abs_mul, abs_of_pos hv]
  have h0 : 0 ≤ Real.exp (M * L) * (M * eps * ell) := by positivity
  calc
    _ ≤ v * (Real.exp (M * L) * (M * eps * ell)) :=
      mul_le_mul_of_nonneg_left
        (hh.trans (mul_le_mul_of_nonneg_left hRadial (Real.exp_pos _).le)) hv.le
    _ ≤ (A * (X + Y)) * (Real.exp (M * L) * (M * eps * ell)) :=
      mul_le_mul_of_nonneg_right hBackground h0
    _ = _ := by ring

/-- Graph node IIF-R, common-chart radius wave identity
(II-F-CLOSE section 3.3): both solutions use the same frozen domain
and outgoing coordinate. The mixed partial is obtained from the
frozen wave equations and Schwarz commutation. -/
theorem iifR_common_wave_log {Lambda U a eps ell M B L A : ℝ}
    {D : Set (ℝ × ℝ)} {O r phi Oe re phie : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hs : IsDoubleNullSolution 2 Lambda D O r phi)
    (hse : IsDoubleNullSolution 2 Lambda D Oe re phie)
    (hp : p ∈ D) (hi : p ∈ closure (interior D))
    (hr : 0 < r p) (hv : 0 < partialV D r p) (hve : 0 < partialV D re p)
    (hU : 0 < U) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hScale : eps * ell ≤ L)
    (hGamma : |Real.log (bondiGamma D Oe re p / bondiGamma D O r p)| ≤ M * eps * ell)
    (hRadial : |Real.log (partialV D re p) - Real.log (partialV D r p)| ≤ M * eps * ell)
    (hRadius : |(re p - r p) / r p| ≤ B * eps * ell)
    (hrU : r p ≤ U) (hLapse : O p ≤ A * U ^ a) :
    |partialV D (partialU D re) p - partialV D (partialU D r) p| ≤
      (|Lambda| / 2 * A * Real.exp (2 * M * L) * (2 * M + B)) * eps * ell * U ^ (a + 1) := by
  have hg := div_pos (hs.2.2.2.2.2.1 p hp) hv
  have hge := div_pos (hse.2.2.2.2.2.1 p hp) hve
  have hLapse' : bondiGamma D O r p * partialV D r p ≤ A * U ^ a := by
    simpa only [bondiGamma, div_mul_cancel₀ _ hv.ne'] using hLapse
  have hprod := iifR_product_log_bound hg hge hr hv hve hU hM hA
    hScale hGamma hRadial hRadius hrU hLapse'
  have hw := (hs.2.2.2.2.2.2 p hp).2.1
  have hwe := (hse.2.2.2.2.2.2 p hp).2.1
  rw [DoubleNull.partialU_partialV_comm (hs.2.2.2.1.of_le (by norm_num)) hs.2.1 hp hi] at hw
  rw [DoubleNull.partialU_partialV_comm (hse.2.2.2.1.of_le (by norm_num)) hse.2.1 hp hi] at hwe
  have hid : partialV D (partialU D re) p - partialV D (partialU D r) p =
      Lambda / 2 * (bondiGamma D Oe re p * re p * partialV D re p -
        bondiGamma D O r p * r p * partialV D r p) := by
    simp only [bondiGamma]
    field_simp [hv.ne', hve.ne']
    nlinarith only [hw, hwe]
  rw [hid, abs_mul, abs_div]
  norm_num only [show |(2 : ℝ)| = 2 by norm_num]
  calc
    _ ≤ |Lambda| / 2 * ((A * Real.exp (2 * M * L) * (2 * M + B)) * eps * ell * U ^ (a + 1)) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = _ := by ring

/-- Graph node IIF-R, own-chart wave identity (II-F-CLOSE equation
3.4.1): the source difference operator scales only the perturbed
mixed derivative. In particular no extra multiplier remains on the
background term. This lemma also proves its quantitative log bound. -/
theorem iifR_own_wave_log {Lambda U a eps ell M B L A mu : ℝ}
    {D : Set (ℝ × ℝ)} {O r phi Oe re phie : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hs : IsDoubleNullSolution 2 Lambda D O r phi)
    (hse : IsDoubleNullSolution 2 Lambda D Oe re phie)
    (hp : p ∈ D) (hi : p ∈ closure (interior D))
    (hr : 0 < r p) (hv : 0 < partialV D r p) (hve : 0 < partialV D re p)
    (hmu : 0 < mu) (hU : 0 < U) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hScale : eps * ell ≤ L)
    (hGamma : |Real.log (bondiGamma D Oe re p / bondiGamma D O r p)| ≤ M * eps * ell)
    (hRadial : |Real.log (mu * partialV D re p) - Real.log (partialV D r p)| ≤ M * eps * ell)
    (hRadius : |(re p - r p) / r p| ≤ B * eps * ell)
    (hrU : r p ≤ U) (hLapse : O p ≤ A * U ^ a) :
    (mu * partialV D (partialU D re) p - partialV D (partialU D r) p =
      (Lambda / 2) * bondiGamma D O r p * r p * partialV D r p *
        ((1 + (bondiGamma D Oe re p / bondiGamma D O r p - 1)) *
          (1 + (re p - r p) / r p) *
          Real.exp (Real.log (mu * partialV D re p) - Real.log (partialV D r p)) - 1)) ∧
    |mu * partialV D (partialU D re) p - partialV D (partialU D r) p| ≤
      (|Lambda| / 2 * A * Real.exp (2 * M * L) * (2 * M + B)) * eps * ell * U ^ (a + 1) := by
  have hg : 0 < bondiGamma D O r p := div_pos (hs.2.2.2.2.2.1 p hp) hv
  have hge : 0 < bondiGamma D Oe re p := div_pos (hse.2.2.2.2.2.1 p hp) hve
  have hLapse' : bondiGamma D O r p * partialV D r p ≤ A * U ^ a := by
    simpa only [bondiGamma, div_mul_cancel₀ _ hv.ne'] using hLapse
  have hprod := iifR_product_log_bound hg hge hr hv (mul_pos hmu hve) hU hM hA
    hScale hGamma hRadial hRadius hrU hLapse'
  have hw := (hs.2.2.2.2.2.2 p hp).2.1
  have hwe := (hse.2.2.2.2.2.2 p hp).2.1
  rw [DoubleNull.partialU_partialV_comm (hs.2.2.2.1.of_le (by norm_num)) hs.2.1 hp hi] at hw
  rw [DoubleNull.partialU_partialV_comm (hse.2.2.2.1.of_le (by norm_num)) hse.2.1 hp hi] at hwe
  have hid : mu * partialV D (partialU D re) p - partialV D (partialU D r) p =
      Lambda / 2 * (bondiGamma D Oe re p * re p * (mu * partialV D re p) -
        bondiGamma D O r p * r p * partialV D r p) := by
    simp only [bondiGamma]
    field_simp [hv.ne', hve.ne']
    nlinarith only [hw, hwe, congrArg (fun x : ℝ => mu * x) hwe]
  refine ⟨?_, ?_⟩
  · rw [hid, iifR_factorization hg.ne' hr.ne' hv (mul_pos hmu hve)]
    ring
  · rw [hid, abs_mul, abs_div]
    norm_num only [show |(2 : ℝ)| = 2 by norm_num]
    convert mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ |Lambda| / 2) using 1 <;> ring

end CriticalCollapse.MiscBGB
