module

public import CriticalCollapse.Proofs.FlaCm3.Local
public import CriticalCollapse.Proofs.Abel2.SupBounds

/-!
# FL-AB: regularizing the fixed kernel by x = 1-y^2

Source:. This substitution makes the integrable
endpoint singularity disappear, permitting arbitrary-order differentiation.
-/

@[expose] public section

namespace CriticalCollapse.Flat

open Real Set MeasureTheory intervalIntegral

/-- Graph node FL-AB: the substitution 1-y^2
maps the open unit interval bijectively onto itself. -/
theorem flAb_kernel_image : (fun y : ℝ => 1 - y ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    constructor <;> nlinarith [hy.1, hy.2]
  · intro hx
    rcases hx with ⟨hx0, hx1⟩
    refine ⟨√(1 - x), ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩, ?_⟩
    · have hs := Real.sq_sqrt (by linarith : 0 ≤ 1 - x)
      nlinarith [Real.sqrt_nonneg (1 - x)]
    · dsimp only
      rw [Real.sq_sqrt (by linarith : 0 ≤ 1 - x)]
      ring

/-- Graph node FL-AB: the fixed singular kernel
is an ordinary integral after x=1-y^2, with no assumptions on the integrand. -/
theorem flAb_kernel_substitution (g : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, g x * (1 - x) ^ (-(1 / 2 : ℝ))) =
      2 * ∫ y in (0 : ℝ)..1, g (1 - y ^ 2) := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  conv_lhs => rw [← flAb_kernel_image]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun y _ => (by
      convert ((hasDerivAt_id y).pow 2).const_sub 1 using 1 <;>
        norm_num [Pi.pow_apply, neg_mul]
      : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * y) y).hasDerivWithinAt)
    (by
      intro x hx y hy h
      dsimp only at h
      nlinarith [hx.1, hy.1])]
  rw [← MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  have he : (y ^ 2) ^ (-(1 / 2 : ℝ)) = y⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.1.le]
    norm_num
    exact Real.rpow_neg_one _
  simp only [smul_eq_mul, sub_sub_cancel]
  rw [he, abs_of_neg (by linarith [hy.1] : -2 * y < 0)]
  field_simp [ne_of_gt hy.1]

/--: H^(a)(tau), the fixed-kernel integral with
weight x^a. The source derivative is supplied as the function G. -/
noncomputable def flatKernelIntegral (a : ℕ) (G : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ a * G (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))

/-- Graph node FL-AB: the regular form of each
weighted fixed-kernel integral. -/
theorem flAb_kernel_eq (a : ℕ) (G : ℝ → ℝ) (τ : ℝ) :
    flatKernelIntegral a G τ =
      2 * ∫ y in (0 : ℝ)..1, (1 - y ^ 2) ^ a * G (τ * (1 - y ^ 2)) :=
  flAb_kernel_substitution (fun x => x ^ a * G (τ * x))

/-- Graph node FL-AB: continuous data give
continuous weighted kernel integrals on all of R. -/
theorem flAb_kernel_continuous (a : ℕ) {G : ℝ → ℝ} (hG : Continuous G) :
    Continuous (flatKernelIntegral a G) := by
  change Continuous (fun τ => flatKernelIntegral a G τ)
  simp_rw [flAb_kernel_eq]
  apply continuous_const.mul
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by fun_prop) _ _

/-- Graph node FL-AB: each derivative introduces
one additional power of x under the fixed-kernel integral. -/
theorem flAb_kernel_hasDerivAt (a : ℕ) {G G' : ℝ → ℝ}
    (hG : ∀ y, HasDerivAt G (G' y) y) (hG' : Continuous G') (τ : ℝ) :
    HasDerivAt (flatKernelIntegral a G) (flatKernelIntegral (a + 1) G' τ) τ := by
  have h := (hasDerivAt_integral_affine hG hG'
    (φ := fun y : ℝ => (1 - y ^ 2) ^ a)
    (a := fun _ => 0) (e := fun y : ℝ => 1 - y ^ 2)
    (by fun_prop) continuous_const (by fun_prop) 0 1 τ).const_mul 2
  have he : flatKernelIntegral a G =
      (fun τ => 2 * ∫ y in (0 : ℝ)..1,
        (1 - y ^ 2) ^ a * G (0 + τ * (1 - y ^ 2))) := by
    funext τ
    simp only [zero_add, flAb_kernel_eq]
  rw [he]
  convert h using 1
  rw [flAb_kernel_eq]
  simp only [zero_add, pow_succ]

/-- Graph node FL-AB: arbitrary finite-order
regularity of the fixed-kernel integral, proved by differentiation induction. -/
theorem flAb_kernel_contDiff (n a : ℕ) {G : ℝ → ℝ} (hG : ContDiff ℝ n G) :
    ContDiff ℝ n (flatKernelIntegral a G) := by
  induction n generalizing a G with
  | zero => exact contDiff_zero.mpr (flAb_kernel_continuous a hG.continuous)
  | succ n ih =>
    have hG1 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) G := by
      convert hG using 1; norm_cast
    obtain ⟨hd, -, hdc⟩ := contDiff_succ_iff_deriv.mp hG1
    have hh := flAb_kernel_hasDerivAt a (fun y => (hd y).hasDerivAt) hdc.continuous
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_deriv]
    refine ⟨fun τ => (hh τ).differentiableAt, by simp, ?_⟩
    have he : deriv (flatKernelIntegral a G) = flatKernelIntegral (a + 1) (deriv G) :=
      funext fun τ => (hh τ).deriv
    rw [he]
    exact ih (a + 1) hdc

/-- Graph node FL-AB: the jth derivative of H
is the fixed-kernel integral of x^j G^(j). -/
theorem flAb_kernel_iterated (j a : ℕ) {G : ℝ → ℝ} (hG : ContDiff ℝ j G) :
    iteratedDeriv j (flatKernelIntegral a G) =
      flatKernelIntegral (a + j) (iteratedDeriv j G) := by
  induction j generalizing a G with
  | zero => simp
  | succ j ih =>
    have hG1 : ContDiff ℝ ((j : WithTop ℕ∞) + 1) G := by
      convert hG using 1; norm_cast
    obtain ⟨hd, -, hdc⟩ := contDiff_succ_iff_deriv.mp hG1
    have he : deriv (flatKernelIntegral a G) = flatKernelIntegral (a + 1) (deriv G) :=
      funext fun τ =>
        (flAb_kernel_hasDerivAt a (fun y => (hd y).hasDerivAt) hdc.continuous τ).deriv
    rw [iteratedDeriv_succ', he, ih (a + 1) hdc, iteratedDeriv_succ']
    congr 1
    omega

/-- Graph node FL-AB: Leibniz for the affine
factor tau in (star), with only the two nonzero affine derivatives retained. -/
theorem flAb_mul_iterated (j : ℕ) {H : ℝ → ℝ} (hH : ContDiff ℝ (j + 1 : ℕ) H)
    (τ : ℝ) :
    iteratedDeriv (j + 1) (fun z => z * H z) τ =
      ((j + 1 : ℕ) : ℝ) * iteratedDeriv j H τ +
        τ * iteratedDeriv (j + 1) H τ := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hH.contDiffAt]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp [iteratedDeriv_fun_id, Nat.choose_one_right, add_comm]

/-- Graph node FL-AB: a fixed-kernel integral
has sup bound twice the source bound, uniformly in its nonnegative power weight. -/
theorem flAb_kernel_bound {ℓ τ M : ℝ} {G : ℝ → ℝ}
    (hτ : τ ∈ Icc 0 ℓ) (hG : ∀ x ∈ Icc 0 ℓ, |G x| ≤ M) (a : ℕ) :
    |flatKernelIntegral a G τ| ≤ 2 * M := by
  rw [flAb_kernel_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  have hbound : ∀ y ∈ uIoc (0 : ℝ) 1,
      ‖(1 - y ^ 2) ^ a * G (τ * (1 - y ^ 2))‖ ≤ M := by
    intro y hy
    rw [uIoc_of_le zero_le_one] at hy
    have hy0 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hy1 : 1 - y ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
    have hmem : τ * (1 - y ^ 2) ∈ Icc 0 ℓ :=
      ⟨mul_nonneg hτ.1 hy0, (mul_le_of_le_one_right hτ.1 hy1).trans hτ.2⟩
    rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hy0]
    have hp : (1 - y ^ 2) ^ a ≤ 1 := pow_le_one₀ hy0 hy1
    calc
      (1 - y ^ 2) ^ a * ‖G (τ * (1 - y ^ 2))‖ ≤
          1 * ‖G (τ * (1 - y ^ 2))‖ :=
        mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ ≤ M := by simpa only [one_mul, Real.norm_eq_abs] using hG _ hmem
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

end CriticalCollapse.Flat
