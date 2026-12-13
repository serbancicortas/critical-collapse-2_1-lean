module

public import CriticalCollapse.Proofs.MgEndB.Radial

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory

/-- MASS-GAP L725, B1-out: the normalized radial average with kernel
s^(-1/2) preserves an absolute bound. The singular kernel is integrated
explicitly; no estimate on an unweighted average is substituted. -/
theorem radial_weighted_average_bound {f : ℝ → ℝ} {b M : ℝ}
    (hb : 0 < b) (hf : ∀ x ∈ Ioc 0 b, |f x| ≤ M) :
    |(2 * Real.sqrt b)⁻¹ * ∫ x in (0 : ℝ)..b, f x * (Real.sqrt x)⁻¹| ≤ M := by
  have hk : IntervalIntegrable (fun x : ℝ => x ^ (-(1/2 : ℝ))) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hnorm : ∀ x ∈ Ioc 0 b,
      ‖f x * (Real.sqrt x)⁻¹‖ ≤ M * x ^ (-(1/2 : ℝ)) := by
    intro x hx
    rw [Real.norm_eq_abs,abs_mul,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sqrt_eq_rpow,Real.rpow_neg hx.1.le]
    exact mul_le_mul_of_nonneg_right (hf x hx) (inv_nonneg.mpr (Real.rpow_nonneg hx.1.le _))
  have hi := intervalIntegral.norm_integral_le_of_norm_le hb.le
    (Filter.Eventually.of_forall hnorm) (hk.const_mul M)
  rw [Real.norm_eq_abs,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1/2 : ℝ)))] at hi
  norm_num at hi
  rw [abs_mul,abs_inv,abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt b)]
  have he : b ^ (1/2 : ℝ) = Real.sqrt b := (Real.sqrt_eq_rpow b).symm
  rw [he] at hi
  have hs : 0 < 2 * Real.sqrt b := by positivity
  have hh := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hs.le)
  calc
    (2 * Real.sqrt b)⁻¹ * |∫ x in (0 : ℝ)..b, f x * (Real.sqrt x)⁻¹| ≤
        (2 * Real.sqrt b)⁻¹ * (M * (Real.sqrt b * 2)) := by
          convert hh using 1
          ring
    _ = M := by field_simp

/-- MASS-GAP L327 and L725: (S1) implies the precise 1.002 bound on
γbar used in the 0.501 estimate, for every smaller radius. -/
theorem small_radius_gammabar_bound {Λ δ rs y g : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hrs : 0 ≤ rs) (hy : y ∈ Icc 0 rs)
    (hS1 : rs ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    (hg : g ≤ 1 + |Λ| * y ^ 2 / δ) : g ≤ (1002 / 1000 : ℝ) := by
  have hden : 0 < 2000 * (1 + |Λ|) := by positivity
  have hmul := (le_div_iff₀ hden).mp hS1
  have hd3 : δ ^ 3 ≤ δ := by
    calc δ ^ 3 ≤ δ ^ 1 := pow_le_pow_of_le_one hδ.le hδ1 (by norm_num)
      _ = δ := pow_one _
  have hrs1 : rs ≤ 1 := by nlinarith [abs_nonneg Λ]
  have hy2 : y ^ 2 ≤ rs := by nlinarith [hy.1,hy.2]
  have hLy : |Λ| * y ^ 2 ≤ δ / 2000 := by
    have hmul' := mul_le_mul_of_nonneg_left hy2 (abs_nonneg Λ)
    nlinarith [mul_nonneg hrs (abs_nonneg Λ)]
  have hfrac : |Λ| * y ^ 2 / δ ≤ 1 / 2000 := (div_le_iff₀ hδ).mpr (by linarith)
  linarith only [hg,hfrac]

end CriticalCollapse.MgEndB
