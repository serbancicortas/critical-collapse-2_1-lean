module

public import CriticalCollapse.Proofs.Mgi284.H2GammaBar

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set MeasureTheory

/-- Graph node `MG-H2#coeff-kappa`: integration
of |∂uγ|≤c₁r^(ρ/2)E gives the gamma-bar coefficient with the exact source
factor 1/2, since 2+ρ/2≥2. -/
theorem mgH2_gammaBar_radial_bound {b ρ L C E : ℝ} {f : ℝ → ℝ}
    (hb : 0 < b) (hρ : 0 ≤ ρ) (hL : 0 ≤ L) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hf : ContinuousOn f (Icc 0 b))
    (hpt : ∀ y ∈ Ioc 0 b, |f y| ≤ C * y ^ (ρ / 2) * E) :
    |∫ y in (0 : ℝ)..b, L * y * f y| ≤ L * C / 2 * b ^ (2 + ρ / 2) * E := by
  have hFi : IntervalIntegrable (fun y => |L * y * f y|) volume 0 b :=
    (((continuousOn_const.mul continuousOn_id).mul hf).abs).intervalIntegrable_of_Icc hb.le
  have hpi : IntervalIntegrable (fun y : ℝ => y ^ (1 + ρ / 2)) volume 0 b :=
    (continuousOn_id.rpow_const (fun _ _ => Or.inr (by linarith))).intervalIntegrable_of_Icc hb.le
  have he := intervalIntegral.integral_mono_on_of_le_Ioo hb.le hFi (hpi.const_mul (L * C * E)) (fun y hy => ?_)
  swap
  · rw [abs_mul,abs_mul,abs_of_nonneg hL,abs_of_pos hy.1]
    have hh := mul_le_mul_of_nonneg_left (hpt y ⟨hy.1,hy.2.le⟩) (mul_nonneg hL hy.1.le)
    have hp : y ^ (1 + ρ / 2) = y * y ^ (ρ / 2) := by rw [Real.rpow_add hy.1,Real.rpow_one]
    rw [hp]
    convert hh using 1; ring
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (show (-1 : ℝ) < 1 + ρ / 2 by linarith))] at he
  have hp : (1 + ρ / 2 : ℝ) + 1 = 2 + ρ / 2 := by ring
  rw [hp,Real.zero_rpow (by linarith : (2 + ρ / 2 : ℝ) ≠ 0),sub_zero] at he
  have hden : (0 : ℝ) < 2 + ρ / 2 := by linarith
  have hN : 0 ≤ L * C * E * b ^ (2 + ρ / 2) := by positivity
  have hh : L * C * E * b ^ (2 + ρ / 2) / (2 + ρ / 2) ≤
      L * C * E * b ^ (2 + ρ / 2) / 2 :=
    div_le_div_of_nonneg_left hN (by norm_num) (by linarith)
  have hnorm := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hb.le (f := fun y => L * y * f y)
  calc _ ≤ ∫ y in (0 : ℝ)..b, |L * y * f y| := hnorm
       _ ≤ L * C * E * b ^ (2 + ρ / 2) / (2 + ρ / 2) := by convert he using 1; ring
       _ ≤ L * C * E * b ^ (2 + ρ / 2) / 2 := hh
       _ = _ := by ring

end CriticalCollapse.Mgi284
