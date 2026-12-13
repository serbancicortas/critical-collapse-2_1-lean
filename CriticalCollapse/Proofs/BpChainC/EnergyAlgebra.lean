module

public import CriticalCollapse.Proofs.Bpx292.Choice

@[expose] public section
namespace CriticalCollapse.BpChainC
open Set

/-- BP-INST#theta-integral-lower-bound: the
pointwise squared triangle inequality, with the source remainder f-g-a. -/
theorem bpInst_theta_triangle (f g a : ℝ) :
    a^2 ≤ 2 * |f - g - a|^2 + 4 * f^2 + 4 * g^2 := by
  rw [sq_abs]
  nlinarith [sq_nonneg (a + 2 * (g - f)), sq_nonneg (f + g)]

/-- BP-INST#theta-integral-lower-bound, integrated squared triangle step
(L.753-755). Continuity is only an analytic helper hypothesis here. -/
theorem bpInst_theta_integrated {v : ℝ} (hv : 0 ≤ v) (f g a : ℝ → ℝ)
    (hf : ContinuousOn f (Icc 0 v)) (hg : ContinuousOn g (Icc 0 v))
    (ha : ContinuousOn a (Icc 0 v)) :
    (∫ t in (0 : ℝ)..v, a t ^ 2) ≤
      2 * (∫ t in (0 : ℝ)..v, |f t - g t - a t|^2) +
      4 * (∫ t in (0 : ℝ)..v, f t^2) + 4 * (∫ t in (0 : ℝ)..v, g t^2) := by
  have h1 : IntervalIntegrable (fun t => a t ^ 2) MeasureTheory.volume 0 v := (ha.pow 2).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hv
  have h2 : IntervalIntegrable (fun t => |f t - g t - a t|^2) MeasureTheory.volume 0 v := (((hf.sub hg).sub ha).abs.pow 2).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hv
  have h3 : IntervalIntegrable (fun t => f t ^ 2) MeasureTheory.volume 0 v := (hf.pow 2).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hv
  have h4 : IntervalIntegrable (fun t => g t ^ 2) MeasureTheory.volume 0 v := (hg.pow 2).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hv
  have hh := intervalIntegral.integral_mono_on hv h1
    (((h2.const_mul 2).add (h3.const_mul 4)).add (h4.const_mul 4))
    (fun t _ => bpInst_theta_triangle (f t) (g t) (a t))
  simpa only [intervalIntegral.integral_add (h2.const_mul 2) (h3.const_mul 4),
    intervalIntegral.integral_add ((h2.const_mul 2).add (h3.const_mul 4)) (h4.const_mul 4),
    intervalIntegral.integral_const_mul, Pi.pow_apply, Pi.sub_apply] using hh

/-- BP-INST#theta-integral-lower-bound (L.755-757): after integrating,
the main term, B4 remainder and BG3 term give the exact coefficient chain. -/
theorem bpInst_theta_lower_algebra {F I A Rem Bg c0 L U V : ℝ}
    (htriangle : A ≤ 2 * Rem + 4 * I + 4 * Bg)
    (hmain : 4 * F * c0 ≤ A)
    (hrem : Rem ≤ F * V)
    (hbg : Bg ≤ F * (40000 * L * U)) :
    F * (c0 - 40000 * L * U - V / 2) ≤ I := by
  nlinarith

/-- BP-INST#theta-integral-lower-bound, explicit threshold (L.756-757),
p=5. P_lambda gives v<=|u|^(1/5), allowing a lambda-free u threshold. -/
theorem bpInst_theta_coefficient {L u v : ℝ} (hL : 0 < L) (hu : u < 0)
    (hv : 0 ≤ v) (hvu : v ≤ |u| ^ (1 / 5 : ℝ))
    (hsmall : |u| ≤ min 1
      ((1 / (8 * Real.exp 2 * (11 : ℝ)) / (40000 * L + 1 / 2))^25)) :
    1 / (8 * Real.exp 2 * (11 : ℝ)) ≤
      1 / (4 * Real.exp 2 * (11 : ℝ)) -
        40000 * L * |u| ^ (1 / 25 : ℝ) - v ^ (1 / 3 : ℝ) / 2 := by
  have habs : 0 < |u| := abs_pos.mpr hu.ne
  have hc : (0 : ℝ) < 1 / (8 * Real.exp 2 * (11 : ℝ)) := by positivity
  have hden : 0 < 40000 * L + 1 / 2 := by positivity
  have hpow := Real.rpow_le_rpow (abs_nonneg u) (hsmall.trans (min_le_right _ _))
    (by norm_num : (0 : ℝ) ≤ 1 / 25)
  have hroot : ((1 / (8 * Real.exp 2 * (11 : ℝ)) / (40000 * L + 1 / 2))^25) ^ (1 / 25 : ℝ) =
      1 / (8 * Real.exp 2 * (11 : ℝ)) / (40000 * L + 1 / 2) := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.pow_rpow_inv_natCast (div_pos hc hden).le (by norm_num : (25 : ℕ) ≠ 0)
  rw [hroot] at hpow
  have hmul := (le_div_iff₀ hden).mp hpow
  have hvpow := Real.rpow_le_rpow hv hvu (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [← Real.rpow_mul (abs_nonneg u), show (1 / 5 : ℝ) * (1 / 3) = 1 / 15 by norm_num] at hvpow
  have hcomp := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg u)
    (hsmall.trans (min_le_left _ _)) (by norm_num : (0 : ℝ) ≤ 1 / 25)
    (by norm_num : (1 / 25 : ℝ) ≤ 1 / 15)
  have heq : 1 / (4 * Real.exp 2 * (11 : ℝ)) = 2 * (1 / (8 * Real.exp 2 * (11 : ℝ))) := by ring
  rw [heq]
  linarith [hvpow.trans hcomp]

/-- BP-INST#eta-delta-estimates, pointwise flux constant (L.758):
the three perturbed bounds give the exact factor 1/(6 gamma0). -/
theorem bpInst_mass_flux_bound {du gammaL gamma0 dv theta eb dm : ℝ}
    (hg0 : 0 < gamma0) (hgL : 0 < gammaL) (heb : 0 ≤ eb)
    (hdu : (1 / 2 : ℝ) ≤ |du|) (hg : gammaL ≤ 2 * gamma0)
    (hdv : eb / 6 ≤ dv)
    (hidentity : dm = 4 * |du| * gammaL⁻¹ * theta^2 * dv) :
    theta^2 * eb / (6 * gamma0) ≤ dm := by
  have hinv : (2 * gamma0)⁻¹ ≤ gammaL⁻¹ := inv_anti₀ hgL hg
  have ha : 0 ≤ |du| := abs_nonneg du
  have hdv0 : 0 ≤ dv := (div_nonneg heb (by norm_num)).trans hdv
  calc
    theta^2 * eb / (6 * gamma0) =
      4 * (1 / 2 : ℝ) * (2 * gamma0)⁻¹ * theta^2 * (eb / 6) := by field_simp; ring
    _ ≤ 4 * |du| * gammaL⁻¹ * theta^2 * dv := by gcongr
    _ = dm := hidentity.symm

/-- BP-INST#eta-delta-estimates (L.758-760), normalization algebra.
The exact curve identity turns the integrated theta bound into the source
negative power of |u|, without changing any constant. -/
theorem bpInst_eta_lower_algebra {L c1 F v u gamma eb rd md : ℝ}
    (hL : 0 < L) (hc : 0 ≤ c1) (hv : 0 ≤ v) (hu : u < 0)
    (hg : 0 < gamma) (heb : 0 ≤ eb) (hr : 0 < rd) (hru : rd ≤ |u|)
    (hid : F * |u| ^ (1 / 25 : ℝ) = v * |u| * gamma)
    (hmd : c1 * F * eb / (6 * gamma) ≤ md) :
    (c1 / (6 * L)) * v * eb * |u| ^ (-1 - 1 / 25 : ℝ) ≤ md / (L * rd^2) := by
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hq : 0 < |u| ^ (1 / 25 : ℝ) := Real.rpow_pos_of_pos hU _
  have hF : F = v * |u| * gamma / |u| ^ (1 / 25 : ℝ) :=
    (eq_div_iff hq.ne').mpr hid
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hpow : |u| ^ (-1 - 1 / 25 : ℝ) = |u|⁻¹ * (|u| ^ (1 / 25 : ℝ))⁻¹ := by
    rw [show (-1 - 1 / 25 : ℝ) = -1 + (-(1 / 25)) by ring,
      Real.rpow_add hU, Real.rpow_neg_one, Real.rpow_neg (abs_nonneg u)]
  have hden : L * rd^2 ≤ L * u^2 := by
    have := sq_le_sq₀ hr.le (abs_nonneg u) |>.mpr hru
    rw [sq_abs] at this
    exact mul_le_mul_of_nonneg_left this hL.le
  calc
    _ = (c1 * F * eb / (6 * gamma)) / (L * u^2) := by
      rw [hpow, hF, abs_of_neg hu]
      field_simp
    _ ≤ (c1 * F * eb / (6 * gamma)) / (L * rd^2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ ≤ _ := div_le_div_of_nonneg_right hmd (by positivity)

/-- BP-INST#eta-delta-estimates (L.761), upper-width normalization.
The cone radius is |u|/2; the increment estimate has coefficient 10. -/
theorem bpInst_delta_upper_algebra {u v eb rd : ℝ} (hu : u < 0)
    (hinc : rd - |u| / 2 ≤ 10 * v * eb) :
    rd / (|u| / 2) - 1 ≤ 20 * v * eb * |u|⁻¹ := by
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have heq : rd / (|u| / 2) - 1 = (rd - |u| / 2) / (|u| / 2) := by
    field_simp
  rw [heq]
  apply (div_le_iff₀ (show 0 < |u| / 2 by positivity)).mpr
  have he : (20 * v * eb * |u|⁻¹) * (|u| / 2) = 10 * v * eb := by
    field_simp
    ring
  rw [he]
  exact hinc

end CriticalCollapse.BpChainC
