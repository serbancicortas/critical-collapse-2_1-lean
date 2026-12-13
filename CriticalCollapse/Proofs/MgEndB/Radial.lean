module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory

/-- Analytic step for MG-HOLDER: integrate a
radial derivative bounded by `C r^(-1+α)+D`, including the centre endpoint.
The derivative in the assumption is within the full closed radial slice. -/
theorem radial_variation {f : ℝ → ℝ} {R x C D α : ℝ}
    (hα : 0 < α) (hx : x ∈ Icc 0 R)
    (hc : ContinuousOn f (Icc 0 R))
    (hd : DifferentiableOn ℝ f (Ioo 0 R))
    (hb : ∀ t ∈ Ioo 0 R,
      |derivWithin f (Icc 0 R) t| ≤ C * t ^ (-1 + α) + D) :
    |f x - f 0| ≤ C / α * x ^ α + D * x := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (-1 + α)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h := norm_sub_le_integral_of_norm_deriv_le_of_le hx.1
    (hc.mono (Icc_subset_Icc_right hx.2))
    (hd.mono (Ioo_subset_Ioo_right hx.2))
    (Filter.Eventually.of_forall (fun t (ht : t ∈ Ioo 0 x) => by
      have htR : t ∈ Ioo 0 R := ⟨ht.1,ht.2.trans_le hx.2⟩
      simpa only [Real.norm_eq_abs, derivWithin_of_mem_nhds
        (Icc_mem_nhds htR.1 htR.2)] using hb t htR))
    ((hi.const_mul C).add (intervalIntegrable_const :
      IntervalIntegrable (fun _ : ℝ => D) volume 0 x))
  rw [intervalIntegral.integral_add (hi.const_mul C) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1 < -1 + α))] at h
  have he : -1 + α + 1 = α := by ring
  simp only [he,Real.zero_rpow hα.ne',sub_zero,intervalIntegral.integral_const,
    smul_eq_mul,Real.norm_eq_abs] at h
  convert h using 1
  ring

/-- Analytic step for MG-HOLDER: the first source
Hölder estimate has its literal coefficient `2 K / σ`. -/
theorem radial_holder_w {w : ℝ → ℝ} {R x K σ : ℝ}
    (hσ : 0 < σ) (hx : x ∈ Icc 0 R)
    (hc : ContinuousOn w (Icc 0 R))
    (hd : DifferentiableOn ℝ w (Ioo 0 R))
    (hb : ∀ t ∈ Ioo 0 R,
      |derivWithin w (Icc 0 R) t| ≤ K * t ^ (-1 + σ / 2)) :
    |w x - w 0| ≤ (2 * K / σ) * x ^ (σ / 2) := by
  have h := radial_variation (D := 0) (by linarith : 0 < σ / 2) hx hc hd
    (by simpa only [add_zero] using hb)
  convert h using 1
  ring

/-- Analytic step for MG-HOLDER: integrate the
third source clause to obtain the fourth, with the same source constants. -/
theorem radial_holder_X {X : ℝ → ℝ} {R x K σ Λ A δ : ℝ}
    (hσ : 0 < σ) (hx : x ∈ Icc 0 R)
    (hc : ContinuousOn X (Icc 0 R))
    (hd : DifferentiableOn ℝ X (Ioo 0 R))
    (hb : ∀ t ∈ Ioo 0 R, |derivWithin X (Icc 0 R) t| ≤
      3 * K * t ^ (-1 + σ / 2) + 2 * |Λ| * A / δ) :
    |X x - X 0| ≤ (6 * K / σ) * x ^ (σ / 2) + (2 * |Λ| * A / δ) * x := by
  have h := radial_variation (by linarith : 0 < σ / 2) hx hc hd hb
  convert h using 1
  ring

/-- Analytic step for MG-HOLDER ( and B1-ξ):
integrating the radial derivative of `r ξ` gives the stated ξ bound.
The derivative and continuity assumptions are on the closed source slice. -/
theorem radial_holder_xi {ξ : ℝ → ℝ} {R x K α : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K) (hx : x ∈ Icc 0 R)
    (hzero : ξ 0 = 0) (hc : ContinuousOn ξ (Icc 0 R))
    (hd : DifferentiableOn ℝ (fun t => t * ξ t) (Ioo 0 R))
    (hb : ∀ t ∈ Ioo 0 R,
      |derivWithin (fun s => s * ξ s) (Icc 0 R) t| ≤ K * t ^ α) :
    |ξ x| ≤ K * x ^ α := by
  rcases hx.1.eq_or_lt with h0 | hpos
  · rw [← h0,hzero,abs_zero,Real.zero_rpow hα.ne',mul_zero]
  · have hh := radial_variation (f := fun t => t * ξ t) (C := K) (D := 0)
      (by linarith : 0 < 1 + α) hx (continuousOn_id.mul hc) hd
      (by simpa only [show -1 + (1 + α) = α by ring,add_zero] using hb)
    have hr : x ^ (1 + α) = x * x ^ α := by
      rw [Real.rpow_add hpos,Real.rpow_one]
    simp only [zero_mul,sub_zero,abs_mul,abs_of_pos hpos,zero_mul,add_zero,hr] at hh
    have hcoef : K / (1 + α) ≤ K := div_le_self hK (by linarith)
    have hp : 0 ≤ x ^ α := Real.rpow_nonneg hpos.le _
    have hright : K / (1 + α) * (x * x ^ α) ≤ K * (x * x ^ α) :=
      mul_le_mul_of_nonneg_right hcoef (mul_nonneg hpos.le hp)
    have hh' := hh.trans hright
    nlinarith only [hh',hpos]

/-- Pointwise algebra in MG-HOLDER: B1, B3,
the ξ bound, and the lower-order `|r X| ≤ A` estimate give the literal
third source bound. This helper introduces no derivative convention. -/
theorem radial_X_derivative_bound {r gb γ X Xr wr ξ K α Λ A δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ)
    (hgb : 1 ≤ gb) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / δ)
    (hwr : |wr| ≤ K * r ^ (-1 + α)) (hξ : |ξ| ≤ K * r ^ α)
    (hX : |r * X| ≤ A)
    (hB1 : gb * Xr = 2 * wr + ξ / r - (|Λ| * r * γ) * X) :
    |Xr| ≤ 3 * K * r ^ (-1 + α) + 2 * |Λ| * A / δ := by
  have hgb0 : 0 ≤ gb := by linarith only [hgb]
  have hp : r ^ α / r = r ^ (-1 + α) := by
    rw [← Real.rpow_sub_one hr.ne']
    congr 1
    ring
  have hξ' : |ξ / r| ≤ K * r ^ (-1 + α) := by
    rw [abs_div,abs_of_pos hr]
    calc |ξ| / r ≤ (K * r ^ α) / r := div_le_div_of_nonneg_right hξ hr.le
      _ = K * r ^ (-1 + α) := by rw [mul_div_assoc,hp]
  have hterm : |(|Λ| * r * γ) * X| ≤ 2 * |Λ| * A / δ := by
    have he : (|Λ| * r * γ) * X = (|Λ| * γ) * (r * X) := by ring
    rw [he,abs_mul,abs_of_nonneg (mul_nonneg (abs_nonneg Λ) hγ0)]
    calc |Λ| * γ * |r * X| ≤ |Λ| * (2 / δ) * A := by gcongr
      _ = 2 * |Λ| * A / δ := by ring
  have hlo : |Xr| ≤ |gb * Xr| := by
    rw [abs_mul,abs_of_nonneg hgb0]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hgb (abs_nonneg Xr)
  have htri : |gb * Xr| ≤ 2 * |wr| + |ξ / r| + |(|Λ| * r * γ) * X| := by
    rw [hB1]
    calc |2 * wr + ξ / r - (|Λ| * r * γ) * X| ≤
        |2 * wr + ξ / r| + |(|Λ| * r * γ) * X| := abs_sub _ _
      _ ≤ |2 * wr| + |ξ / r| + |(|Λ| * r * γ) * X| := by gcongr; exact abs_add_le _ _
      _ = _ := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hlo,htri,hwr,hξ',hterm]

/-- Analytic absorption step for MG-CENTRE-VALUE:
the generator inequality gives exactly the stated uniform centre constant. -/
theorem centre_absorption {M X₀ H K r σ Λ A δ : ℝ}
    (h : M ≤ X₀ + (M + H) / 2 + (501 / 1000 : ℝ) *
      (24 * K * r ^ (σ / 2) / σ ^ 2 + 4 * |Λ| * A * r / δ)) :
    M ≤ 2 * X₀ + H + (1002 / 1000 : ℝ) *
      (24 * K * r ^ (σ / 2) / σ ^ 2 + 4 * |Λ| * A * r / δ) := by
  linarith only [h]

end CriticalCollapse.MgEndB
