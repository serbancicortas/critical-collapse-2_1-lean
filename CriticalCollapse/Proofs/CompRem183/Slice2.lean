module

public import CriticalCollapse.Proofs.CompRem183.Slice
public import CriticalCollapse.Proofs.RiiX2.Expanded

@[expose] public section

namespace CriticalCollapse.CompRem183

open Set MeasureTheory RiiX2

section Slice2

variable {q α a s : ℝ} {I f C : ℝ → ℝ}

/-- The error primitive `J` splits as the primitive of the continuous part plus `log f`
(a consequence of the ODE, `f|_C = 1` and `f > 0`). -/
theorem errorPrimitive_split (hs : s < 0)
    (hC : ∀ u, C u = |u|⁻¹ * ((f u - 1) * |u| ^ (2 - α) - q - α))
    (hint : IntegrableOn I (Icc a s))
    (hGF : ∀ u ∈ Icc a s, HasDerivWithinAt f
      (gfCoefficient q α I f u * f u) (Icc a s) u)
    (h₁ : f s = 1) {u : ℝ} (hu : u ∈ Icc a s) :
    errorPrimitive I s u = errorPrimitive C s u + Real.log (f u) := by
  have hpos := f_pos hs hC hint hGF h₁
  have hfc : ContinuousOn f (Icc a s) := fun u hu => (hGF u hu).continuousWithinAt
  have hCc := contCoeff_continuousOn hs hC hfc
  have hI1 := integral_gf hs hC hint hGF hu.1 hu.2
    (fun x hx => hpos x ⟨hu.1.trans hx.1, hx.2⟩)
  rw [h₁, Real.log_one, zero_sub] at hI1
  have hCi : IntervalIntegrable C volume u s :=
    (hCc.mono (Icc_subset_Icc hu.1 le_rfl)).intervalIntegrable_of_Icc hu.2
  have hIi : IntervalIntegrable I volume u s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu.2).2
      (hint.mono_set (Icc_subset_Icc hu.1 le_rfl))
  have hsplit : ∫ x in u..s, gfCoefficient q α I f x = (∫ x in u..s, C x) - ∫ x in u..s, I x := by
    rw [← intervalIntegral.integral_sub hCi hIi]
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le hu.2] at hx
    exact gf_split hC (ne_of_lt (hx.2.trans_lt hs))
  unfold errorPrimitive
  linarith

/-- The explicit factor with error term `I` equals the one with the continuous part, times `f`. -/
theorem explicitFactor_split (hs : s < 0)
    (hC : ∀ u, C u = |u|⁻¹ * ((f u - 1) * |u| ^ (2 - α) - q - α))
    (hint : IntegrableOn I (Icc a s))
    (hGF : ∀ u ∈ Icc a s, HasDerivWithinAt f
      (gfCoefficient q α I f u * f u) (Icc a s) u)
    (h₁ : f s = 1) {u : ℝ} (hu : u ∈ Icc a s) :
    explicitFactor q α I s u = explicitFactor q α C s u * f u := by
  have hpos := f_pos hs hC hint hGF h₁ u hu
  unfold explicitFactor
  rw [errorPrimitive_split hs hC hint hGF h₁ hu, ← add_assoc,
    Real.exp_add (|u| ^ (2 - α) / (2 - α) + errorPrimitive C s u) (Real.log (f u)),
    Real.exp_log hpos]
  ring

/-- Continuity of the explicit factor and of the kernel, with only integrable `I`. -/
theorem kernel_continuousOn (hs : s < 0)
    (hC : ∀ u, C u = |u|⁻¹ * ((f u - 1) * |u| ^ (2 - α) - q - α))
    (hint : IntegrableOn I (Icc a s))
    (hGF : ∀ u ∈ Icc a s, HasDerivWithinAt f
      (gfCoefficient q α I f u * f u) (Icc a s) u)
    (h₁ : f s = 1) (has : a ≤ s) :
    ContinuousOn (solutionKernel q α I s) (Icc a s) := by
  have hfc : ContinuousOn f (Icc a s) := fun u hu => (hGF u hu).continuousWithinAt
  have hCc := contCoeff_continuousOn hs hC hfc
  have hn : ∀ u ∈ Icc a s, |u| ≠ 0 := fun u hu =>
    abs_ne_zero.mpr (ne_of_lt (hu.2.trans_lt hs))
  have hc : ContinuousOn (fun u : ℝ => |u|) (Icc a s) := continuous_abs.continuousOn
  have hE := ((explicitFactor_continuousOn (q := q) (α := α) hs has hCc).mul hfc).mul
    (hc.rpow_const (p := 1 - α) (fun u hu => Or.inl (hn u hu)))
  refine hE.congr (fun u hu => ?_)
  simp only [Pi.mul_apply]
  rw [← explicitFactor_mul_power (hu.2.trans_lt hs), explicitFactor_split hs hC hint hGF h₁ hu]

/-- Integrating-factor identity (RII-MAIN-GAPS §2.2 L.80), derived with only integrable `I`. -/
theorem factorIdentity (hs : s < 0) (hα : α ≠ 2)
    (hC : ∀ u, C u = |u|⁻¹ * ((f u - 1) * |u| ^ (2 - α) - q - α))
    (hint : IntegrableOn I (Icc a s))
    (hGF : ∀ u ∈ Icc a s, HasDerivWithinAt f
      (gfCoefficient q α I f u * f u) (Icc a s) u)
    (h₁ : f s = 1) {u : ℝ} (hu : u ∈ Icc a s) :
    explicitFactor q α I s u * (f u)⁻¹ = explicitFactor q α I s s -
      ∫ t in s..u, solutionKernel q α I s t := by
  have has : a ≤ s := hu.1.trans hu.2
  have hpos := f_pos hs hC hint hGF h₁
  have hfc : ContinuousOn f (Icc a s) := fun u hu => (hGF u hu).continuousWithinAt
  have hCc := contCoeff_continuousOn hs hC hfc
  have hK := kernel_continuousOn hs hC hint hGF h₁ has
  have hQc := explicitFactor_continuousOn (q := q) (α := α) hs has hCc
  have hD : ∀ t ∈ Icc a s, HasDerivWithinAt (explicitFactor q α C s)
      (-solutionKernel q α I s t) (Icc a s) t := by
    intro t ht
    have ht0 : t < 0 := ht.2.trans_lt hs
    have hn : |t| ≠ 0 := abs_ne_zero.mpr (ne_of_lt ht0)
    convert explicitFactor_hasDerivWithinAt hs hα hCc ht using 1
    rw [← explicitFactor_mul_power ht0, explicitFactor_split hs hC hint hGF h₁ ht]
    unfold reciprocalCoefficient
    rw [hC t, show |t| ^ (1 - α) = |t| ^ (2 - α) / |t| from by
      convert Real.rpow_sub_one hn (2 - α) using 2; ring]
    field_simp
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.2
    (hQc.mono (Icc_subset_Icc hu.1 le_rfl))
    (f' := fun t => -solutionKernel q α I s t)
    (fun t ht => (hD t ⟨hu.1.trans ht.1.le, ht.2.le⟩).hasDerivAt
      (Icc_mem_nhds (hu.1.trans_lt ht.1) ht.2))
    ((hK.neg.mono (Icc_subset_Icc hu.1 le_rfl)).intervalIntegrable_of_Icc hu.2)
  simp only [intervalIntegral.integral_neg] at hFTC
  have hsplit := explicitFactor_split hs hC hint hGF h₁ hu
  have hsplit' := explicitFactor_split hs hC hint hGF h₁ (show s ∈ Icc a s from ⟨has, le_rfl⟩)
  have hfu := (hpos u hu).ne'
  rw [hsplit, mul_inv_cancel_right₀ hfu]
  rw [hsplit', h₁, mul_one, intervalIntegral.integral_symm u s]
  linarith

/-- Derivative of `G` along the slice, using only the kernel's continuity. -/
theorem normalizedG_hasDerivWithinAt' {L q α a s u : ℝ} {I : ℝ → ℝ}
    (hK : ContinuousOn (solutionKernel q α I s) (Icc a s)) (hu : u ∈ Icc a s) :
    HasDerivWithinAt (normalizedG L q α I s)
      (-(L / 4) * solutionKernel q α I s u) (Icc a s) u := by
  have : Fact (u ∈ Icc a s) := ⟨hu⟩
  have hd : HasDerivWithinAt (fun u => ∫ t in s..u, solutionKernel q α I s t)
      (solutionKernel q α I s u) (Icc a s) u := by
    apply intervalIntegral.integral_hasDerivWithinAt_right
    · exact ((hK.mono (Icc_subset_Icc hu.1 le_rfl)).intervalIntegrable_of_Icc hu.2).symm
    · exact hK.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u
    · exact hK u hu
  convert ((hd.const_sub (explicitFactor q α I s s)).const_mul (L / 4)) using 1
  · rfl
  · ring

end Slice2

end CriticalCollapse.CompRem183
