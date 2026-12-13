module

public import CriticalCollapse.Proofs.RiiAux.IntegratingFactor

@[expose] public section

namespace CriticalCollapse.RiiX2

open Set MeasureTheory

/-- The error primitive J in RII-MAIN-GAPS §2.2 L.71 (source L.1395). -/
noncomputable def errorPrimitive (I : ℝ → ℝ) (s u : ℝ) : ℝ :=
  ∫ t in u..s, I t

/-- The coefficient in GF, RII-MAIN-GAPS §2.2 L.70. Here q denotes c². -/
noncomputable def gfCoefficient (q α : ℝ) (I f : ℝ → ℝ) (u : ℝ) : ℝ :=
  |u|⁻¹ * ((f u - 1) * |u| ^ (2 - α) - q - α - |u| * I u)

/-- The reciprocal coefficient a, RII-MAIN-GAPS §2.2 L.75. -/
noncomputable def reciprocalCoefficient (q α : ℝ) (I : ℝ → ℝ) (u : ℝ) : ℝ :=
  (q + α + |u| ^ (2 - α)) / |u| + I u

/-- The unnormalized explicit integrating factor, RII-MAIN-GAPS §2.2 L.78.
Dividing this by its endpoint value gives the source E. -/
noncomputable def explicitFactor (q α : ℝ) (I : ℝ → ℝ) (s u : ℝ) : ℝ :=
  |u| ^ (q + α) * Real.exp (|u| ^ (2 - α) / (2 - α) + errorPrimitive I s u)

/-- Graph node RII-R42B (§2.2): J is continuous on its actual closed interval. -/
theorem errorPrimitive_continuousOn {I : ℝ → ℝ} {a s : ℝ}
    (hI : ContinuousOn I (Icc a s)) (has : a ≤ s) :
    ContinuousOn (errorPrimitive I s) (Icc a s) := by
  have hi : IntegrableOn I (uIcc s a) volume := by
    simpa [uIcc_of_ge has] using hI.integrableOn_Icc
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rw [uIcc_of_ge has] at hc
  apply hc.neg.congr
  intro u _
  exact (intervalIntegral.integral_symm (f := I) s u)

/-- Graph node RII-R42B (§2.3 L.92): J has within-interval derivative -I. -/
theorem errorPrimitive_hasDerivWithinAt {I : ℝ → ℝ} {a s u : ℝ}
    (hI : ContinuousOn I (Icc a s)) (hu : u ∈ Icc a s) :
    HasDerivWithinAt (errorPrimitive I s) (-I u) (Icc a s) u := by
  have : Fact (u ∈ Icc a s) := ⟨hu⟩
  apply intervalIntegral.integral_hasDerivWithinAt_left
  · exact (hI.mono (Icc_subset_Icc hu.1 le_rfl)).intervalIntegrable_of_Icc hu.2
  · exact hI.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc u
  · exact hI u hu

/-- Graph node RII-R42B (§2.2 L.73): GF itself implies f>0; this is not a premise. -/
theorem riiR42b_positive {q α a s : ℝ} {I f : ℝ → ℝ}
    (hs : s < 0) (hI : ContinuousOn I (Icc a s))
    (hf : ContDiffOn ℝ 1 f (Icc a s))
    (hGF : ∀ u ∈ Icc a s,
      HasDerivWithinAt f (gfCoefficient q α I f u * f u) (Icc a s) u)
    (h₁ : f s = 1) : ∀ u ∈ Icc a s, 0 < f u := by
  have hn : ∀ u ∈ Icc a s, |u| ≠ 0 := by
    intro u hu
    exact abs_ne_zero.mpr (ne_of_lt (hu.2.trans_lt hs))
  have hc : ContinuousOn (fun u : ℝ => |u|) (Icc a s) := continuous_abs.continuousOn
  have hp : ContinuousOn (fun u : ℝ => |u| ^ (2 - α)) (Icc a s) :=
    hc.rpow_const (fun u hu => Or.inl (hn u hu))
  have hb : ContinuousOn (gfCoefficient q α I f) (Icc a s) := by
    unfold gfCoefficient
    exact (hc.inv₀ hn).mul (((hf.continuousOn.sub continuousOn_const).mul hp |>.sub
      continuousOn_const |>.sub continuousOn_const).sub (hc.mul hI))
  exact RiiAux.riiR42a_positive hb hf hGF h₁

/-- Graph node RII-R42B (§2.2 L.75): the reciprocal ODE is derived from GF. -/
theorem riiR42b_reciprocalODE {q α a s : ℝ} {I f : ℝ → ℝ}
    (hs : s < 0) (hI : ContinuousOn I (Icc a s))
    (hf : ContDiffOn ℝ 1 f (Icc a s))
    (hGF : ∀ u ∈ Icc a s,
      HasDerivWithinAt f (gfCoefficient q α I f u * f u) (Icc a s) u)
    (h₁ : f s = 1) : ∀ u ∈ Icc a s,
      HasDerivWithinAt (fun t => (f t)⁻¹)
        (reciprocalCoefficient q α I u * (f u)⁻¹ - |u| ^ (1 - α)) (Icc a s) u := by
  have hpos := riiR42b_positive hs hI hf hGF h₁
  intro u hu
  have hn : |u| ≠ 0 := abs_ne_zero.mpr (ne_of_lt (hu.2.trans_lt hs))
  have hfn := ne_of_gt (hpos u hu)
  have hp : |u| ^ (1 - α) = |u| ^ (2 - α) / |u| := by
    convert Real.rpow_sub_one hn (2 - α) using 1
    congr 1
    ring
  convert (hGF u hu).inv hfn using 1
  unfold gfCoefficient reciprocalCoefficient
  rw [hp]
  field_simp
  ring

/-- Graph node RII-R42B (§2.2): the source explicit factor is continuous
without any global regularity assumption. -/
theorem explicitFactor_continuousOn {q α a s : ℝ} {I : ℝ → ℝ}
    (hs : s < 0) (has : a ≤ s) (hI : ContinuousOn I (Icc a s)) :
    ContinuousOn (explicitFactor q α I s) (Icc a s) := by
  have hc : ContinuousOn (fun u : ℝ => |u|) (Icc a s) := continuous_abs.continuousOn
  have hn : ∀ u ∈ Icc a s, |u| ≠ 0 := fun u hu =>
    abs_ne_zero.mpr (ne_of_lt (hu.2.trans_lt hs))
  exact (hc.rpow_const (fun u hu => Or.inl (hn u hu))).mul
    (((hc.rpow_const (fun u hu => Or.inl (hn u hu))).div_const (2 - α)).add
      (errorPrimitive_continuousOn hI has)).rexp

/-- Graph node RII-R42B (§2.2 L.76–78): differentiation verifies the
explicit factor, including both signs in its exponential. -/
theorem explicitFactor_hasDerivWithinAt {q α a s u : ℝ} {I : ℝ → ℝ}
    (hs : s < 0) (hα : α ≠ 2) (hI : ContinuousOn I (Icc a s))
    (hu : u ∈ Icc a s) :
    HasDerivWithinAt (explicitFactor q α I s)
      (-reciprocalCoefficient q α I u * explicitFactor q α I s u) (Icc a s) u := by
  have hn : |u| ≠ 0 := abs_ne_zero.mpr (ne_of_lt (hu.2.trans_lt hs))
  have hb : 2 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα)
  have habs := (hasDerivAt_abs_neg (hu.2.trans_lt hs)).hasDerivWithinAt (s := Icc a s)
  have hpow := habs.rpow_const (p := q + α) (Or.inl hn)
  have hexp := ((habs.rpow_const (p := 2 - α) (Or.inl hn)).div_const (2 - α)).add
    (errorPrimitive_hasDerivWithinAt hI hu)
  convert hpow.mul hexp.exp using 1
  · rfl
  · dsimp [explicitFactor, reciprocalCoefficient]
    rw [Real.rpow_sub_one hn, Real.rpow_sub_one hn]
    field_simp
    ring

end CriticalCollapse.RiiX2
