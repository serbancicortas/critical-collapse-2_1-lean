module

public import CriticalCollapse.Proofs.RiiX2.Formula

@[expose] public section

namespace CriticalCollapse.RiiX2

open Set MeasureTheory

/-- The integrand in G, RII-MAIN-GAPS §2.3 L.87 (source L.1400). -/
noncomputable def solutionKernel (q α : ℝ) (I : ℝ → ℝ) (s u : ℝ) : ℝ :=
  |u| ^ (q + 1) * Real.exp (|u| ^ (2 - α) / (2 - α) + errorPrimitive I s u)

/-- The normalized G before rewriting its endpoint coefficient by the C-curve
identity, RII-MAIN-GAPS §2.2–2.3 L.80–87. L denotes |Λ|. -/
noncomputable def normalizedG (L q α : ℝ) (I : ℝ → ℝ) (s u : ℝ) : ℝ :=
  L / 4 * (explicitFactor q α I s s - ∫ t in s..u, solutionKernel q α I s t)

/-- The approximate lapse trace γ_C,a, source L.1338. -/
noncomputable def curveGamma (L α u : ℝ) : ℝ := 4 / L * |u| ^ (-α)

/-- Graph node RII-R42B (§2.2): multiplying the explicit factor by the
reciprocal equation's forcing gives exactly the source kernel. -/
theorem explicitFactor_mul_power {q α s u : ℝ} {I : ℝ → ℝ} (hu : u < 0) :
    explicitFactor q α I s u * |u| ^ (1 - α) = solutionKernel q α I s u := by
  unfold explicitFactor solutionKernel
  rw [mul_right_comm, ← Real.rpow_add (abs_pos.mpr (ne_of_lt hu))]
  congr 2
  ring

/-- Graph node RII-R42B (§2.3 L.92): continuity of the source kernel on
the closed interval uses only continuity of I there. -/
theorem solutionKernel_continuousOn {q α a s : ℝ} {I : ℝ → ℝ}
    (hs : s < 0) (has : a ≤ s) (hI : ContinuousOn I (Icc a s)) :
    ContinuousOn (solutionKernel q α I s) (Icc a s) := by
  have hc : ContinuousOn (fun u : ℝ => |u|) (Icc a s) := continuous_abs.continuousOn
  have hn : ∀ u ∈ Icc a s, |u| ≠ 0 := fun u hu =>
    abs_ne_zero.mpr (ne_of_lt (hu.2.trans_lt hs))
  exact (hc.rpow_const (fun u hu => Or.inl (hn u hu))).mul
    (((hc.rpow_const (fun u hu => Or.inl (hn u hu))).div_const (2 - α)).add
      (errorPrimitive_continuousOn hI has)).rexp

/-- Graph node RII-R42B (§2.2 L.80): integrating the derived reciprocal
ODE against the explicitly verified factor gives its exact primitive identity. -/
theorem riiR42b_factorIdentity {q α a s : ℝ} {I f : ℝ → ℝ}
    (hs : s < 0) (hα : α ≠ 2) (hI : ContinuousOn I (Icc a s))
    (hf : ContDiffOn ℝ 1 f (Icc a s))
    (hGF : ∀ u ∈ Icc a s,
      HasDerivWithinAt f (gfCoefficient q α I f u * f u) (Icc a s) u)
    (h₁ : f s = 1) {u : ℝ} (hu : u ∈ Icc a s) :
    explicitFactor q α I s u * (f u)⁻¹ = explicitFactor q α I s s -
      ∫ t in s..u, solutionKernel q α I s t := by
  have hpos := riiR42b_positive hs hI hf hGF h₁
  have hrec := riiR42b_reciprocalODE hs hI hf hGF h₁
  have hH := explicitFactor_continuousOn (q := q) (α := α) hs (hu.1.trans hu.2) hI
  have hK := solutionKernel_continuousOn (q := q) (α := α) hs (hu.1.trans hu.2) hI
  have hg := hf.continuousOn.inv₀ (fun t ht => ne_of_gt (hpos t ht))
  have hD : ∀ t ∈ Icc a s,
      HasDerivWithinAt (fun x => explicitFactor q α I s x * (f x)⁻¹)
        (-solutionKernel q α I s t) (Icc a s) t := by
    intro t ht
    convert (explicitFactor_hasDerivWithinAt hs hα hI ht).mul (hrec t ht) using 1
    rw [← explicitFactor_mul_power (ht.2.trans_lt hs)]
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.2
    ((hH.mul hg).mono (Icc_subset_Icc hu.1 le_rfl))
    (f' := fun t => -solutionKernel q α I s t)
    (fun t ht => (hD t ⟨hu.1.trans ht.1.le, ht.2.le⟩).hasDerivAt
      (Icc_mem_nhds (hu.1.trans_lt ht.1) ht.2))
    ((hK.neg.mono (Icc_subset_Icc hu.1 le_rfl)).intervalIntegrable_of_Icc hu.2)
  simp only [intervalIntegral.integral_neg, Pi.mul_apply, Pi.inv_apply, h₁, inv_one,
    mul_one] at hFTC
  rw [intervalIntegral.integral_symm u s]
  linarith

/-- Graph node RII-R42B (§2.3 L.89): G is positive regardless of GF or f. -/
theorem normalizedG_pos {L q α a s u : ℝ} {I : ℝ → ℝ}
    (hL : 0 < L) (hs : s < 0)
    (hu : u ∈ Icc a s) : 0 < normalizedG L q α I s u := by
  have hH : 0 < explicitFactor q α I s s :=
    mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr (ne_of_lt hs)) _) (Real.exp_pos _)
  have hnonneg : 0 ≤ ∫ t in u..s, solutionKernel q α I s t := by
    apply intervalIntegral.integral_nonneg hu.2
    intro t _
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le
  unfold normalizedG
  rw [intervalIntegral.integral_symm u s]
  exact mul_pos (div_pos hL (by norm_num)) (by linarith)

/-- Graph node RII-R42B (§2.3 L.92): the derivative of G, including endpoint
within-domain derivatives. -/
theorem normalizedG_hasDerivWithinAt {L q α a s u : ℝ} {I : ℝ → ℝ}
    (hs : s < 0) (hI : ContinuousOn I (Icc a s)) (hu : u ∈ Icc a s) :
    HasDerivWithinAt (normalizedG L q α I s)
      (-(L / 4) * solutionKernel q α I s u) (Icc a s) u := by
  have hK := solutionKernel_continuousOn (q := q) (α := α) hs (hu.1.trans hu.2) hI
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

/-- Graph node RII-R42B (§2.2–2.3): the primitive formula identifies G
with the positive integrating factor times 1/f, with the source coefficient. -/
theorem riiR42b_normalizedG_eq {L q α a s : ℝ} {I f : ℝ → ℝ}
    (hs : s < 0) (hα : α ≠ 2) (hI : ContinuousOn I (Icc a s))
    (hf : ContDiffOn ℝ 1 f (Icc a s))
    (hGF : ∀ u ∈ Icc a s,
      HasDerivWithinAt f (gfCoefficient q α I f u * f u) (Icc a s) u)
    (h₁ : f s = 1) {u : ℝ} (hu : u ∈ Icc a s) :
    normalizedG L q α I s u = L / 4 * explicitFactor q α I s u * (f u)⁻¹ := by
  unfold normalizedG
  rw [← riiR42b_factorIdentity hs hα hI hf hGF h₁ hu]
  ring

/-- Graph node RII-R42B (§2.3 L.90): the factorized general solution,
prior to rewriting the endpoint coefficient using the C-curve relation. -/
theorem riiR42b_factorizedNormalized {L q α a s : ℝ} {I f : ℝ → ℝ}
    (hL : 0 < L) (hs : s < 0) (hα : α ≠ 2) (hI : ContinuousOn I (Icc a s))
    (hf : ContDiffOn ℝ 1 f (Icc a s))
    (hGF : ∀ u ∈ Icc a s,
      HasDerivWithinAt f (gfCoefficient q α I f u * f u) (Icc a s) u)
    (h₁ : f s = 1) {u : ℝ} (hu : u ∈ Icc a s) :
    (f u * curveGamma L α u)⁻¹ = |u| ^ (-q) *
      Real.exp (-(|u| ^ (2 - α) / (2 - α) + errorPrimitive I s u)) *
      normalizedG L q α I s u := by
  have habs : 0 < |u| := abs_pos.mpr (ne_of_lt (hu.2.trans_lt hs))
  rw [riiR42b_normalizedG_eq hs hα hI hf hGF h₁ hu]
  unfold explicitFactor curveGamma
  rw [Real.rpow_add habs, Real.rpow_neg habs.le, Real.rpow_neg habs.le,
    Real.exp_neg]
  have hq : |u| ^ q ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos habs _)
  have he : Real.exp (|u| ^ (2 - α) / (2 - α) + errorPrimitive I s u) ≠ 0 :=
    Real.exp_ne_zero _
  field_simp

/-- Graph node RII-R42B (§2.3 L.93): the logarithmic derivative identity
follows from GF, with positivity proved internally. All derivatives remain
within the closed source interval, including its endpoints. -/
theorem riiR42b_logNormalized {L q α a s : ℝ} {I f : ℝ → ℝ}
    (hL : 0 < L) (hs : s < 0) (hα : α ≠ 2) (hI : ContinuousOn I (Icc a s))
    (hf : ContDiffOn ℝ 1 f (Icc a s))
    (hGF : ∀ u ∈ Icc a s,
      HasDerivWithinAt f (gfCoefficient q α I f u * f u) (Icc a s) u)
    (h₁ : f s = 1) {u : ℝ} (hu : u ∈ Icc a s) :
    HasDerivWithinAt (fun t => Real.log (normalizedG L q α I s t))
      (-f u * |u| ^ (1 - α)) (Icc a s) u := by
  have hGpos := normalizedG_pos (q := q) (α := α) (I := I) hL hs hu
  have habs : 0 < |u| := abs_pos.mpr (ne_of_lt (hu.2.trans_lt hs))
  have hH : explicitFactor q α I s u ≠ 0 := ne_of_gt
    (mul_pos (Real.rpow_pos_of_pos habs _) (Real.exp_pos _))
  have hfn : f u ≠ 0 := ne_of_gt (riiR42b_positive hs hI hf hGF h₁ u hu)
  convert (normalizedG_hasDerivWithinAt (L := L) (q := q) (α := α) hs hI hu).log
    (ne_of_gt hGpos) using 1
  rw [riiR42b_normalizedG_eq hs hα hI hf hGF h₁ hu,
    ← explicitFactor_mul_power (hu.2.trans_lt hs)]
  field_simp

end CriticalCollapse.RiiX2
