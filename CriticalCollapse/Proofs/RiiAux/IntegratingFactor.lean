module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiAux

open Set Filter Topology MeasureTheory

/-- The integrating factor E of, lines 61–64. -/
noncomputable def integratingFactor (a : ℝ → ℝ) (s₁ u : ℝ) : ℝ :=
  Real.exp (-(∫ t in s₁..u, a t))

/-- Graph node RII-R42A (RII-MAIN-GAPS §2.1): continuity of its integrating factor
requires coefficient continuity only on the closed integration interval. -/
theorem integratingFactor_continuousOn {a : ℝ → ℝ} {s₀ s₁ : ℝ}
    (ha : ContinuousOn a (Icc s₀ s₁)) (hs : s₀ ≤ s₁) :
    ContinuousOn (integratingFactor a s₁) (Icc s₀ s₁) := by
  have hi : IntegrableOn a (uIcc s₁ s₀) volume := by
    simpa [uIcc_of_ge hs] using ha.integrableOn_Icc
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  change ContinuousOn (fun u => Real.exp (-(∫ t in s₁..u, a t))) _
  simpa only [uIcc_of_ge hs, Pi.neg_apply] using hc.neg.rexp

/-- Graph node RII-R42A (RII-MAIN-GAPS §2.1): derivative of E at interior points. -/
theorem integratingFactor_hasDerivAt {a : ℝ → ℝ} {s₀ s₁ u : ℝ}
    (ha : ContinuousOn a (Icc s₀ s₁)) (hu : u ∈ Ioo s₀ s₁) :
    HasDerivAt (integratingFactor a s₁)
      (-a u * integratingFactor a s₁ u) u := by
  have hac : ContinuousAt a u := (ha u ⟨hu.1.le, hu.2.le⟩).continuousAt
    (Icc_mem_nhds hu.1 hu.2)
  have hi : IntervalIntegrable a volume s₁ u :=
    (ha.mono (Icc_subset_Icc hu.1.le le_rfl)).intervalIntegrable_of_Icc hu.2.le |>.symm
  change HasDerivAt (fun u => Real.exp (-(∫ t in s₁..u, a t)))
    (-a u * Real.exp (-(∫ t in s₁..u, a t))) u
  convert
    (intervalIntegral.integral_hasDerivAt_right hi
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
        (ha.mono Ioo_subset_Icc_self) u hu) hac).neg.exp using 1
  simp only [Pi.neg_apply]
  ring

/-- Graph node RII-R42A (RII-MAIN-GAPS §2.1, lines 61–64): the exact integrating
factor identity for a scalar linear equation, with derivatives within the source interval. -/
theorem linear_integratingFactor {a e g : ℝ → ℝ} {s₀ s₁ : ℝ}
    (ha : ContinuousOn a (Icc s₀ s₁)) (he : ContinuousOn e (Icc s₀ s₁))
    (hg : ContinuousOn g (Icc s₀ s₁))
    (hd : ∀ u ∈ Icc s₀ s₁,
      HasDerivWithinAt g (a u * g u + e u) (Icc s₀ s₁) u)
    (h₁ : g s₁ = 1) {u : ℝ} (hu : u ∈ Icc s₀ s₁) :
    g u = (integratingFactor a s₁ u)⁻¹ *
      (1 + ∫ t in s₁..u, integratingFactor a s₁ t * e t) := by
  have hs : s₀ ≤ s₁ := hu.1.trans hu.2
  have hE := integratingFactor_continuousOn ha hs
  have hi := (hE.mul he).mono (Icc_subset_Icc hu.1 le_rfl)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.2
    ((hE.mul hg).mono (Icc_subset_Icc hu.1 le_rfl))
    (f' := fun t => integratingFactor a s₁ t * e t)
    (fun t ht => by
      have ht' : t ∈ Ioo s₀ s₁ := ⟨hu.1.trans_lt ht.1, ht.2⟩
      have hgd := (hd t ⟨ht'.1.le, ht'.2.le⟩).hasDerivAt
        (Icc_mem_nhds ht'.1 ht'.2)
      convert (integratingFactor_hasDerivAt ha ht').mul hgd using 1
      ring)
    (hi.intervalIntegrable_of_Icc hu.2)
  have hE₁ : integratingFactor a s₁ s₁ = 1 := by simp [integratingFactor]
  simp only [Pi.mul_apply, hE₁, h₁, one_mul] at hFTC
  rw [intervalIntegral.integral_symm u s₁]
  have hEn : integratingFactor a s₁ u ≠ 0 := Real.exp_ne_zero _
  field_simp
  nlinarith [hFTC]

/-- Graph node RII-R42A (RII-MAIN-GAPS §2.1): a normalized homogeneous
solution is the positive exponential of the coefficient primitive. -/
theorem riiR42a_positive {b f : ℝ → ℝ} {s₀ s₁ : ℝ}
    (hb : ContinuousOn b (Icc s₀ s₁))
    (hf : ContDiffOn ℝ 1 f (Icc s₀ s₁))
    (hd : ∀ u ∈ Icc s₀ s₁, HasDerivWithinAt f (b u * f u) (Icc s₀ s₁) u)
    (h₁ : f s₁ = 1) : ∀ u ∈ Icc s₀ s₁, 0 < f u := by
  intro u hu
  have h := linear_integratingFactor hb (continuousOn_const (c := (0 : ℝ)))
    hf.continuousOn (fun t ht => by simpa using hd t ht) h₁ hu
  simp only [mul_zero, intervalIntegral.integral_zero, add_zero, mul_one] at h
  rw [h]
  exact inv_pos.mpr (Real.exp_pos _)

/-- Graph node RII-R42A (RII-MAIN-GAPS §2.1, lines 61–64): a normalized C¹
homogeneous solution is positive; whenever its reciprocal satisfies the stated
inhomogeneous linear equation, the reciprocal has the closed integrating-factor formula.
All regularity and derivatives are within the closed source interval. -/
theorem riiR42a {b f : ℝ → ℝ} {s₀ s₁ : ℝ}
    (_hs : s₀ < s₁) (_hs₁ : s₁ < 0)
    (hb : ContinuousOn b (Icc s₀ s₁))
    (hf : ContDiffOn ℝ 1 f (Icc s₀ s₁))
    (hd : ∀ u ∈ Icc s₀ s₁, HasDerivWithinAt f (b u * f u) (Icc s₀ s₁) u)
    (h₁ : f s₁ = 1) :
    (∀ u ∈ Icc s₀ s₁, 0 < f u) ∧
    ∀ a e : ℝ → ℝ, ContinuousOn a (Icc s₀ s₁) → ContinuousOn e (Icc s₀ s₁) →
      (∀ u ∈ Icc s₀ s₁, HasDerivWithinAt (fun t => (f t)⁻¹)
        (a u * (f u)⁻¹ + e u) (Icc s₀ s₁) u) →
      ∀ u ∈ Icc s₀ s₁, (f u)⁻¹ = (integratingFactor a s₁ u)⁻¹ *
        (1 + ∫ t in s₁..u, integratingFactor a s₁ t * e t) := by
  have hpos := riiR42a_positive hb hf hd h₁
  refine ⟨hpos, fun a e ha he hg u hu => ?_⟩
  apply linear_integratingFactor ha he
    (hf.continuousOn.inv₀ (fun u hu => ne_of_gt (hpos u hu))) hg
    (by simp [h₁]) hu

end CriticalCollapse.RiiAux
