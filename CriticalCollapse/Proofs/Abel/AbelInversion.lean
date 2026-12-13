module

public import CriticalCollapse.Proofs.Abel.AbelCore
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.Order.ProjIcc

/-!
# GT-CT-AB0: inversion of the flat Abel cone map at the vertex

Source: §2.4, L.384–398.
-/

@[expose] public section

namespace CriticalCollapse.Abel

open Real Set MeasureTheory intervalIntegral Filter Topology

/-- `I[h](τ) := ∫₀^τ h(σ)(τ−σ)^{−1/2} dσ`. -/
noncomputable def abelI (h : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..τ, h σ * (τ - σ) ^ (-(1 / 2 : ℝ))

/-- The flat cone map with vertex `0`: `𝔄F(v) := (1/π)∫₀^v F(τ)(τ(v−τ))^{−1/2} dτ`
. -/
noncomputable def flatAbel (F : ℝ → ℝ) (v : ℝ) : ℝ :=
  (1 / π) * ∫ τ in (0 : ℝ)..v, F τ * (τ * (v - τ)) ^ (-(1 / 2 : ℝ))

/-- The inversion formula (★) of, with `k(x) := (1−x)^{−1/2}` (L.386):
`F(τ) := f(0) + τ∫₀¹ f′(τx) k(x) dx`, where `f′` is the derivative of `f` within `[0,ℓ]`
(`f ∈ C¹([0,ℓ])`). -/
noncomputable def abelInverse (ℓ : ℝ) (f : ℝ → ℝ) (τ : ℝ) : ℝ :=
  f 0 + τ * ∫ x in (0 : ℝ)..1, derivWithin f (Icc 0 ℓ) (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))

lemma intervalIntegral_eq_Ioo {g : ℝ → ℝ} {v : ℝ} (hv : 0 ≤ v) :
    ∫ τ in (0 : ℝ)..v, g τ = ∫ τ in Ioo 0 v, g τ := by
  rw [intervalIntegral.integral_of_le hv, integral_Ioc_eq_integral_Ioo]

lemma rpow_half_mul_rpow_neg_half {τ : ℝ} (hτ : 0 < τ) :
    τ ^ (1 / 2 : ℝ) * τ ^ (-(1 / 2 : ℝ)) = 1 := by
  rw [← Real.rpow_add hτ]; norm_num

lemma flatAbel_integrable {G : ℝ → ℝ} {v : ℝ} (hv : 0 < v) (hG : ContinuousOn G (Icc 0 v)) :
    IntervalIntegrable (fun τ => G τ * (τ * (v - τ)) ^ (-(1 / 2 : ℝ))) volume 0 v :=
  (intervalIntegrable_coneKernel hv).continuousOn_mul (by rwa [uIcc_of_le hv.le])

lemma flatAbel_sub {G₁ G₂ : ℝ → ℝ} {v : ℝ} (hv : 0 < v) (h₁ : ContinuousOn G₁ (Icc 0 v))
    (h₂ : ContinuousOn G₂ (Icc 0 v)) :
    flatAbel (G₁ - G₂) v = flatAbel G₁ v - flatAbel G₂ v := by
  simp only [flatAbel, Pi.sub_apply, sub_mul]
  rw [intervalIntegral.integral_sub (flatAbel_integrable hv h₁) (flatAbel_integrable hv h₂)]
  ring

/-- If `G ∈ C⁰([0,ℓ])` and `𝔄G = 0` on `(0,ℓ]`, then `G = 0` on `[0,ℓ]`
(: `I^{1/2}` is injective since `I^{1/2}I^{1/2} = I¹`). -/
theorem flatAbel_eq_zero {ℓ : ℝ} (hℓ : 0 < ℓ) {G : ℝ → ℝ} (hG : ContinuousOn G (Icc 0 ℓ))
    (h : ∀ v ∈ Ioc 0 ℓ, flatAbel G v = 0) : EqOn G 0 (Icc 0 ℓ) := by
  set g : ℝ → ℝ := fun τ => G τ * τ ^ (-(1 / 2 : ℝ)) with hgdef
  have hgII : ∀ w ∈ Ioc 0 ℓ, IntervalIntegrable g volume 0 w := by
    intro w hw
    exact (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
      ).continuousOn_mul (hG.mono (show uIcc 0 w ⊆ Icc 0 ℓ by
        rw [uIcc_of_le hw.1.le]; exact Icc_subset_Icc_right hw.2))
  have hgI : ∀ w ∈ Ioc 0 ℓ, IntegrableOn g (Ioo 0 w) := fun w hw =>
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hw.1.le).1 (hgII w hw)
  have hI0 : ∀ v ∈ Ioc 0 ℓ, ∫ τ in Ioo 0 v, g τ * (v - τ) ^ (-(1 / 2 : ℝ)) = 0 := by
    intro v hv
    have h1 := h v hv
    rw [flatAbel, intervalIntegral_eq_Ioo hv.1.le, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 (by positivity)
    refine Eq.trans ?_ h1
    refine setIntegral_congr_fun measurableSet_Ioo (fun τ hτ => ?_)
    simp only [hgdef]
    rw [Real.mul_rpow hτ.1.le (by linarith [hτ.2])]
    ring
  have hint0 : ∀ w ∈ Ioc 0 ℓ, ∫ τ in Ioo 0 w, g τ = 0 := by
    intro w hw
    have hc := abel_compose (hgI w hw)
    have hz : ∫ v in Ioo 0 w, (w - v) ^ (-(1 / 2 : ℝ)) *
        ∫ τ in Ioo 0 v, g τ * (v - τ) ^ (-(1 / 2 : ℝ)) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0 : ℝ)) (fun v hv => by
        simp only
        rw [hI0 v ⟨hv.1, hv.2.le.trans hw.2⟩, mul_zero])]
      simp
    rw [hz] at hc
    have := pi_pos
    rcases mul_eq_zero.1 hc.symm with h2 | h2
    · linarith
    · exact h2
  have hgcont : ContinuousOn g (Ioo 0 ℓ) := by
    refine (hG.mono Ioo_subset_Icc_self).mul ?_
    exact continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx.1)
  have hzero : EqOn G 0 (Ioo 0 ℓ) := by
    intro w hw
    have hev : (fun u => ∫ τ in (0 : ℝ)..u, g τ) =ᶠ[𝓝 w] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hw.1 hw.2] with u hu
      rw [intervalIntegral_eq_Ioo hu.1.le, hint0 u ⟨hu.1, hu.2.le⟩]
    have hd : HasDerivAt (fun u => ∫ τ in (0 : ℝ)..u, g τ) (g w) w :=
      intervalIntegral.integral_hasDerivAt_right (hgII w ⟨hw.1, hw.2.le⟩)
        (hgcont.stronglyMeasurableAtFilter isOpen_Ioo w hw)
        (hgcont.continuousAt (Ioo_mem_nhds hw.1 hw.2))
    have hd0 : HasDerivAt (fun _ => (0 : ℝ)) (g w) w := hd.congr_of_eventuallyEq hev.symm
    have hgw : g w = 0 := hd0.unique (hasDerivAt_const w 0)
    simp only [hgdef] at hgw
    have hpos : 0 < w ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hw.1 _
    rcases mul_eq_zero.1 hgw with h3 | h3
    · simpa using h3
    · linarith
  exact hzero.of_subset_closure hG continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo hℓ.ne])

/-- Graph node GT-CT-AB0, injectivity clause (title "A
injective"): two `C⁰([0,ℓ])` functions with the same flat Abel transform on `(0,ℓ]` coincide. -/
theorem gtCtAb0_flatAbel_injective {ℓ : ℝ} (hℓ : 0 < ℓ) {G₁ G₂ : ℝ → ℝ}
    (h₁ : ContinuousOn G₁ (Icc 0 ℓ)) (h₂ : ContinuousOn G₂ (Icc 0 ℓ))
    (h : ∀ v ∈ Ioc 0 ℓ, flatAbel G₁ v = flatAbel G₂ v) : EqOn G₁ G₂ (Icc 0 ℓ) := by
  have := flatAbel_eq_zero hℓ (h₁.sub h₂) (fun v hv => by
    rw [flatAbel_sub hv.1 (h₁.mono (Icc_subset_Icc_right hv.2))
      (h₂.mono (Icc_subset_Icc_right hv.2)), h v hv, sub_self])
  intro x hx
  have := this hx
  simp only [Pi.sub_apply, Pi.zero_apply] at this
  linarith

section Inverse

variable {ℓ : ℝ} {f : ℝ → ℝ}

lemma abelInverse_eq {τ : ℝ} (hτ : τ ∈ Icc 0 ℓ) :
    abelInverse ℓ f τ = f 0 + τ ^ (1 / 2 : ℝ) * abelI (derivWithin f (Icc 0 ℓ)) τ := by
  set f' := derivWithin f (Icc 0 ℓ)
  rcases hτ.1.lt_or_eq with hτ0 | hτ0
  swap
  · subst hτ0; simp [abelInverse, abelI, Real.zero_rpow]
  have e1 : ∫ x in (0 : ℝ)..1, f' (τ * x) * (τ - τ * x) ^ (-(1 / 2 : ℝ)) =
      τ⁻¹ * abelI f' τ := by
    have := intervalIntegral.integral_comp_mul_left
      (f := fun σ => f' σ * (τ - σ) ^ (-(1 / 2 : ℝ))) (a := 0) (b := 1) hτ0.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at this
    rw [this]; rfl
  have e2 : ∫ x in (0 : ℝ)..1, f' (τ * x) * (τ - τ * x) ^ (-(1 / 2 : ℝ)) =
      τ ^ (-(1 / 2 : ℝ)) * ∫ x in (0 : ℝ)..1, f' (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [uIcc_of_le zero_le_one] at hx
    rw [show τ - τ * x = τ * (1 - x) by ring, Real.mul_rpow hτ0.le (by linarith [hx.2])]
    ring
  rw [e1] at e2
  have hpow := rpow_half_mul_rpow_neg_half hτ0
  have hinv : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ0.ne'
  simp only [abelInverse]
  congr 1
  linear_combination (τ * τ ^ (1 / 2 : ℝ)) * e2.symm -
    (τ * ∫ x in (0 : ℝ)..1, f' (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ))) * hpow +
    (τ ^ (1 / 2 : ℝ) * abelI f' τ) * hinv

lemma intervalIntegrable_one_sub_rpow :
    IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
  have h := (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
    (a := 0) (b := 1)).comp_sub_left 1
  simpa using h.symm

lemma continuousOn_abelInverse (hℓ : 0 < ℓ) (hf : ContDiffOn ℝ 1 f (Icc 0 ℓ)) :
    ContinuousOn (abelInverse ℓ f) (Icc 0 ℓ) := by
  set f' := derivWithin f (Icc 0 ℓ)
  have hf'c : ContinuousOn f' (Icc 0 ℓ) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl
  set ft : ℝ → ℝ := fun y => f' (projIcc 0 ℓ hℓ.le y) with hft
  have hftc : Continuous ft :=
    hf'c.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun y => (projIcc 0 ℓ hℓ.le y).2)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'c
  have hftM : ∀ y, ‖ft y‖ ≤ M := fun y => hM _ (projIcc 0 ℓ hℓ.le y).2
  have hΨ : Continuous fun τ => ∫ x in (0 : ℝ)..1, ft (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.continuous_of_dominated_interval
      (bound := fun x => M * (1 - x) ^ (-(1 / 2 : ℝ))) (fun τ => ?_) (fun τ => ?_)
      (intervalIntegrable_one_sub_rpow.const_mul M) ?_
    · exact ((hftc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).mul
        ((measurable_const.sub measurable_id).pow_const _).aestronglyMeasurable
    · refine Eventually.of_forall fun x _ => ?_
      rw [norm_mul, Real.norm_eq_abs (_ ^ _), abs_of_nonneg (rpow_neg_half_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hftM _) (rpow_neg_half_nonneg _)
    · exact Eventually.of_forall fun x _ =>
        (hftc.comp (continuous_id.mul continuous_const)).mul continuous_const
  refine ContinuousOn.congr
    (f := fun τ => f 0 + τ * ∫ x in (0 : ℝ)..1, ft (τ * x) * (1 - x) ^ (-(1 / 2 : ℝ)))
    (continuous_const.add (continuous_id.mul hΨ)).continuousOn (fun τ hτ => ?_)
  simp only [abelInverse]
  congr 2
  refine intervalIntegral.integral_congr (fun x hx => ?_)
  rw [uIcc_of_le zero_le_one] at hx
  simp only [hft]
  have hmem : τ * x ∈ Icc 0 ℓ := ⟨mul_nonneg hτ.1 hx.1,
    by nlinarith [hτ.1, hτ.2, hx.1, hx.2]⟩
  rw [projIcc_of_mem hℓ.le hmem]

lemma flatAbel_abelInverse (hℓ : 0 < ℓ) (hf : ContDiffOn ℝ 1 f (Icc 0 ℓ)) {v : ℝ}
    (hv : v ∈ Ioc 0 ℓ) : flatAbel (abelInverse ℓ f) v = f v := by
  set f' := derivWithin f (Icc 0 ℓ) with hf'def
  set F := abelInverse ℓ f
  have hsub : Icc 0 v ⊆ Icc 0 ℓ := Icc_subset_Icc_right hv.2
  have hf'c : ContinuousOn f' (Icc 0 ℓ) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl
  have hFc : ContinuousOn F (Icc 0 ℓ) := continuousOn_abelInverse hℓ hf
  -- FTC
  have hFTC : ∫ σ in Ioo 0 v, f' σ = f v - f 0 := by
    rw [← intervalIntegral_eq_Ioo hv.1.le]
    refine integral_eq_sub_of_hasDerivAt_of_le hv.1.le (hf.continuousOn.mono hsub)
      (fun x hx => ?_) ((hf'c.mono hsub).intervalIntegrable_of_Icc hv.1.le)
    have hxl : x ∈ Ioo 0 ℓ := ⟨hx.1, hx.2.trans_le hv.2⟩
    exact ((hf.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hxl)).hasDerivWithinAt
      ).hasDerivAt (Icc_mem_nhds hxl.1 hxl.2)
  -- Fubini
  have hf'I : IntegrableOn f' (Ioo 0 v) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hv.1.le).1
      ((hf'c.mono hsub).intervalIntegrable_of_Icc hv.1.le)
  have hcomp := abel_compose hf'I
  -- integrability
  have hfull : IntegrableOn (fun τ => F τ * (τ * (v - τ)) ^ (-(1 / 2 : ℝ))) (Ioo 0 v) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hv.1.le).1
      (flatAbel_integrable hv.1 (hFc.mono hsub))
  obtain ⟨hb1, hb2⟩ := beta_ext (le_refl (0 : ℝ)) hv.1
  simp only [sub_zero] at hb1 hb2
  have hfirst : IntegrableOn (fun τ => f 0 * (τ ^ (-(1 / 2 : ℝ)) * (v - τ) ^ (-(1 / 2 : ℝ))))
      (Ioo 0 v) := hb1.const_mul (f 0)
  have hpt : ∀ τ ∈ Ioo 0 v, F τ * (τ * (v - τ)) ^ (-(1 / 2 : ℝ)) =
      f 0 * (τ ^ (-(1 / 2 : ℝ)) * (v - τ) ^ (-(1 / 2 : ℝ))) +
      (v - τ) ^ (-(1 / 2 : ℝ)) * ∫ σ in Ioo 0 τ, f' σ * (τ - σ) ^ (-(1 / 2 : ℝ)) := by
    intro τ hτ
    have hτl : τ ∈ Icc 0 ℓ := hsub (Ioo_subset_Icc_self hτ)
    simp only [F]
    rw [abelInverse_eq hτl, abelI, intervalIntegral_eq_Ioo hτ.1.le,
      Real.mul_rpow hτ.1.le (by linarith [hτ.2])]
    have := rpow_half_mul_rpow_neg_half hτ.1
    linear_combination (∫ σ in Ioo 0 τ, f' σ * (τ - σ) ^ (-(1 / 2 : ℝ))) *
      (v - τ) ^ (-(1 / 2 : ℝ)) * this
  have hsecond : IntegrableOn (fun τ => (v - τ) ^ (-(1 / 2 : ℝ)) *
      ∫ σ in Ioo 0 τ, f' σ * (τ - σ) ^ (-(1 / 2 : ℝ))) (Ioo 0 v) := by
    refine (hfull.sub hfirst).congr_fun (fun τ hτ => ?_) measurableSet_Ioo
    simp only [Pi.sub_apply]
    rw [hpt τ hτ]; ring
  rw [flatAbel, intervalIntegral_eq_Ioo hv.1.le, setIntegral_congr_fun measurableSet_Ioo hpt,
    integral_add hfirst hsecond, MeasureTheory.integral_const_mul, hb2, hcomp, hFTC]
  field_simp
  ring

/-- Graph node GT-CT-AB0: for `f ∈ C¹([0,ℓ])`, the
function `F := f(0) + τ∫₀¹ f′(τx)k(x)dx` (★) satisfies `F = f(0) + τ^{1/2} I[f′]` on `[0,ℓ]`,
is continuous on `[0,ℓ]`, solves `𝔄F = f` (on `(0,ℓ]`, where the integral defining `𝔄F(v)`
is non-degenerate), and is the unique `F ∈ C⁰([0,ℓ])` with `𝔄F = f` there. -/
theorem gtCtAb0_abelInversion (hℓ : 0 < ℓ) (hf : ContDiffOn ℝ 1 f (Icc 0 ℓ)) :
    (∀ τ ∈ Icc 0 ℓ, abelInverse ℓ f τ =
        f 0 + τ ^ (1 / 2 : ℝ) * abelI (derivWithin f (Icc 0 ℓ)) τ) ∧
    ContinuousOn (abelInverse ℓ f) (Icc 0 ℓ) ∧
    (∀ v ∈ Ioc 0 ℓ, flatAbel (abelInverse ℓ f) v = f v) ∧
    (∀ G : ℝ → ℝ, ContinuousOn G (Icc 0 ℓ) → (∀ v ∈ Ioc 0 ℓ, flatAbel G v = f v) →
      EqOn G (abelInverse ℓ f) (Icc 0 ℓ)) := by
  refine ⟨fun τ hτ => abelInverse_eq hτ, continuousOn_abelInverse hℓ hf,
    fun v hv => flatAbel_abelInverse hℓ hf hv, fun G hG hGf => ?_⟩
  exact gtCtAb0_flatAbel_injective hℓ hG (continuousOn_abelInverse hℓ hf)
    (fun v hv => by rw [hGf v hv, flatAbel_abelInverse hℓ hf hv])

end Inverse

end CriticalCollapse.Abel
