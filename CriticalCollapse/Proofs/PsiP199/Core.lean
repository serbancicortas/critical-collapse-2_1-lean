module

public import CriticalCollapse.Proofs.MassGap194.DataCone

@[expose] public section

namespace CriticalCollapse.PsiP199

open Set MeasureTheory Filter Topology intervalIntegral
open CriticalCollapse.MassGap194

/--: the Abel kernel `(2√t)⁻¹` has integral `1` on `[0,1]`
(`avg_r 1 = 1`). -/
lemma abelKernel_integral : ∫ t in (0 : ℝ)..1, (2 * Real.sqrt t)⁻¹ = 1 := by
  have e : ∀ t : ℝ, 0 ≤ t → (2 * Real.sqrt t)⁻¹ = 1 / 2 * t ^ (-(1 / 2 : ℝ)) := fun t ht => by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg ht, mul_inv]; ring
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => 1 / 2 * t ^ (-(1 / 2 : ℝ)))
    (fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht; exact e t ht.1)]
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
  norm_num

/-- Explicit-constant version of `MassGap194.mgPsiPDataConeInitial_core`
: for `f ∈ C²([0,L])` with `|f'|≤M₁`, `|f''|≤M₂` on `[0,L]` and
`L ≤ Rb`: `|∂_r² avg_r f| ≤ M₂` on `(0,L)` and `|∂_rΨ| ≤ (3/2 M₁ + Rb M₂) √r`, where
`Ψ = r^{3/2} ∂_r w`, `w = ½ avg_r f + ½ f`. -/
theorem core_explicit {L Rb M1 M2 : ℝ} (hL : 0 < L) (hLR : L ≤ Rb) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc 0 L))
    (hM1 : ∀ y ∈ Icc 0 L, |derivWithin F (Icc 0 L) y| ≤ M1)
    (hM2 : ∀ y ∈ Icc 0 L, |derivWithin (derivWithin F (Icc 0 L)) (Icc 0 L) y| ≤ M2) :
    (∀ r ∈ Ioo 0 L, |deriv (deriv (MassGap192.radialAverage F)) r| ≤ M2) ∧
    (∀ r ∈ Ioo 0 L, |deriv (MassGap192.dataConePsi L
        (fun s => 1 / 2 * MassGap192.radialAverage F s + 1 / 2 * F s)) r| ≤
        (3 / 2 * M1 + Rb * M2) * Real.sqrt r) := by
  set I := Icc (0 : ℝ) L with hIdef
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hL
  set F1 := derivWithin F I with hF1
  set F2 := derivWithin F1 I with hF2
  have hF1c : ContDiffOn ℝ 1 F1 I := hF.derivWithin hU (by norm_num)
  have hF1cont : ContinuousOn F1 I := hF.continuousOn_derivWithin hU (by norm_num)
  have hF2cont : ContinuousOn F2 I := hF1c.continuousOn_derivWithin hU le_rfl
  have hFd : ∀ y ∈ Ioo 0 L, HasDerivAt F (F1 y) y := interior_hasDerivAt (n := 1) hF
  have hF1d : ∀ y ∈ Ioo 0 L, HasDerivAt F1 (F2 y) y := interior_hasDerivAt (n := 0) (by simpa using hF1c)
  set k : ℝ → ℝ := fun t => (2 * Real.sqrt t)⁻¹ with hk
  have hkc : ContinuousOn k (Ioc 0 1) := fun t ht =>
    ((continuous_const.mul Real.continuous_sqrt).continuousAt.inv₀
      (by have := Real.sqrt_pos.2 ht.1; exact (by linarith : (0 : ℝ) < 2 * Real.sqrt t).ne')).continuousWithinAt
  have hkint : IntervalIntegrable k volume 0 1 := abelKernel_intervalIntegrable
  have hk1int : IntervalIntegrable (fun t => t * k t) volume 0 1 :=
    hkint.continuousOn_mul continuousOn_id
  have hk1c : ContinuousOn (fun t => t * k t) (Ioc 0 1) := continuousOn_id.mul hkc
  set A0 : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1, F (x * t) * k t
  set A1 : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1, F1 (x * t) * (t * k t)
  set A2 : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1, F2 (x * t) * (t * (t * k t))
  have hF1Ioo : ContinuousOn F1 (Ioo 0 L) := hF1cont.mono Ioo_subset_Icc_self
  have hF2Ioo : ContinuousOn F2 (Ioo 0 L) := hF2cont.mono Ioo_subset_Icc_self
  have hA0 : ∀ x ∈ Ioo 0 L, HasDerivAt A0 (A1 x) x := fun x hx =>
    hasDerivAt_kernelAvg hx hF.continuousOn hFd hF1Ioo
      (fun y hy => hM1 y (Ioo_subset_Icc_self hy)) hkc hkint
  have hA1 : ∀ x ∈ Ioo 0 L, HasDerivAt A1 (A2 x) x := fun x hx =>
    hasDerivAt_kernelAvg hx hF1cont hF1d hF2Ioo
      (fun y hy => hM2 y (Ioo_subset_Icc_self hy)) hk1c hk1int
  have hkb : ∀ t ∈ Ioc (0 : ℝ) 1, |t * k t| ≤ (2 * Real.sqrt t)⁻¹ := fun t ht => by
    have hk0 : 0 ≤ k t := by simp only [hk]; positivity
    rw [abs_mul, abs_of_pos ht.1, abs_of_nonneg hk0]
    nlinarith [ht.2]
  have hkb2 : ∀ t ∈ Ioc (0 : ℝ) 1, |t * (t * k t)| ≤ (2 * Real.sqrt t)⁻¹ := fun t ht => by
    have hk0 : 0 ≤ k t := by simp only [hk]; positivity
    rw [abs_mul, abs_mul, abs_of_pos ht.1, abs_of_nonneg hk0]
    have : t * k t ≤ k t := by nlinarith [ht.2]
    nlinarith [ht.2, ht.1]
  have hA1b : ∀ x ∈ Ioo 0 L, |A1 x| ≤ M1 := fun x hx =>
    (kernel_bound hx (fun y hy => hM1 y hy) hkb).trans (by rw [abelKernel_integral, mul_one])
  have hA2b : ∀ x ∈ Ioo 0 L, |A2 x| ≤ M2 := fun x hx =>
    (kernel_bound hx (fun y hy => hM2 y hy) hkb2).trans (by rw [abelKernel_integral, mul_one])
  have havg : ∀ x ∈ Ioo 0 L, MassGap192.radialAverage F =ᶠ[𝓝 x] A0 := fun x hx => by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact radialAverage_eq_kernel hy.1
  have hd1 : ∀ x ∈ Ioo 0 L, deriv (MassGap192.radialAverage F) x = A1 x := fun x hx => by
    rw [(havg x hx).deriv_eq]; exact (hA0 x hx).deriv
  have hd1ev : ∀ x ∈ Ioo 0 L, deriv (MassGap192.radialAverage F) =ᶠ[𝓝 x] A1 := fun x hx => by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact hd1 y hy
  have hd2 : ∀ x ∈ Ioo 0 L, deriv (deriv (MassGap192.radialAverage F)) x = A2 x := fun x hx => by
    rw [(hd1ev x hx).deriv_eq]; exact (hA1 x hx).deriv
  set w : ℝ → ℝ := fun s => 1 / 2 * MassGap192.radialAverage F s + 1 / 2 * F s with hw
  set W1 : ℝ → ℝ := fun y => 1 / 2 * A1 y + 1 / 2 * F1 y
  set W2 : ℝ → ℝ := fun y => 1 / 2 * A2 y + 1 / 2 * F2 y
  have hwd : ∀ y ∈ Ioo 0 L, HasDerivAt w (W1 y) y := fun y hy => by
    have h1 : HasDerivAt (MassGap192.radialAverage F) (A1 y) y :=
      ((hA0 y hy).congr_of_eventuallyEq (havg y hy))
    exact (h1.const_mul (1 / 2)).add ((hFd y hy).const_mul (1 / 2))
  have hW1d : ∀ y ∈ Ioo 0 L, HasDerivAt W1 (W2 y) y := fun y hy =>
    ((hA1 y hy).const_mul (1 / 2)).add ((hF1d y hy).const_mul (1 / 2))
  have hPsiEv : ∀ x ∈ Ioo 0 L, MassGap192.dataConePsi L w =ᶠ[𝓝 x]
      fun y => y ^ (3 / 2 : ℝ) * W1 y := fun x hx => by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    unfold MassGap192.dataConePsi
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2), (hwd y hy).deriv]
  have hPsiD : ∀ x ∈ Ioo 0 L, deriv (MassGap192.dataConePsi L w) x =
      3 / 2 * x ^ (3 / 2 - 1 : ℝ) * W1 x + x ^ (3 / 2 : ℝ) * W2 x := fun x hx => by
    rw [(hPsiEv x hx).deriv_eq]
    have := (Real.hasDerivAt_rpow_const (p := 3 / 2) (Or.inl hx.1.ne')).mul (hW1d x hx)
    exact this.deriv
  have hW1b : ∀ x ∈ Ioo 0 L, |W1 x| ≤ M1 := fun x hx => by
    have := hA1b x hx; have := hM1 x (Ioo_subset_Icc_self hx)
    calc |W1 x| ≤ |1 / 2 * A1 x| + |1 / 2 * F1 x| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_mul]; norm_num; linarith
  have hW2b : ∀ x ∈ Ioo 0 L, |W2 x| ≤ M2 := fun x hx => by
    have := hA2b x hx; have := hM2 x (Ioo_subset_Icc_self hx)
    calc |W2 x| ≤ |1 / 2 * A2 x| + |1 / 2 * F2 x| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_mul]; norm_num; linarith
  refine ⟨fun r hr => by rw [hd2 r hr]; exact hA2b r hr, fun r hr => ?_⟩
  rw [hPsiD r hr]
  have e1 : r ^ (3 / 2 - 1 : ℝ) = Real.sqrt r := by
    rw [Real.sqrt_eq_rpow]; norm_num
  have e2 : r ^ (3 / 2 : ℝ) = r * Real.sqrt r := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hr.1.le (by norm_num)]; norm_num
  rw [e1, e2]
  have hs := Real.sqrt_nonneg r
  have b1 := hW1b r hr
  have b2 := hW2b r hr
  have hb1 : 0 ≤ M1 := (abs_nonneg _).trans b1
  have hb2 : 0 ≤ M2 := (abs_nonneg _).trans b2
  calc |3 / 2 * Real.sqrt r * W1 r + r * Real.sqrt r * W2 r|
      ≤ |3 / 2 * Real.sqrt r * W1 r| + |r * Real.sqrt r * W2 r| := abs_add_le _ _
    _ = 3 / 2 * Real.sqrt r * |W1 r| + r * Real.sqrt r * |W2 r| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_pos hr.1]; norm_num
    _ ≤ 3 / 2 * Real.sqrt r * M1 + Rb * Real.sqrt r * M2 := by
        have hRb : 0 ≤ Rb := hL.le.trans hLR
        have hrR : r ≤ Rb := hr.2.le.trans hLR
        have x1 : 3 / 2 * Real.sqrt r * |W1 r| ≤ 3 / 2 * Real.sqrt r * M1 :=
          mul_le_mul_of_nonneg_left b1 (by positivity)
        have x2 : r * Real.sqrt r * |W2 r| ≤ Rb * Real.sqrt r * M2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hrR hs) b2 (abs_nonneg _) (by positivity)
        linarith
    _ = (3 / 2 * M1 + Rb * M2) * Real.sqrt r := by ring

/-- A pointwise `O(√r)` bound on a measurable `g` gives the weighted integral bound
`∫₀^L r^{-σ} g² ≤ C² max(1,L) L` for `0 ≤ σ ≤ 1`, together with integrability. -/
theorem weighted_integral_bound {L C σ : ℝ} (hL : 0 < L) {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ r ∈ Ioo 0 L, |g r| ≤ C * Real.sqrt r) (hσ : σ ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun r => r ^ (-σ) * (g r) ^ 2) volume 0 L ∧
    ∫ r in (0 : ℝ)..L, r ^ (-σ) * (g r) ^ 2 ≤ C ^ 2 * max 1 L * L := by
  have hC0 : 0 ≤ C := by
    have h := hb (L / 2) ⟨by linarith, by linarith⟩
    have hsq : 0 < Real.sqrt (L / 2) := Real.sqrt_pos.2 (by linarith)
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) hsq
  have hpt : ∀ r ∈ Ioo 0 L, r ^ (-σ) * (g r) ^ 2 ≤ C ^ 2 * max 1 L := by
    intro r hr
    have hsq : (g r) ^ 2 ≤ C ^ 2 * r := by
      have h0 : |g r| ^ 2 ≤ (C * Real.sqrt r) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hb r hr) 2
      rw [sq_abs, mul_pow, Real.sq_sqrt hr.1.le] at h0
      exact h0
    have hrp : 0 < r ^ (-σ) := Real.rpow_pos_of_pos hr.1 _
    have hpow : r ^ (-σ) * r ≤ max 1 L := by
      have e : r ^ (-σ) * r = r ^ (1 - σ) := by
        rw [sub_eq_add_neg, Real.rpow_add hr.1, Real.rpow_one, mul_comm]
      rw [e]
      rcases le_or_gt r 1 with h1 | h1
      · exact (Real.rpow_le_one hr.1.le h1 (by linarith [hσ.2])).trans (le_max_left _ _)
      · calc r ^ (1 - σ) ≤ r ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1.le (by linarith [hσ.1])
          _ = r := Real.rpow_one r
          _ ≤ max 1 L := hr.2.le.trans (le_max_right _ _)
    calc r ^ (-σ) * (g r) ^ 2 ≤ r ^ (-σ) * (C ^ 2 * r) :=
          mul_le_mul_of_nonneg_left hsq hrp.le
      _ = C ^ 2 * (r ^ (-σ) * r) := by ring
      _ ≤ C ^ 2 * max 1 L := mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
  have hmeas : Measurable (fun r : ℝ => r ^ (-σ) * (g r) ^ 2) :=
    (measurable_id.pow_const (-σ)).mul (hg.pow_const 2)
  have hint : IntegrableOn (fun r : ℝ => r ^ (-σ) * (g r) ^ 2) (Ioo 0 L) volume := by
    refine Measure.integrableOn_of_bounded (M := C ^ 2 * max 1 L) (by simp)
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hrp : 0 < r ^ (-σ) := Real.rpow_pos_of_pos hr.1 _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrp.le (sq_nonneg _))]
    exact hpt r hr
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).2 hint, ?_⟩
  rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioo 0 L)
    (f := fun r : ℝ => r ^ (-σ) * (g r) ^ 2) (C := C ^ 2 * max 1 L) (by simp)
    (fun r hr => by
      have hrp : 0 < r ^ (-σ) := Real.rpow_pos_of_pos hr.1 _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrp.le (sq_nonneg _))]
      exact hpt r hr)
  have h2 := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using this)
  simpa [Real.volume_real_Ioo, hL.le, mul_comm] using h2

end CriticalCollapse.PsiP199
