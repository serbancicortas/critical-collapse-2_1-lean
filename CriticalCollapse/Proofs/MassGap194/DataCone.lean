module

public import CriticalCollapse.Proofs.MassGap194.AvgDeriv

@[expose] public section

namespace CriticalCollapse.MassGap194

open Set MeasureTheory Filter Topology intervalIntegral

/-- Pointwise `C¹` facts on `(0,L)` for a function `C^{n+1}` on `[0,L]`. -/
lemma interior_hasDerivAt {L : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : ContDiffOn ℝ (n + 1) f (Icc 0 L)) :
    ∀ y ∈ Ioo 0 L, HasDerivAt f (derivWithin f (Icc 0 L) y) y := by
  intro y hy
  have hd : DifferentiableWithinAt ℝ f (Icc 0 L) y :=
    hf.differentiableOn (by simp) y (Ioo_subset_Icc_self hy)
  exact hd.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hy.1 hy.2)

lemma kernel_bound {L x M : ℝ} {g c : ℝ → ℝ} (hx : x ∈ Ioo 0 L)
    (hM : ∀ y ∈ Icc 0 L, |g y| ≤ M) (hc : ∀ t ∈ Ioc (0 : ℝ) 1, |c t| ≤ (2 * Real.sqrt t)⁻¹) :
    |∫ t in (0 : ℝ)..1, g (x * t) * c t| ≤
      M * ∫ t in (0 : ℝ)..1, (2 * Real.sqrt t)⁻¹ := by
  rw [← intervalIntegral.integral_const_mul]
  have := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (f := fun t => g (x * t) * c t) (g := fun t => M * (2 * Real.sqrt t)⁻¹)
    (Filter.Eventually.of_forall (fun t ht => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := hM (x * t) ⟨mul_nonneg hx.1.le ht.1.le, by nlinarith [hx.1, hx.2, ht.1, ht.2]⟩
      exact mul_le_mul h1 (hc t ht) (abs_nonneg _) ((abs_nonneg _).trans h1)))
    (abelKernel_intervalIntegrable.const_mul M)
  simpa [Real.norm_eq_abs] using this

/-- Graph node MG-PSIp#data-cone-initial, analytic core
on the data cone in the radial variable `r ∈ (0,L)`: for `F ∈ C²([0,L])` (on `C`, `F = γ̄X`),
(1) `∂_r² avg_r F = ∫₀¹ t² F''(rt)(2√t)⁻¹ dt` and it is bounded on `(0,L)`; (2) with the cone
trace `w = Y + (γ̄/2)X = ½ avg_r F + ½ F` (B1-out) and `Ψ = r^{3/2} ∂_r w`,
`∂_r Ψ = O(√r)` on `(0,L)`; (3) `I_Ψ^C = ∫₀^L r^{-σ} (∂_r Ψ)² dr < ∞` for `0 ≤ σ ≤ 1`. -/
theorem mgPsiPDataConeInitial_core {L : ℝ} (hL : 0 < L) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc 0 L)) :
    (∀ r ∈ Ioo 0 L, deriv (deriv (MassGap192.radialAverage F)) r =
        ∫ t in (0 : ℝ)..1, t ^ 2 * derivWithin (derivWithin F (Icc 0 L)) (Icc 0 L) (r * t) *
          (2 * Real.sqrt t)⁻¹) ∧
    (∃ C, ∀ r ∈ Ioo 0 L, |deriv (deriv (MassGap192.radialAverage F)) r| ≤ C) ∧
    (∃ C, ∀ r ∈ Ioo 0 L, |deriv (MassGap192.dataConePsi L
        (fun s => 1 / 2 * MassGap192.radialAverage F s + 1 / 2 * F s)) r| ≤ C * Real.sqrt r) ∧
    (∀ σ ∈ Icc (0 : ℝ) 1, IntervalIntegrable (fun r => r ^ (-σ) * (deriv (MassGap192.dataConePsi L
        (fun s => 1 / 2 * MassGap192.radialAverage F s + 1 / 2 * F s)) r) ^ 2) volume 0 L) := by
  set I := Icc (0 : ℝ) L with hIdef
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hL
  set F1 := derivWithin F I with hF1
  set F2 := derivWithin F1 I with hF2
  have hF1c : ContDiffOn ℝ 1 F1 I := hF.derivWithin hU (by norm_num)
  have hF1cont : ContinuousOn F1 I := hF.continuousOn_derivWithin hU (by norm_num)
  have hF2cont : ContinuousOn F2 I := hF1c.continuousOn_derivWithin hU le_rfl
  have hFd : ∀ y ∈ Ioo 0 L, HasDerivAt F (F1 y) y := interior_hasDerivAt (n := 1) hF
  have hF1d : ∀ y ∈ Ioo 0 L, HasDerivAt F1 (F2 y) y := interior_hasDerivAt (n := 0) (by simpa using hF1c)
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hF1cont
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hF2cont
  simp only [Real.norm_eq_abs] at hM1 hM2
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
  set K0 := ∫ t in (0 : ℝ)..1, (2 * Real.sqrt t)⁻¹
  have hA1b : ∀ x ∈ Ioo 0 L, |A1 x| ≤ M1 * K0 := fun x hx => kernel_bound hx hM1 hkb
  have hA2b : ∀ x ∈ Ioo 0 L, |A2 x| ≤ M2 * K0 := fun x hx => kernel_bound hx hM2 hkb2
  -- derivatives of the average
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
  -- the cone trace `w` and `Ψ`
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
  have hW1b : ∀ x ∈ Ioo 0 L, |W1 x| ≤ 1 / 2 * (M1 * K0) + 1 / 2 * M1 := fun x hx => by
    have := hA1b x hx; have := hM1 x (Ioo_subset_Icc_self hx)
    calc |W1 x| ≤ |1 / 2 * A1 x| + |1 / 2 * F1 x| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_mul]; norm_num; linarith
  have hW2b : ∀ x ∈ Ioo 0 L, |W2 x| ≤ 1 / 2 * (M2 * K0) + 1 / 2 * M2 := fun x hx => by
    have := hA2b x hx; have := hM2 x (Ioo_subset_Icc_self hx)
    calc |W2 x| ≤ |1 / 2 * A2 x| + |1 / 2 * F2 x| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, abs_mul]; norm_num; linarith
  set C := 3 / 2 * (1 / 2 * (M1 * K0) + 1 / 2 * M1) + L * (1 / 2 * (M2 * K0) + 1 / 2 * M2)
  have hPsiB : ∀ r ∈ Ioo 0 L, |deriv (MassGap192.dataConePsi L w) r| ≤ C * Real.sqrt r := by
    intro r hr
    rw [hPsiD r hr]
    have e1 : r ^ (3 / 2 - 1 : ℝ) = Real.sqrt r := by
      rw [Real.sqrt_eq_rpow]; norm_num
    have e2 : r ^ (3 / 2 : ℝ) = r * Real.sqrt r := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hr.1.le (by norm_num)]; norm_num
    rw [e1, e2]
    have hs := Real.sqrt_nonneg r
    have b1 := hW1b r hr
    have b2 := hW2b r hr
    have hb1 : 0 ≤ 1 / 2 * (M1 * K0) + 1 / 2 * M1 := (abs_nonneg _).trans b1
    have hb2 : 0 ≤ 1 / 2 * (M2 * K0) + 1 / 2 * M2 := (abs_nonneg _).trans b2
    calc |3 / 2 * Real.sqrt r * W1 r + r * Real.sqrt r * W2 r|
        ≤ |3 / 2 * Real.sqrt r * W1 r| + |r * Real.sqrt r * W2 r| := abs_add_le _ _
      _ = 3 / 2 * Real.sqrt r * |W1 r| + r * Real.sqrt r * |W2 r| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hs, abs_of_pos hr.1]; norm_num
      _ ≤ 3 / 2 * Real.sqrt r * (1 / 2 * (M1 * K0) + 1 / 2 * M1) +
            L * Real.sqrt r * (1 / 2 * (M2 * K0) + 1 / 2 * M2) := by
          gcongr
          · exact hr.2.le
      _ = C * Real.sqrt r := by ring
  refine ⟨fun r hr => ?_, ⟨M2 * K0, fun r hr => by rw [hd2 r hr]; exact hA2b r hr⟩,
    ⟨C, hPsiB⟩, ?_⟩
  · rw [hd2 r hr]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [k]
    ring
  · intro σ hσ
    have hC0 : 0 ≤ C := by
      have h := hPsiB (L / 2) ⟨by linarith, by linarith⟩
      have hsq : 0 < Real.sqrt (L / 2) := Real.sqrt_pos.2 (by linarith)
      exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h) hsq
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
    refine Measure.integrableOn_of_bounded (M := C ^ 2 * max 1 L) (by simp) ?_ ?_
    · exact ((measurable_id.pow_const (-σ)).mul ((measurable_deriv _).pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hb := hPsiB r hr
      have hsq : (deriv (MassGap192.dataConePsi L w) r) ^ 2 ≤ C ^ 2 * r := by
        have h0 : |deriv (MassGap192.dataConePsi L w) r| ^ 2 ≤ (C * Real.sqrt r) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hb 2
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
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hrp.le (sq_nonneg _))]
      calc r ^ (-σ) * (deriv (MassGap192.dataConePsi L w) r) ^ 2 ≤ r ^ (-σ) * (C ^ 2 * r) :=
            mul_le_mul_of_nonneg_left hsq hrp.le
        _ = C ^ 2 * (r ^ (-σ) * r) := by ring
        _ ≤ C ^ 2 * max 1 L := mul_le_mul_of_nonneg_left hpow (sq_nonneg _)

end CriticalCollapse.MassGap194
