module

public import CriticalCollapse.Proofs.AxcK3.ConeKernel
public import CriticalCollapse.Proofs.AxcK3.Suprema

@[expose] public section

namespace CriticalCollapse.AxcK3Verified

open Set MeasureTheory Real

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.264):
the dimensionless cone factor is nonnegative on the source interval. -/
theorem gtAxc_lambda0_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (hh : κ ≤ 1 / 2) :
    0 ≤ Real.sqrt (AxcK.axcRho κ) * (Real.pi / 2) - 1 := by
  have hd : 0 < 1 - κ := by linarith
  have hr : 1 ≤ AxcK.axcRho κ := by
    apply (le_div_iff₀ hd).2
    linarith
  have hs : 1 ≤ Real.sqrt (AxcK.axcRho κ) := by simpa using Real.sqrt_le_sqrt hr
  nlinarith [Real.one_le_pi_div_two]

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.264,L.271-L.275):
cone preservation for a positive horizontal coordinate. -/
theorem gtAxc_K2_pos {η a b κ x y M : ℝ} (R : Radius η a b κ)
    (hx : x ∈ Icc 0 η) (hx0 : 0 < x) (hy : y ∈ Icc 0 η) (hM : 0 ≤ M)
    (hz : (x, y) ≠ (0, 0))
    {q : ℝ × ℝ → ℝ}
    (hqSlice : AEStronglyMeasurable (fun t => q (x, t)) (volume.restrict (Ioo 0 y)))
    (hq : ∀ t ∈ Icc 0 y, |q (x, t)| ≤
      M * (1 - Real.sqrt (R.r (0, t) / R.r (x, t)))) :
    IntervalIntegrable (fun t => radiusB η R.r (x, t) * q (x, t) /
      (2 * Real.sqrt (R.r (x, t)))) volume 0 y ∧
    |transportP η R.r q ⟨(x, y), ⟨⟨hx, hy⟩, hz⟩⟩| ≤ ratioPSup η R.r * M *
      (Real.sqrt (AxcK.axcRho κ) * (Real.pi / 2) - 1) := by
  let L := (1 - κ) * b * x
  let D := (1 + κ) * b * x
  have hk : 0 < 1 - κ := by linarith [R.kappa_le_half]
  have hL : 0 < L := mul_pos (mul_pos hk R.b_pos) hx0
  have hLD : L ≤ D := by dsimp [L, D]; nlinarith [mul_nonneg R.kappa_nonneg (mul_nonneg R.b_pos.le hx0.le)]
  have hD : 0 < D := hL.trans_le hLD
  have h0 : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, R.eta_pos.le⟩
  have hm : MapsTo (fun t : ℝ => (x, t)) (Icc 0 y) (quadrant η) :=
    fun t ht => ⟨hx, ⟨ht.1, ht.2.trans hy.2⟩⟩
  have hrt : ∀ t ∈ Icc 0 y, 0 < R.r (x, t) := by
    intro t ht
    exact R.pos (hm ht) (fun he => hx0.ne' (congrArg Prod.fst he))
  have hc : ContinuousOn (fun t => R.r (x, t)) (Icc 0 y) :=
    R.regular.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hm
  have hd : ∀ t ∈ Ioo 0 y, HasDerivAt (fun t => R.r (x, t))
      (radiusA η R.r (x, t)) t := by
    intro t ht
    exact (R.hasDerivWithinAt_y hx ⟨ht.1.le, ht.2.le.trans hy.2⟩).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le hy.2))
  have hd0 : ∀ t ∈ Ioo 0 y, 0 ≤ radiusA η R.r (x, t) :=
    fun t ht => (R.coefficients_pos (hm ⟨ht.1.le, ht.2.le⟩)).1.le
  have hLR : L ≤ R.r (x, 0) := by
    have hh := (R.linear_bounds hx h0).1
    simpa [L, mul_assoc] using hh
  have hb : ∀ t ∈ Icc 0 y,
      |radiusB η R.r (x, t) * q (x, t) / (2 * Real.sqrt (R.r (x, t)))| ≤
        (ratioPSup η R.r * M) *
          (coneKernel D (R.r (x, t)) * radiusA η R.r (x, t)) := by
    intro t ht
    have hr := hrt t ht
    have hp := R.coefficients_pos (hm ht)
    have hdiff : R.r (x, t) - R.r (0, t) ≤ D := by
      have hh := (R.increment_x h0 hx hx.1 ⟨ht.1, ht.2.trans hy.2⟩).2
      simpa [D] using hh
    have harg : 1 - D / R.r (x, t) ≤ R.r (0, t) / R.r (x, t) := by
      apply (le_div_iff₀ hr).2
      have he := div_mul_cancel₀ D hr.ne'
      nlinarith
    have hsqrt := Real.sqrt_le_sqrt harg
    have hq' : |q (x, t)| ≤ M * (1 - Real.sqrt (1 - D / R.r (x, t))) :=
      (hq t ht).trans (mul_le_mul_of_nonneg_left (by linarith) hM)
    have hratio : radiusB η R.r (x, t) ≤ ratioPSup η R.r * radiusA η R.r (x, t) :=
      (div_le_iff₀ hp.1).1 (R.le_ratioPSup (hm ht))
    have hn := mul_le_mul hratio hq' (abs_nonneg (q (x, t)))
      (mul_nonneg R.ratioSup_nonneg.2 hp.1.le)
    rw [abs_div, abs_mul, abs_of_pos hp.2, abs_of_pos (mul_pos (by norm_num)
      (Real.sqrt_pos.mpr hr))]
    have hh := div_le_div_of_nonneg_right hn
      (show 0 ≤ 2 * Real.sqrt (R.r (x, t)) by positivity)
    unfold coneKernel
    convert hh using 1
    ring
  have hf : AEStronglyMeasurable (fun t => radiusB η R.r (x, t) * q (x, t) /
      (2 * Real.sqrt (R.r (x, t)))) (volume.restrict (Ioo 0 y)) := by
    have hB := (R.continuous_B.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (hm.mono_left Ioo_subset_Icc_self)).aestronglyMeasurable
        (μ := volume) measurableSet_Ioo
    have hr := ((hc.mono Ioo_subset_Icc_self).sqrt).aestronglyMeasurable
      (μ := volume) measurableSet_Ioo
    exact (hB.mul hqSlice).div₀
      (aestronglyMeasurable_const.mul hr)
  have hn := gtAxc_cone_integral_control hy.1 hL hLD
    (mul_nonneg R.ratioSup_nonneg.2 hM) hc hd hd0 hLR hf hb
  refine ⟨hn.1, ?_⟩
  have hre := Real.sqrt_pos.mpr (hrt y ⟨hy.1, le_rfl⟩)
  have hLE : L ≤ R.r (x, y) := hLR.trans (R.edge_le hx hy).2
  have hrootL := Real.sqrt_pos.mpr hL
  have hrootD : Real.sqrt D / Real.sqrt L = Real.sqrt (AxcK.axcRho κ) := by
    rw [← Real.sqrt_div hD.le]
    congr 1
    dsimp [D, L, AxcK.axcRho]
    field_simp [R.b_pos.ne']
  have hnum : 0 ≤ Real.sqrt D * (Real.pi / 2) - Real.sqrt L := by
    have hs := Real.sqrt_le_sqrt hLD
    have hh := mul_le_mul_of_nonneg_left Real.one_le_pi_div_two (Real.sqrt_nonneg D)
    nlinarith
  have hnorm : (Real.sqrt D * (Real.pi / 2) - Real.sqrt L) / Real.sqrt (R.r (x, y)) ≤
      Real.sqrt (AxcK.axcRho κ) * (Real.pi / 2) - 1 := by
    calc
      (Real.sqrt D * (Real.pi / 2) - Real.sqrt L) / Real.sqrt (R.r (x, y)) ≤
          (Real.sqrt D * (Real.pi / 2) - Real.sqrt L) / Real.sqrt L :=
        div_le_div_of_nonneg_left hnum hrootL (Real.sqrt_le_sqrt hLE)
      _ = (Real.sqrt D / Real.sqrt L) * (Real.pi / 2) - 1 := by field_simp
      _ = Real.sqrt (AxcK.axcRho κ) * (Real.pi / 2) - 1 := by rw [hrootD]
  unfold transportP
  rw [abs_div, abs_of_pos hre]
  calc
    |∫ t in (0 : ℝ)..y, radiusB η R.r (x, t) * q (x, t) / (2 * Real.sqrt (R.r (x, t)))| /
        Real.sqrt (R.r (x, y)) ≤
        (ratioPSup η R.r * M) * (Real.sqrt D * (Real.pi / 2) - Real.sqrt L) /
          Real.sqrt (R.r (x, y)) := div_le_div_of_nonneg_right hn.2 hre.le
    _ = (ratioPSup η R.r * M) * ((Real.sqrt D * (Real.pi / 2) - Real.sqrt L) /
        Real.sqrt (R.r (x, y))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (mul_nonneg R.ratioSup_nonneg.2 hM)

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.271):
on the vertical edge the cone condition forces the transport to vanish. -/
theorem gtAxc_K2_axis {η a b κ y M : ℝ} (R : Radius η a b κ)
    (hy : y ∈ Icc 0 η) (hy0 : y ≠ 0) {q : ℝ × ℝ → ℝ}
    (hq : ∀ t ∈ Icc 0 y, t ≠ 0 → |q (0, t)| ≤
      M * (1 - Real.sqrt (R.r (0, t) / R.r (0, t)))) :
    transportP η R.r q ⟨(0, y), ⟨⟨⟨le_rfl, R.eta_pos.le⟩, hy⟩,
      fun he => hy0 (congrArg Prod.snd he)⟩⟩ = 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 η := ⟨le_rfl, R.eta_pos.le⟩
  have hi : (∫ t in (0 : ℝ)..y,
      radiusB η R.r (0, t) * q (0, t) / (2 * Real.sqrt (R.r (0, t)))) = 0 := by
    calc
      _ = ∫ t in (0 : ℝ)..y, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        apply Filter.Eventually.of_forall
        intro t ht
        rw [uIoc_of_le hy.1] at ht
        have hp := R.pos (show (0, t) ∈ quadrant η from ⟨h0, ⟨ht.1.le, ht.2.trans hy.2⟩⟩)
          (fun he => ht.1.ne' (congrArg Prod.snd he))
        have hqt := hq t ⟨ht.1.le, ht.2⟩ ht.1.ne'
        rw [div_self hp.ne', Real.sqrt_one, sub_self, mul_zero] at hqt
        have hq0 : q (0, t) = 0 := abs_nonpos_iff.mp hqt
        simp [hq0]
      _ = 0 := by simp
  simp [transportP, hi]

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.271): the
axis integrand is zero almost everywhere and hence absolutely integrable. -/
theorem gtAxc_K2_axis_integrable {η a b κ y M : ℝ} (R : Radius η a b κ)
    (hy : y ∈ Icc 0 η) {q : ℝ × ℝ → ℝ}
    (hq : ∀ t ∈ Icc 0 y, t ≠ 0 → |q (0, t)| ≤
      M * (1 - Real.sqrt (R.r (0, t) / R.r (0, t)))) :
    IntervalIntegrable (fun t => radiusB η R.r (0, t) * q (0, t) /
      (2 * Real.sqrt (R.r (0, t)))) volume 0 y := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy.1]
  have hzero : (fun t => radiusB η R.r (0, t) * q (0, t) /
      (2 * Real.sqrt (R.r (0, t)))) =ᵐ[volume.restrict (Ioc 0 y)]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have htη : t ∈ Icc 0 η := ⟨ht.1.le, ht.2.trans hy.2⟩
    have hp := R.pos
      (show (0, t) ∈ quadrant η from ⟨⟨le_rfl, R.eta_pos.le⟩, htη⟩)
      (fun he => ht.1.ne' (congrArg Prod.snd he))
    have hqt := hq t ⟨ht.1.le, ht.2⟩ ht.1.ne'
    rw [div_self hp.ne', Real.sqrt_one, sub_self, mul_zero] at hqt
    have hq0 : q (0, t) = 0 := abs_nonpos_iff.mp hqt
    simp [hq0]
  exact (integrable_congr hzero).2
    (integrable_zero ℝ ℝ (volume.restrict (Ioc 0 y)))

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K2), L.264):
cone preservation for every source-domain point and bounded measurable input.
The cone premise excludes the undefined corner value. -/
theorem gtAxc_K2 {η a b κ x y M : ℝ} (R : Radius η a b κ)
    (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) (hz : (x, y) ≠ (0, 0))
    (hM : 0 ≤ M) {q : ℝ × ℝ → ℝ} (hqField : IsTransportField η q)
    (hq : ∀ t ∈ Icc 0 y, (x, t) ≠ (0, 0) → |q (x, t)| ≤
      M * (1 - Real.sqrt (R.r (0, t) / R.r (x, t)))) :
    |transportP η R.r q ⟨(x, y), ⟨⟨hx, hy⟩, hz⟩⟩| ≤ ratioPSup η R.r * M *
      (Real.sqrt (AxcK.axcRho κ) * (Real.pi / 2) - 1) := by
  by_cases hx0 : x = 0
  · subst x
    have hy0 : y ≠ 0 := by
      intro he
      exact hz (by simp [he])
    have hcone : ∀ t ∈ Icc 0 y, t ≠ 0 → |q (0, t)| ≤
        M * (1 - Real.sqrt (R.r (0, t) / R.r (0, t))) := by
      intro t ht ht0
      exact hq t ht (by simpa using ht0)
    rw [gtAxc_K2_axis R hy hy0 hcone, abs_zero]
    exact mul_nonneg (mul_nonneg R.ratioSup_nonneg.2 hM)
      (gtAxc_lambda0_nonneg R.kappa_nonneg R.kappa_le_half)
  · exact (gtAxc_K2_pos R hx (lt_of_le_of_ne hx.1 (Ne.symm hx0)) hy hM hz
      (measurable_sliceP hqField hx hy)
      (fun t ht => hq t ht (fun he => hx0 (congrArg Prod.fst he)))).2

end CriticalCollapse.AxcK3Verified
