module

public import CriticalCollapse.Proofs.AxcK3.Geometry
public import CriticalCollapse.Proofs.AxcK3.OneDimensional
public import CriticalCollapse.Proofs.AxcK3.Suprema

@[expose] public section

namespace CriticalCollapse.AxcK3Verified

open Set MeasureTheory Real

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K1), L.263,L.270):
the horizontal transport is bounded by the coefficient-ratio bound times
the section bound and the exact square-root cone factor. -/
theorem gtAxc_K1Q_of_bounds {η a b κ x y Θ S : ℝ} (R : Radius η a b κ)
    (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) (hz : (x, y) ≠ (0, 0))
    {p : ℝ × ℝ → ℝ} (hp : IsTransportField η p)
    (hS : ∀ t ∈ Icc 0 x, |p (t, y)| ≤ S)
    (hΘ : ∀ t ∈ Icc 0 x, radiusA η R.r (t, y) / radiusB η R.r (t, y) ≤ Θ) :
    IntervalIntegrable (fun t => radiusA η R.r (t, y) * p (t, y) /
      (2 * Real.sqrt (R.r (t, y)))) volume 0 x ∧
    |transportQ η R.r p ⟨(x, y), ⟨⟨hx, hy⟩, hz⟩⟩| ≤
      Θ * (1 - Real.sqrt (R.r (0, y) / R.r (x, y))) * S := by
  have hm : MapsTo (fun t : ℝ => (t, y)) (Icc 0 x) (quadrant η) :=
    fun t ht => ⟨⟨ht.1, ht.2.trans hx.2⟩, hy⟩
  have hcont := R.regular.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn hm
  have hderiv : ∀ t ∈ Ioo 0 x, HasDerivAt (fun t => R.r (t, y))
      (radiusB η R.r (t, y)) t := by
    intro t ht
    have htη : t ∈ Ioo 0 η := ⟨ht.1, ht.2.trans_le hx.2⟩
    exact (R.hasDerivWithinAt_x ⟨htη.1.le, htη.2.le⟩ hy).hasDerivAt
      (Icc_mem_nhds htη.1 htη.2)
  have hpos : ∀ t ∈ Ioo 0 x, 0 < R.r (t, y) := by
    intro t ht
    exact R.pos (hm ⟨ht.1.le, ht.2.le⟩)
      (fun he => (ne_of_gt ht.1) (congrArg Prod.fst he))
  have hB : ∀ t ∈ Ioo 0 x, 0 ≤ radiusB η R.r (t, y) := by
    intro t ht
    exact (R.coefficients_pos (hm ⟨ht.1.le, ht.2.le⟩)).2.le
  have hf : AEStronglyMeasurable (fun t => radiusA η R.r (t, y) * p (t, y) /
      (2 * Real.sqrt (R.r (t, y)))) (volume.restrict (Ioo 0 x)) := by
    have hA := (R.continuous_A.comp
      (continuous_id.prodMk continuous_const).continuousOn
      (hm.mono_left Ioo_subset_Icc_self)).aestronglyMeasurable (μ := volume) measurableSet_Ioo
    have hr := ((hcont.mono Ioo_subset_Icc_self).sqrt).aestronglyMeasurable (μ := volume) measurableSet_Ioo
    exact (hA.mul (measurable_sliceQ hp hx hy)).div₀
      (aestronglyMeasurable_const.mul hr)
  have hb : ∀ t ∈ Ioo 0 x, |radiusA η R.r (t, y) * p (t, y) /
      (2 * Real.sqrt (R.r (t, y)))| ≤
        (Θ * S) * (radiusB η R.r (t, y) / (2 * Real.sqrt (R.r (t, y)))) := by
    intro t ht
    have ht' : t ∈ Icc 0 x := ⟨ht.1.le, ht.2.le⟩
    have hc := R.coefficients_pos (hm ht')
    have hratio := (div_le_iff₀ hc.2).1 (hΘ t ht')
    have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS t ht')
    have hnum : radiusA η R.r (t, y) * |p (t, y)| ≤
        (Θ * radiusB η R.r (t, y)) * S :=
      mul_le_mul hratio (hS t ht') (abs_nonneg _) (le_trans hc.1.le hratio)
    rw [abs_div, abs_mul, abs_of_pos hc.1, abs_of_pos (mul_pos (by norm_num)
      (Real.sqrt_pos.mpr (hpos t ht)))]
    have hd := div_le_div_of_nonneg_right hnum
      (show 0 ≤ 2 * Real.sqrt (R.r (t, y)) by positivity)
    convert hd using 1
    ring
  obtain ⟨hi, he⟩ := gtAxc_dominated_sqrt_integral hx.1 hcont hderiv hpos hB hf hb
  refine ⟨hi, ?_⟩
  have hre := Real.sqrt_pos.mpr (R.pos ⟨hx, hy⟩ hz)
  have hr0 := R.nonneg (show (0, y) ∈ quadrant η from ⟨⟨le_rfl, R.eta_pos.le⟩, hy⟩)
  unfold transportQ
  rw [abs_div, abs_of_pos hre]
  calc
    |∫ t in (0 : ℝ)..x, radiusA η R.r (t, y) * p (t, y) /
        (2 * Real.sqrt (R.r (t, y)))| / Real.sqrt (R.r (x, y)) ≤
        (Θ * S * (Real.sqrt (R.r (x, y)) - Real.sqrt (R.r (0, y)))) /
          Real.sqrt (R.r (x, y)) := div_le_div_of_nonneg_right he hre.le
    _ = Θ * (1 - Real.sqrt (R.r (0, y) / R.r (x, y))) * S := by
      rw [Real.sqrt_div hr0]
      field_simp

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K1), L.263,L.270):
the vertical transport is bounded by the coefficient-ratio bound times
the section bound and the exact square-root cone factor. -/
theorem gtAxc_K1P_of_bounds {η a b κ y x Θ S : ℝ} (R : Radius η a b κ)
    (hy : y ∈ Icc 0 η) (hx : x ∈ Icc 0 η) (hz : (x, y) ≠ (0, 0))
    {p : ℝ × ℝ → ℝ} (hp : IsTransportField η p)
    (hS : ∀ t ∈ Icc 0 y, |p (x, t)| ≤ S)
    (hΘ : ∀ t ∈ Icc 0 y, radiusB η R.r (x, t) / radiusA η R.r (x, t) ≤ Θ) :
    IntervalIntegrable (fun t => radiusB η R.r (x, t) * p (x, t) /
      (2 * Real.sqrt (R.r (x, t)))) volume 0 y ∧
    |transportP η R.r p ⟨(x, y), ⟨⟨hx, hy⟩, hz⟩⟩| ≤
      Θ * (1 - Real.sqrt (R.r (x, 0) / R.r (x, y))) * S := by
  have hm : MapsTo (fun t : ℝ => (x, t)) (Icc 0 y) (quadrant η) :=
    fun t ht => ⟨hx, ⟨ht.1, ht.2.trans hy.2⟩⟩
  have hcont := R.regular.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn hm
  have hderiv : ∀ t ∈ Ioo 0 y, HasDerivAt (fun t => R.r (x, t))
      (radiusA η R.r (x, t)) t := by
    intro t ht
    have htη : t ∈ Ioo 0 η := ⟨ht.1, ht.2.trans_le hy.2⟩
    exact (R.hasDerivWithinAt_y hx ⟨htη.1.le, htη.2.le⟩).hasDerivAt
      (Icc_mem_nhds htη.1 htη.2)
  have hpos : ∀ t ∈ Ioo 0 y, 0 < R.r (x, t) := by
    intro t ht
    exact R.pos (hm ⟨ht.1.le, ht.2.le⟩)
      (fun he => (ne_of_gt ht.1) (congrArg Prod.snd he))
  have hB : ∀ t ∈ Ioo 0 y, 0 ≤ radiusA η R.r (x, t) := by
    intro t ht
    exact (R.coefficients_pos (hm ⟨ht.1.le, ht.2.le⟩)).1.le
  have hf : AEStronglyMeasurable (fun t => radiusB η R.r (x, t) * p (x, t) /
      (2 * Real.sqrt (R.r (x, t)))) (volume.restrict (Ioo 0 y)) := by
    have hB := (R.continuous_B.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (hm.mono_left Ioo_subset_Icc_self)).aestronglyMeasurable (μ := volume) measurableSet_Ioo
    have hr := ((hcont.mono Ioo_subset_Icc_self).sqrt).aestronglyMeasurable (μ := volume) measurableSet_Ioo
    exact (hB.mul (measurable_sliceP hp hx hy)).div₀
      (aestronglyMeasurable_const.mul hr)
  have hb : ∀ t ∈ Ioo 0 y, |radiusB η R.r (x, t) * p (x, t) /
      (2 * Real.sqrt (R.r (x, t)))| ≤
        (Θ * S) * (radiusA η R.r (x, t) / (2 * Real.sqrt (R.r (x, t)))) := by
    intro t ht
    have ht' : t ∈ Icc 0 y := ⟨ht.1.le, ht.2.le⟩
    have hc := R.coefficients_pos (hm ht')
    have hratio := (div_le_iff₀ hc.1).1 (hΘ t ht')
    have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS t ht')
    have hnum : radiusB η R.r (x, t) * |p (x, t)| ≤
        (Θ * radiusA η R.r (x, t)) * S :=
      mul_le_mul hratio (hS t ht') (abs_nonneg _) (le_trans hc.2.le hratio)
    rw [abs_div, abs_mul, abs_of_pos hc.2, abs_of_pos (mul_pos (by norm_num)
      (Real.sqrt_pos.mpr (hpos t ht)))]
    have hd := div_le_div_of_nonneg_right hnum
      (show 0 ≤ 2 * Real.sqrt (R.r (x, t)) by positivity)
    convert hd using 1
    ring
  obtain ⟨hi, he⟩ := gtAxc_dominated_sqrt_integral hy.1 hcont hderiv hpos hB hf hb
  refine ⟨hi, ?_⟩
  have hre := Real.sqrt_pos.mpr (R.pos ⟨hx, hy⟩ hz)
  have hr0 := R.nonneg (show (x, 0) ∈ quadrant η from ⟨hx, ⟨le_rfl, R.eta_pos.le⟩⟩)
  unfold transportP
  rw [abs_div, abs_of_pos hre]
  calc
    |∫ t in (0 : ℝ)..y, radiusB η R.r (x, t) * p (x, t) /
        (2 * Real.sqrt (R.r (x, t)))| / Real.sqrt (R.r (x, y)) ≤
        (Θ * S * (Real.sqrt (R.r (x, y)) - Real.sqrt (R.r (x, 0)))) /
          Real.sqrt (R.r (x, y)) := div_le_div_of_nonneg_right he hre.le
    _ = Θ * (1 - Real.sqrt (R.r (x, 0) / R.r (x, y))) * S := by
      rw [Real.sqrt_div hr0]
      field_simp


/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K1), L.263):
the horizontal transport bound with the exact section and ratio suprema. -/
theorem gtAxc_K1Q {η a b κ x y : ℝ} (R : Radius η a b κ)
    {p : ℝ × ℝ → ℝ} (hp : IsTransportField η p)
    (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) (hz : (x, y) ≠ (0, 0)) :
    |transportQ η R.r p ⟨(x, y), ⟨⟨hx, hy⟩, hz⟩⟩| ≤ ratioQSup η R.r *
      (1 - Real.sqrt (R.r (0, y) / R.r (x, y))) * sectionQSup p x y := by
  exact (gtAxc_K1Q_of_bounds R hx hy hz hp
    (fun t ht => gtAxc_le_sectionQSup hp hx hy ht)
    (fun t ht => R.le_ratioQSup ⟨⟨ht.1, ht.2.trans hx.2⟩, hy⟩)).2

/-- Graph node GT-AXC#two-step (CTMAIN-ORDER §B.3 (K1), L.263):
the symmetric vertical transport bound with the exact suprema. -/
theorem gtAxc_K1P {η a b κ x y : ℝ} (R : Radius η a b κ)
    {p : ℝ × ℝ → ℝ} (hp : IsTransportField η p)
    (hx : x ∈ Icc 0 η) (hy : y ∈ Icc 0 η) (hz : (x, y) ≠ (0, 0)) :
    |transportP η R.r p ⟨(x, y), ⟨⟨hx, hy⟩, hz⟩⟩| ≤ ratioPSup η R.r *
      (1 - Real.sqrt (R.r (x, 0) / R.r (x, y))) * sectionPSup p x y := by
  exact (gtAxc_K1P_of_bounds R hy hx hz hp
    (fun t ht => gtAxc_le_sectionPSup hp hx hy ht)
    (fun t ht => R.le_ratioPSup ⟨hx, ⟨ht.1, ht.2.trans hy.2⟩⟩)).2


end CriticalCollapse.AxcK3Verified
