module

public import CriticalCollapse.Proofs.Gt18p.VolterraTriangle

@[expose] public section

namespace CriticalCollapse
namespace Gt18p

open Set MeasureTheory

/-- Graph node GT-18p#delta-geometry-log-estimates:
the reciprocal flat radius is integrable on a null rectangle touching the centre
at one corner. The incoming logarithmic integral controls this corner singularity. -/
theorem reciprocal_gap_rectangle_integrable {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    Integrable (fun p : ℝ × ℝ => (p.2 - p.1)⁻¹)
      ((volume.restrict (Ioc 0 u)).prod (volume.restrict (Ioc u v))) := by
  let μ := volume.restrict (Ioc (0 : ℝ) u)
  let ν := volume.restrict (Ioc u v)
  have hm : Measurable (fun p : ℝ × ℝ => (p.2 - p.1)⁻¹) := by fun_prop
  have hslice : ∀ y, u < y → Integrable (fun x => (y - x)⁻¹) μ := by
    intro y hy
    have hc : ContinuousOn (fun x => (y - x)⁻¹) (Icc 0 u) :=
      (continuous_const.sub continuous_id).continuousOn.inv₀ (by intro x hx; change y - x ≠ 0; linarith [hx.2])
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).1
      (hc.intervalIntegrable_of_Icc (μ := volume) hu)
  have he : ∀ y, u < y → (∫ x, ‖(y - x)⁻¹‖ ∂μ) = logWeight u y := by
    intro y hy
    calc
      _ = ∫ x in 0..u, (y - x)⁻¹ := by
        rw [intervalIntegral.integral_of_le hu]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith [hx.2] : 0 < y - x))]
      _ = _ := gt18p_reciprocal_gap_integral hu hy
  have hlog : Integrable (fun y => logWeight u y) ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).1 (gt18p_logWeight_incoming_integrable u u v)
  apply (integrable_prod_iff' hm.aestronglyMeasurable).2
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hslice y hy.1
  · apply hlog.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact (he y hy.1).symm

/-- Graph node GT-18p#delta-geometry-log-estimates:
the integral of the corner reciprocal-radius kernel is at most the outer width. -/
theorem reciprocal_gap_rectangle_integral_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (∫ y in u..v, ∫ x in 0..u, (y - x)⁻¹) ≤ v := by
  have he : (∫ y in u..v, ∫ x in 0..u, (y - x)⁻¹) = ∫ y in u..v, logWeight u y := by
    apply intervalIntegral.integral_congr_uIoo
    intro y hy
    rw [uIoo_of_le huv] at hy
    exact gt18p_reciprocal_gap_integral hu hy.1
  rw [he]
  exact gt18p_logWeight_incoming_integral_le hu huv

/-- Graph node GT-18p#delta-geometry-log-estimates:
the incoming `L¹` Volterra estimate, controlled by bulk gap-weighted energy.
The touching-corner singularity is handled by its integrable logarithmic kernel. -/
theorem volterra_gap_L1_sq {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (CentreExt.centreTriangle 0 v)) :
    (∫ y in u..v, |∫ x in 0..u, f (x, y)|) ^ 2 ≤
      v * (∫ y in u..v, ∫ x in 0..u, (y - x) * f (x, y) ^ 2) := by
  let μ := volume.restrict (Ioc (0 : ℝ) u)
  let ν := volume.restrict (Ioc u v)
  let Q := Icc (0 : ℝ) u ×ˢ Icc u v
  have hQD : Q ⊆ CentreExt.centreTriangle 0 v := by
    intro p hp
    exact ⟨hp.1.1, hp.1.2.trans hp.2.1, hp.2.2⟩
  have hfQ : ContinuousOn f Q := hf.mono hQD
  have hF : Integrable f (μ.prod ν) := by
    dsimp [μ, ν]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hfQ.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hE : Integrable (fun p => (p.2 - p.1) * f p ^ 2) (μ.prod ν) := by
    have hc : ContinuousOn (fun p => (p.2 - p.1) * f p ^ 2) Q :=
      (continuous_snd.sub continuous_fst).continuousOn.mul (hfQ.pow 2)
    dsimp [μ, ν]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hEabs : Integrable (fun p => (p.2 - p.1) * |f p| ^ 2) (μ.prod ν) := by
    simpa only [sq_abs] using hE
  have hrpos : ∀ᵐ p : ℝ × ℝ ∂μ.prod ν, 0 < p.2 - p.1 := by
    dsimp [μ, ν]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    linarith [hp.1.2, hp.2.1]
  have hR := reciprocal_gap_rectangle_integrable hu huv
  have hcs := weighted_integral_sq_le hrpos hF.abs hR hEabs
  simp only [sq_abs] at hcs
  have hFvalue : (∫ p, |f p| ∂μ.prod ν) = ∫ y in u..v, ∫ x in 0..u, |f (x, y)| := by
    rw [integral_prod_symm _ hF.abs]
    simp only [μ, ν, intervalIntegral.integral_of_le hu, intervalIntegral.integral_of_le huv]
  have hRvalue : (∫ p : ℝ × ℝ, (p.2 - p.1)⁻¹ ∂μ.prod ν) =
      ∫ y in u..v, ∫ x in 0..u, (y - x)⁻¹ := by
    rw [integral_prod_symm _ hR]
    simp only [ intervalIntegral.integral_of_le hu, intervalIntegral.integral_of_le huv]
  have hEvalue : (∫ p, (p.2 - p.1) * f p ^ 2 ∂μ.prod ν) =
      ∫ y in u..v, ∫ x in 0..u, (y - x) * f (x, y) ^ 2 := by
    rw [integral_prod_symm _ hE]
    simp only [μ, ν, intervalIntegral.integral_of_le hu, intervalIntegral.integral_of_le huv]
  rw [hFvalue, hRvalue, hEvalue] at hcs
  have henergy : 0 ≤ ∫ y in u..v, ∫ x in 0..u, (y - x) * f (x, y) ^ 2 := by
    apply intervalIntegral.integral_nonneg huv
    intro y hy
    apply intervalIntegral.integral_nonneg hu
    intro x hx
    exact mul_nonneg (sub_nonneg.mpr (hx.2.trans hy.1)) (sq_nonneg _)
  have hbound := mul_le_mul_of_nonneg_right (reciprocal_gap_rectangle_integral_le hu huv) henergy
  have hm : MapsTo (fun y => (u, y)) (Icc u v) (CentreExt.centreTriangle 0 v) := by
    intro y hy
    exact ⟨hu, hy.1, hy.2⟩
  have hFc := ((continuousOn_incomingIntegral hf).comp
    (continuous_const.prodMk continuous_id).continuousOn hm).abs
  have hGc := (continuousOn_incomingIntegral hf.abs).comp
    (continuous_const.prodMk continuous_id).continuousOn hm
  have hFint : IntervalIntegrable (fun y => |∫ x in 0..u, f (x, y)|) volume u v :=
    hFc.intervalIntegrable_of_Icc huv
  have hGint : IntervalIntegrable (fun y => ∫ x in 0..u, |f (x, y)|) volume u v :=
    hGc.intervalIntegrable_of_Icc huv
  have hFG := intervalIntegral.integral_mono_on huv hFint hGint
    (fun y _ => intervalIntegral.abs_integral_le_integral_abs hu)
  have hFn : 0 ≤ ∫ y in u..v, |∫ x in 0..u, f (x, y)| :=
    intervalIntegral.integral_nonneg_of_forall huv (fun _ => abs_nonneg _)
  nlinarith [hcs.trans hbound]

/-- Graph node GT-18p#delta-geometry-log-estimates:
a nonnegative rectangle energy inside `Δ_s` is bounded by the whole bulk energy. -/
theorem rectangle_energy_le_past {s d u v : ℝ} (hs : 0 ≤ s) (hsd : s ≤ d)
    (hp : (u, v) ∈ pastTriangle s d) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (CentreExt.centreTriangle 0 d))
    (hgn : ∀ p ∈ CentreExt.centreTriangle 0 d, 0 ≤ g p) :
    (∫ y in u..v, ∫ x in 0..u, g (x, y)) ≤ ∫ x in 0..s, ∫ y in x..d, g (x, y) := by
  have hQ : (Icc 0 u ×ˢ Icc u v : Set (ℝ × ℝ)) ⊆ CentreExt.centreTriangle 0 d := by
    intro p hp'
    exact ⟨hp'.1.1, hp'.1.2.trans hp'.2.1, hp'.2.2.trans hp.2.2.2⟩
  have hI : IntegrableOn g (Icc 0 u ×ˢ Icc u v) volume :=
    (hg.mono hQ).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hI' : IntegrableOn g (uIoc 0 u ×ˢ uIoc u v) := by
    rw [uIoc_of_le hp.1, uIoc_of_le hp.2.2.1]
    exact hI.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap := intervalIntegral_intervalIntegral_swap (F := fun x y => g (x, y)) hI'
  rw [← hswap]
  have hProd : Integrable g ((volume.restrict (Ioc 0 u)).prod (volume.restrict (Ioc u v))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hI.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hRect : IntervalIntegrable (fun x => ∫ y in u..v, g (x, y)) volume 0 u := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.1).2
    change Integrable (fun x => ∫ y in u..v, g (x, y)) (volume.restrict (Ioc 0 u))
    simpa only [intervalIntegral.integral_of_le hp.2.2.1] using hProd.integral_prod_left
  have hPint := past_inner_integrable hs hsd hg
  have hPintu := past_inner_integrable hp.1 (hp.2.1.trans hsd) hg
  have hfirst : (∫ x in 0..u, ∫ y in u..v, g (x, y)) ≤ ∫ x in 0..u, ∫ y in x..d, g (x, y) := by
    apply intervalIntegral.integral_mono_on hp.1 hRect hPintu
    intro x hx
    have hm : MapsTo (fun y => (x, y)) (Icc x d) (CentreExt.centreTriangle 0 d) := by
      intro y hy
      exact ⟨hx.1, hy.1, hy.2⟩
    have hgy := (hg.comp (continuous_const.prodMk continuous_id).continuousOn hm).intervalIntegrable_of_Icc
      (μ := volume) (hx.2.trans (hp.2.1.trans hsd))
    have hga : ∀ᵐ y ∂volume.restrict (Ioc x d), 0 ≤ g (x, y) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hgn _ ⟨hx.1, hy.1.le, hy.2⟩
    exact intervalIntegral.integral_mono_interval hx.2 hp.2.2.1 hp.2.2.2 hga hgy
  have hPn : ∀ᵐ x ∂volume.restrict (Ioc 0 s), 0 ≤ ∫ y in x..d, g (x, y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    apply intervalIntegral.integral_nonneg (hx.2.trans hsd)
    intro y hy
    exact hgn _ ⟨hx.1.le, hy.1, hy.2⟩
  exact hfirst.trans (intervalIntegral.integral_mono_interval le_rfl hp.1 hp.2.1 hPn hPint)

/-- Graph node GT-18p#delta-geometry-log-estimates:
the incoming `L¹` norm is controlled by the whole bulk gap-weighted energy on `Δ_s`. -/
theorem volterra_gap_L1_triangle_sq {s d u v : ℝ} (hs : 0 ≤ s) (hsd : s ≤ d)
    (hp : (u, v) ∈ pastTriangle s d) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (CentreExt.centreTriangle 0 d)) :
    (∫ y in u..v, |∫ x in 0..u, f (x, y)|) ^ 2 ≤
      d * (∫ x in 0..s, ∫ y in x..d, (y - x) * f (x, y) ^ 2) := by
  have hsub : CentreExt.centreTriangle 0 v ⊆ CentreExt.centreTriangle 0 d := by
    intro p hp'
    exact ⟨hp'.1, hp'.2.1, hp'.2.2.trans hp.2.2.2⟩
  have hc : ContinuousOn (fun p => (p.2 - p.1) * f p ^ 2) (CentreExt.centreTriangle 0 d) :=
    (continuous_snd.sub continuous_fst).continuousOn.mul (hf.pow 2)
  have hn : ∀ p ∈ CentreExt.centreTriangle 0 d, 0 ≤ (p.2 - p.1) * f p ^ 2 := by
    intro p hp'
    exact mul_nonneg (sub_nonneg.mpr hp'.2.1) (sq_nonneg _)
  have hrect := rectangle_energy_le_past hs hsd hp hc hn
  have hbulk : 0 ≤ ∫ x in 0..s, ∫ y in x..d, (y - x) * f (x, y) ^ 2 := by
    apply intervalIntegral.integral_nonneg hs
    intro x hx
    apply intervalIntegral.integral_nonneg (hx.2.trans hsd)
    intro y hy
    exact hn (x, y) ⟨hx.1, hy.1, hy.2⟩
  have h₁ := volterra_gap_L1_sq hp.1 hp.2.2.1 (hf.mono hsub)
  have h₂ := mul_le_mul_of_nonneg_left hrect (hp.1.trans hp.2.2.1)
  have h₃ := mul_le_mul_of_nonneg_right hp.2.2.2 hbulk
  exact h₁.trans (h₂.trans h₃)

end Gt18p
end CriticalCollapse
