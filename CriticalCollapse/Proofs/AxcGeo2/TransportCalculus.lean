module

public import CriticalCollapse.Proofs.AxcGeo2.Calculus
public import CriticalCollapse.Proofs.AxcK3.OneDimensional

@[expose] public section

namespace CriticalCollapse.AxcGeo2

open Set MeasureTheory AxcK3Verified

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 steps 4-5, L.245-L.247):
a continuous bounded numerator divided by sqrt R is integrable at a zero
endpoint whenever R has a positive linear lower bound. -/
theorem sqrt_kernel_integrable {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c)
    {R n : ℝ → ℝ} (hR : ContinuousOn R (Icc 0 L))
    (hn : ContinuousOn n (Icc 0 L))
    (hlower : ∀ t ∈ Icc 0 L, c * t ≤ R t) :
    IntervalIntegrable (fun t => n t / (2 * Real.sqrt (R t))) volume 0 L := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hn.abs
  have hbound : ∀ t ∈ Icc 0 L, |n t| ≤ M := fun t ht => hM ⟨t, ht, rfl⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hbound 0 ⟨le_rfl, hL⟩)
  have hpos : ∀ t ∈ Ioo 0 L, 0 < R t :=
    fun t ht => (mul_pos hc ht.1).trans_le (hlower t ⟨ht.1.le, ht.2.le⟩)
  have hcont : ContinuousOn (fun t => n t / (2 * Real.sqrt (R t))) (Ioo 0 L) :=
    (hn.mono Ioo_subset_Icc_self).div
      (continuousOn_const.mul (hR.mono Ioo_subset_Icc_self).sqrt)
      (fun t ht => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hpos t ht)).ne')
  apply (gtAxc_dominated_sqrt_integral hL continuousOn_id
    (fun t _ => hasDerivAt_id t) (fun _ ht => ht.1)
    (fun _ _ => by norm_num)
    (hcont.aestronglyMeasurable (μ := volume) measurableSet_Ioo) (M := M / Real.sqrt c) ?_).1
  intro t ht
  have ht0 := ht.1
  have hct : 0 < Real.sqrt c * Real.sqrt t := mul_pos (Real.sqrt_pos.mpr hc) (Real.sqrt_pos.mpr ht0)
  have hs : Real.sqrt c * Real.sqrt t ≤ Real.sqrt (R t) := by
    rw [← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt (hlower t ⟨ht.1.le, ht.2.le⟩)
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt (R t))]
  calc
    |n t| / (2 * Real.sqrt (R t)) ≤ M / (2 * (Real.sqrt c * Real.sqrt t)) :=
      div_le_div₀ hM0 (hbound t ⟨ht.1.le, ht.2.le⟩) (by positivity)
        (mul_le_mul_of_nonneg_left hs (by norm_num))
    _ = M / Real.sqrt c * (1 / (2 * Real.sqrt t)) := by ring

/-- Graph node GT-AXC#if-form (CTMAIN-ORDER §B.2 steps 4-5, L.245-L.247):
FTC for a continuous square-root weighted field, allowing a singular
integrable transport source at the initial endpoint. -/
theorem sqrt_transport_ftc {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c)
    {R H n : ℝ → ℝ} (hR : ContinuousOn R (Icc 0 L))
    (hH : ContinuousOn H (Icc 0 L)) (hn : ContinuousOn n (Icc 0 L))
    (hlower : ∀ t ∈ Icc 0 L, c * t ≤ R t)
    (hd : ∀ t ∈ Ioo 0 L, HasDerivAt (fun t => Real.sqrt (R t) * H t)
      (n t / (2 * Real.sqrt (R t))) t) :
    Real.sqrt (R L) * H L = Real.sqrt (R 0) * H 0 +
      ∫ t in (0 : ℝ)..L, n t / (2 * Real.sqrt (R t)) := by
  have hi := sqrt_kernel_integrable hL hc hR hn hlower
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL
    (hR.sqrt.mul hH) hd hi
  dsimp only [Pi.mul_apply] at he
  linarith

end CriticalCollapse.AxcGeo2
