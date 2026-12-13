module

public import CriticalCollapse.Proofs.AxcGeo2.TransportCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.BnChainD

open Set Filter Topology MeasureTheory AxcK3Verified

/-- Graph node BNC09-06 ( and CTMAIN-ORDER §B.5
use-site addition): the ACTUAL square-root transport integrals converge
under the common linear radius lower bound. The proof supplies the
integrable C/sqrt(t) domination at the vanishing corner; no positive
radius minimum or limit mixed derivative is assumed. -/
theorem bnc0906_singular_integral_limit {H c B : ℝ}
    (hH : 0 ≤ H) (hc : 0 < c) (hB : 0 ≤ B)
    {Rn Nn : ℕ → ℝ → ℝ} {R N : ℝ → ℝ}
    (hRn : ∀ n, ContinuousOn (Rn n) (Icc 0 H))
    (hNn : ∀ n, ContinuousOn (Nn n) (Icc 0 H))
    (hR : ContinuousOn R (Icc 0 H)) (hN : ContinuousOn N (Icc 0 H))
    (hlower : ∀ n, ∀ t ∈ Icc 0 H, c*t ≤ Rn n t)
    (hbound : ∀ n, ∀ t ∈ Icc 0 H, |Nn n t| ≤ B)
    (hlR : ∀ t ∈ Icc 0 H, Tendsto (fun n => Rn n t) atTop (𝓝 (R t)))
    (hlN : ∀ t ∈ Icc 0 H, Tendsto (fun n => Nn n t) atTop (𝓝 (N t))) :
    IntervalIntegrable (fun t => N t/(2*Real.sqrt (R t))) volume 0 H ∧
      Tendsto (fun n => ∫ t in (0:ℝ)..H, Nn n t/(2*Real.sqrt (Rn n t))) atTop
        (𝓝 (∫ t in (0:ℝ)..H, N t/(2*Real.sqrt (R t)))) := by
  have hlow (t : ℝ) (ht : t ∈ Icc 0 H) : c*t ≤ R t :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hlR t ht)
      (Eventually.of_forall (fun n => hlower n t ht))
  have hInt (n : ℕ) := AxcGeo2.sqrt_kernel_integrable hH hc (hRn n) (hNn n) (hlower n)
  have hbase : IntervalIntegrable (fun t : ℝ => 1/(2*Real.sqrt t)) volume 0 H :=
    (gtAxc_sqrt_weight_integral hH continuousOn_id (fun t _ => hasDerivAt_id t)
      (fun _ ht => ht.1) (fun _ _ => by norm_num)).1
  refine ⟨AxcGeo2.sqrt_kernel_integrable hH hc hR hN hlow,?_⟩
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t => B/Real.sqrt c*(1/(2*Real.sqrt t)))
  · apply Eventually.of_forall
    intro n
    rw [uIoc_of_le hH]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hH).mp (hInt n)).aestronglyMeasurable
  · apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro t ht
    rw [uIoc_of_le hH] at ht
    have ht0 : 0 < t := ht.1
    have hrt : 0 < Rn n t := (mul_pos hc ht0).trans_le (hlower n t ⟨ht.1.le,ht.2⟩)
    have hs : Real.sqrt c*Real.sqrt t ≤ Real.sqrt (Rn n t) := by
      rw [← Real.sqrt_mul hc.le]
      exact Real.sqrt_le_sqrt (hlower n t ⟨ht.1.le,ht.2⟩)
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hrt))]
    calc
      _ ≤ B/(2*(Real.sqrt c*Real.sqrt t)) :=
        div_le_div₀ hB (hbound n t ⟨ht.1.le,ht.2⟩) (by positivity)
          (mul_le_mul_of_nonneg_left hs (by norm_num))
      _ = _ := by ring
  · exact hbase.const_mul _
  · apply Eventually.of_forall
    intro t ht
    rw [uIoc_of_le hH] at ht
    have hrt : 0 < R t := (mul_pos hc ht.1).trans_le (hlow t ⟨ht.1.le,ht.2⟩)
    exact (hlN t ⟨ht.1.le,ht.2⟩).div
      (tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto _).comp (hlR t ⟨ht.1.le,ht.2⟩)))
      (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hrt).ne')

/-- Graph node BNC09-06 (CTMAIN-ORDER §B.5):
(T-P) or (T-Q) passes to the C1 limit on the FULL closed characteristic,
using the proved singular integral passage rather than a mixed-derivative
assumption on that limit. The source 2 in the denominator is retained. -/
theorem bnc0906_sqrt_transport_limit {H c B : ℝ}
    (hH : 0 ≤ H) (hc : 0 < c) (hB : 0 ≤ B)
    {Rn Nn Yn : ℕ → ℝ → ℝ} {R N Y : ℝ → ℝ}
    (hRn : ∀ n, ContinuousOn (Rn n) (Icc 0 H))
    (hNn : ∀ n, ContinuousOn (Nn n) (Icc 0 H))
    (hR : ContinuousOn R (Icc 0 H)) (hN : ContinuousOn N (Icc 0 H))
    (hlower : ∀ n, ∀ t ∈ Icc 0 H, c*t ≤ Rn n t)
    (hbound : ∀ n, ∀ t ∈ Icc 0 H, |Nn n t| ≤ B)
    (hlR : ∀ t ∈ Icc 0 H, Tendsto (fun n => Rn n t) atTop (𝓝 (R t)))
    (hlN : ∀ t ∈ Icc 0 H, Tendsto (fun n => Nn n t) atTop (𝓝 (N t)))
    (hlY0 : Tendsto (fun n => Yn n 0) atTop (𝓝 (Y 0)))
    (hlYH : Tendsto (fun n => Yn n H) atTop (𝓝 (Y H)))
    (heq : ∀ n, Real.sqrt (Rn n H)*Yn n H = Real.sqrt (Rn n 0)*Yn n 0+
      ∫ t in (0:ℝ)..H, Nn n t/(2*Real.sqrt (Rn n t))) :
    IntervalIntegrable (fun t => N t/(2*Real.sqrt (R t))) volume 0 H ∧
      Real.sqrt (R H)*Y H = Real.sqrt (R 0)*Y 0+
        ∫ t in (0:ℝ)..H, N t/(2*Real.sqrt (R t)) := by
  obtain ⟨hi,hl⟩ := bnc0906_singular_integral_limit hH hc hB hRn hNn hR hN hlower hbound hlR hlN
  have hleft := ((Real.continuous_sqrt.tendsto _).comp (hlR H ⟨hH,le_rfl⟩)).mul hlYH
  have hright := (((Real.continuous_sqrt.tendsto _).comp (hlR 0 ⟨le_rfl,hH⟩)).mul hlY0).add hl
  exact ⟨hi,tendsto_nhds_unique hleft (hright.congr' (Eventually.of_forall (fun n => (heq n).symm)))⟩

end CriticalCollapse.BnChainD
