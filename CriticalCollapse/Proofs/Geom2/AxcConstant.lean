module

public import Mathlib

@[expose] public section

namespace CriticalCollapse
namespace Geom2

open Filter Topology Real

/-- Antiderivative `F(t) = √(1+t) - √t + arctan √t` of the GT-AXC step-3 integrand. -/
noncomputable def axcPrim (t : ℝ) : ℝ := √(1 + t) - √t + Real.arctan √t

theorem axcPrim_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt axcPrim ((√(1 + t) - √t) / (2 * (1 + t))) t := by
  have hs0 : 0 < √t := Real.sqrt_pos.mpr ht
  have hR0 : 0 < √(1 + t) := Real.sqrt_pos.mpr (by linarith)
  have h1 : HasDerivAt (fun t => √(1 + t)) (1 / (2 * √(1 + t))) t := by
    have := ((hasDerivAt_id t).const_add 1).sqrt (by simp; linarith)
    simpa using this
  have h2 : HasDerivAt (fun t => √t) (1 / (2 * √t)) t := Real.hasDerivAt_sqrt ht.ne'
  have h3 := h2.arctan
  have hs : √t ^ 2 = t := Real.sq_sqrt ht.le
  have hR : √(1 + t) ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
  have h : HasDerivAt axcPrim
      (1 / (2 * √(1 + t)) - 1 / (2 * √t) + 1 / (1 + √t ^ 2) * (1 / (2 * √t))) t :=
    (h1.sub h2).add h3
  convert h using 1
  rw [hs]
  field_simp
  linear_combination (√t) * hR - (√(1 + t)) * hs

/-- Partial for graph node GT-AXC#c1-solution (GT-AXC step 3):
the contraction constant
`C₀ = ∫₀^∞ (√(1+t) - √t) / (2(1+t)) dt = π/2 - 1`. -/
theorem gtAxc_contractionConstant :
    ∫ t in Set.Ioi (0 : ℝ), (√(1 + t) - √t) / (2 * (1 + t)) = π / 2 - 1 := by
  have hcont : Continuous axcPrim := by
    unfold axcPrim
    exact ((continuous_const.add continuous_id).sqrt.sub continuous_id.sqrt).add
      (Real.continuous_arctan.comp continuous_id.sqrt)
  have hF0 : axcPrim 0 = 1 := by simp [axcPrim]
  have hlim : Tendsto axcPrim atTop (𝓝 (π / 2)) := by
    have hdiff : Tendsto (fun t : ℝ => √(1 + t) - √t) atTop (𝓝 0) := by
      have hup : Tendsto (fun t : ℝ => (√t)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have := Real.sqrt_le_sqrt (show t ≤ 1 + t by linarith)
        linarith
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hs0 : 0 < √t := Real.sqrt_pos.mpr ht
        have hs : √t ^ 2 = t := Real.sq_sqrt ht.le
        have : √(1 + t) ≤ √t + (√t)⁻¹ := by
          rw [Real.sqrt_le_iff]
          refine ⟨by positivity, ?_⟩
          have hinv : √t * (√t)⁻¹ = 1 := mul_inv_cancel₀ hs0.ne'
          nlinarith [sq_nonneg ((√t)⁻¹)]
        linarith
    have hat : Tendsto (fun t : ℝ => Real.arctan √t) atTop (𝓝 (π / 2)) :=
      (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp Real.tendsto_sqrt_atTop
    have := hdiff.add hat
    rw [zero_add] at this
    exact this
  have hmain := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
    (g := axcPrim) (a := 0) hcont.continuousWithinAt
    (fun t ht => axcPrim_hasDerivAt ht)
    (fun t ht => by
      have ht' : (0 : ℝ) < t := ht
      have := Real.sqrt_le_sqrt (show t ≤ 1 + t by linarith)
      apply div_nonneg (by linarith) (by linarith))
    hlim
  rw [hmain, hF0]

end Geom2
end CriticalCollapse
