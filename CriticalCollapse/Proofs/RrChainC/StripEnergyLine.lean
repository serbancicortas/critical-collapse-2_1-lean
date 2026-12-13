module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.5): the scalar transport
on a negative closed incoming segment gives its boundary energy plus
the positive bulk energy, with the source factor four. The terminal
datum vanishes and the derivative is taken within the closed segment. -/
theorem strip2B_energyLine {a b : ℝ} (hab : a ≤ b) (hb : b < 0)
    {f G : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hG : ContinuousOn G (Icc a b)) (hfb : f b = 0)
    (hode : ∀ s ∈ Icc a b,
      HasDerivWithinAt f (f s / (2*|s|) + G s) (Icc a b) s) :
    f a ^ 2 + (∫ s in a..b, |s|⁻¹ * f s ^ 2) ≤
      4 * ∫ s in a..b, |s| * G s ^ 2 := by
  have hU : ∀ s ∈ Icc a b, 0 < |s| :=
    fun s hs => abs_pos.mpr (hs.2.trans_lt hb).ne
  have hw : ContinuousOn (fun s : ℝ => |s|⁻¹) (Icc a b) :=
    continuous_abs.continuousOn.inv₀ (fun s hs => (hU s hs).ne')
  have hE : ContinuousOn (fun s => |s|⁻¹ * f s ^ 2) (Icc a b) := hw.mul (hf.pow 2)
  have hS : ContinuousOn (fun s => |s| * G s ^ 2) (Icc a b) :=
    continuous_abs.continuousOn.mul (hG.pow 2)
  have hF : ContinuousOn (fun s => f s * G s) (Icc a b) := hf.mul hG
  have hder : ∀ s ∈ Ioo a b,
      HasDerivAt (fun x => f x ^ 2) (|s|⁻¹*f s^2 + 2*(f s*G s)) s := by
    intro s hs
    have h := ((hode s ⟨hs.1.le,hs.2.le⟩).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)).pow 2
    convert h using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hf.pow 2) hder ((hE.add (hF.const_mul 2)).intervalIntegrable_of_Icc hab)
  have hid : (∫ s in a..b, |s|⁻¹*f s^2) +
      2*(∫ s in a..b, f s*G s) = -(f a^2) := by
    rw [intervalIntegral.integral_add (hE.intervalIntegrable_of_Icc hab)
      ((hF.const_mul 2).intervalIntegrable_of_Icc hab),
      intervalIntegral.integral_const_mul] at hftc
    simpa only [Pi.pow_apply, hfb, zero_pow (by decide : 2 ≠ 0), zero_sub] using hftc
  have hpoint : ∀ s ∈ Icc a b,
      -(2*(f s*G s)) ≤ (|s|⁻¹*f s^2)/2 + 2*|s| * G s^2 := by
    intro s hs
    have hpos := hU s hs
    have hsq := div_nonneg (sq_nonneg (f s + 2*|s| * G s))
      (show (0 : ℝ) ≤ 2*|s| by positivity)
    have heq : (f s + 2*|s| * G s)^2 / (2*|s|) =
        |s|⁻¹*f s^2/2 + 2*|s| * G s^2 + 2*(f s*G s) := by
      field_simp
      ring
    rw [heq] at hsq
    linarith
  have hbound := intervalIntegral.integral_mono_on (μ := volume) hab
    ((hF.const_mul (-2)).intervalIntegrable_of_Icc hab)
    ((hE.div_const 2 |>.add (hS.const_mul 2)).intervalIntegrable_of_Icc hab)
    (fun s hs => by simpa only [Pi.add_apply, neg_mul, mul_assoc] using hpoint s hs)
  simp only [Pi.add_apply] at hbound
  simp only [intervalIntegral.integral_add (hE.div_const 2 |>.intervalIntegrable_of_Icc hab)
      ((hS.const_mul 2).intervalIntegrable_of_Icc hab),
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul] at hbound
  nlinarith [sq_nonneg (f a)]

end CriticalCollapse.RrChainC
