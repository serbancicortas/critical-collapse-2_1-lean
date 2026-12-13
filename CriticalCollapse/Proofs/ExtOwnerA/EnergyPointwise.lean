module

public import Mathlib

@[expose] public section
namespace CriticalCollapse.ExtOwnerA
open Set

/-- Graph nodes P5IMP-A3/A4 (P51-P52-IMPROVE §§2.2–2.3): a nonnegative
power in the negative u interval integrates uniformly as epsilon tends
to zero, with no logarithmic loss. -/
theorem negative_power_integral_bound {u b p C : ℝ} {f : ℝ → ℝ}
    (hub : u ≤ b) (hb : b < 0) (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hf : ContinuousOn f (Icc u b))
    (hbound : ∀ s ∈ Icc u b, f s ≤ C*|s|^(p-1)) :
    (∫ s in u..b, f s) ≤ C*|u|^p := by
  have hu : u < 0 := hub.trans_lt hb
  have hx : 0 < |u| := abs_pos.mpr hu.ne
  have hpoint : ∀ s ∈ Icc u b, f s ≤ C*|u|^(p-1) := by
    intro s hs
    have hs0 : s < 0 := hs.2.trans_lt hb
    have hsu : |s| ≤ |u| := by rw [abs_of_neg hs0,abs_of_neg hu]; linarith [hs.1]
    exact (hbound s hs).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg s) hsu (by linarith)) hC)
  have hh := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hub
    (hf.intervalIntegrable_of_Icc hub) intervalIntegrable_const hpoint
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hh
  have hlen : b-u ≤ |u| := by rw [abs_of_neg hu]; linarith
  apply hh.trans
  calc
    (b-u)*(C*|u|^(p-1)) ≤ |u| *(C*|u|^(p-1)) :=
      mul_le_mul_of_nonneg_right hlen (by positivity)
    _ = C*|u|^p := by
      rw [mul_left_comm,mul_comm |u| (|u|^(p-1)),← Real.rpow_add_one hx.ne']
      congr 1
      ring

/-- Graph node P5IMP-A4 (P51-P52-IMPROVE §2.2): the outgoing integral
of a V-linear scalar jet has the cubic V weight. -/
theorem outgoing_square_integral_bound {V C W : ℝ} {f : ℝ → ℝ}
    (hV : 0 ≤ V) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hf : ContinuousOn f (Icc 0 V))
    (hbound : ∀ s ∈ Icc 0 V, |f s| ≤ C*s*W) :
    (∫ s in 0..V, (f s)^2) ≤ C^2*V^3*W^2 := by
  have hpoint : ∀ s ∈ Icc 0 V, (f s)^2 ≤ C^2*V^2*W^2 := by
    intro s hs
    have hb := (hbound s hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs.2 hC) hW)
    have hh := (sq_le_sq₀ (abs_nonneg (f s)) (show 0 ≤ C*V*W by positivity)).mpr hb
    simpa only [sq_abs,mul_pow] using hh
  have hh := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hV
    ((hf.pow 2).intervalIntegrable_of_Icc hV) intervalIntegrable_const hpoint
  convert hh using 1
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring

/-- Graph nodes P5IMP-A3/A4 (P51-P52-IMPROVE §§2.2–2.3): continuous
scalar jets on a compact negative rectangle give continuous fixed-height
outgoing integrals, so their bulk integrals are well-defined. -/
theorem outgoing_integral_continuous {a b T V : ℝ} {f : ℝ × ℝ → ℝ}
    (hab : a < b) (hT : 0 < T) (hV : V ∈ Icc 0 T)
    (hf : ContinuousOn f (Icc a b ×ˢ Icc 0 T)) :
    ContinuousOn (fun u => ∫ v in 0..V, f (u,v)^2) (Icc a b) := by
  let P := fun p : ℝ × ℝ => ((projIcc a b hab.le p.1:ℝ),(projIcc 0 T hT.le p.2:ℝ))
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hPmem (p : ℝ × ℝ) : P p ∈ Icc a b ×ˢ Icc 0 T :=
    ⟨(projIcc a b hab.le p.1).property,(projIcc 0 T hT.le p.2).property⟩
  let F := fun p => f (P p)
  have hF : Continuous F := hf.comp_continuous hP hPmem
  have hc : Continuous (fun u => ∫ v in 0..V, F (u,v)^2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun u v => F (u,v)^2) (μ := MeasureTheory.volume) (by fun_prop) 0 V
  apply hc.continuousOn.congr
  intro u hu
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le hV.1] at hv
  have hvT : v ∈ Icc 0 T := ⟨hv.1,hv.2.trans hV.2⟩
  have he : P (u,v) = (u,v) := by
    apply Prod.ext
    · exact congrArg Subtype.val (projIcc_of_mem hab.le hu)
    · exact congrArg Subtype.val (projIcc_of_mem hT.le hvT)
  simp only [F,he]

end CriticalCollapse.ExtOwnerA
