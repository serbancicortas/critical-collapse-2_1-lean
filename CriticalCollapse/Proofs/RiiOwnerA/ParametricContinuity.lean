module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.RiiOwnerA

open Set MeasureTheory

/-- Graph node RII-BC (RII-MAIN-GAPS §6.2): an affine change to the fixed
unit interval proves continuity of a source integral with two moving endpoints,
including when the endpoints coincide. Only the clamped integration segments
need lie in the integrand's continuity carrier. -/
theorem variable_interval_integral_continuous {X : Type*} [TopologicalSpace X] {S : Set X}
    {a b : X → ℝ} {f : X → ℝ → ℝ}
    (ha : ContinuousOn a S) (hb : ContinuousOn b S)
    (hf : Continuous (fun z : S × ℝ =>
      f z.1 (a z.1 + (b z.1 - a z.1) * max 0 (min 1 z.2)))) :
    ContinuousOn (fun p => ∫ t in a p..b p, f p t) S := by
  let F : S → ℝ → ℝ := fun p t => f p (a p + (b p - a p) * max 0 (min 1 t))
  have hF : Continuous F.uncurry := hf
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hF (0 : ℝ) 1
  have hc := ((continuousOn_iff_continuous_domRestrict.1 hb).sub
    (continuousOn_iff_continuous_domRestrict.1 ha)).mul hi
  apply continuousOn_iff_continuous_domRestrict.2
  convert hc using 1
  funext p
  change (∫ t in a p..b p, f p t) = (b p - a p) * (∫ t in (0 : ℝ)..1, F p t)
  have hEq : (∫ t in (0 : ℝ)..1, F p t) =
      ∫ t in (0 : ℝ)..1, f p (a p + (b p - a p) * t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : 0 ≤ t ∧ t ≤ 1 := by simpa using ht
    simp only [F, min_eq_right ht'.2, max_eq_right ht'.1]
  rw [hEq]
  have h := intervalIntegral.smul_integral_comp_add_mul (f p)
    (a := (0 : ℝ)) (b := 1) (b p - a p) (a p)
  simpa only [smul_eq_mul, mul_zero, add_zero, mul_one, add_sub_cancel] using h.symm

end CriticalCollapse.RiiOwnerA
