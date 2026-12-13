module

public import CriticalCollapse.Proofs.Ria279.ClippedStepZeroSeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt

/-- R63B-3-SRC-CLIPPED L157: the source radius is bounded by its root
value along the incoming-then-outgoing path entirely contained in Delta. -/
theorem r63b3srcClipped_radiusMonotone7 {D : Set (ℝ × ℝ)} {u v seam : ℝ}
    (hseam : u ≤ seam) {r : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hr1 : ContDiffOn ℝ 1 r D)
    (hsub : clippedDelta7 u v seam ⊆ D)
    (hU : ∀ p ∈ clippedDelta7 u v seam, partialU D r p ≤ 0)
    (hV : ∀ p ∈ clippedDelta7 u v seam, 0 ≤ partialV D r p) :
    ∀ p ∈ clippedDelta7 u v seam, r p ≤ r (u,v) := by
  let T := clippedDelta7 u v seam
  intro p hp
  have hsegU : ∀ t ∈ Icc u p.1, (t,p.2) ∈ T :=
    fun t ht => ⟨ht.1,le_min (ht.2.trans (le_min_iff.mp hp.2.1).1) (ht.2.trans (le_min_iff.mp hp.2.1).2),hp.2.2⟩
  have hsegV : ∀ t ∈ Icc p.2 v, (u,t) ∈ T :=
    fun t ht => ⟨le_rfl,le_min ((hp.1.trans (le_min_iff.mp hp.2.1).1).trans ht.1) hseam,ht.2⟩
  have hiU := Energy2.integral_partialU_segment (a := u) (b := p.1) (V := p.2) hD hr1
    (by simpa only [uIcc_of_le hp.1] using (fun t ht => hsub (hsegU t ht)))
  have hiV := Energy2.integral_partialV_segment (a := p.2) (b := v) (u := u) hD hr1
    (by simpa only [uIcc_of_le hp.2.2] using (fun t ht => hsub (hsegV t ht)))
  have hnU : 0 ≤ ∫ t in u..p.1, -partialU D r (t,p.2) :=
    intervalIntegral.integral_nonneg hp.1 (fun t ht => by
      have hh := hU _ (hsegU t ht)
      linarith)
  have hnV : 0 ≤ ∫ t in p.2..v, partialV D r (u,t) :=
    intervalIntegral.integral_nonneg hp.2.2 (fun t ht => by
      have hh := hV _ (hsegV t ht)
      linarith)
  rw [intervalIntegral.integral_neg,hiU] at hnU
  rw [hiV] at hnV
  linarith

end CriticalCollapse.Ria279
