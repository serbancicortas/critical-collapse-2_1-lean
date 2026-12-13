module

public import CriticalCollapse.Proofs.Ria279.ClippedIntegrabilitySeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory CentreExt

/-- R63B-3-SRC-CLIPPED L157: monotone integration on the exact Delta. -/
theorem r63b3srcClipped_bulkMono7 {u v seam : ℝ} (huv : u ≤ v) (hseam : u ≤ seam)
    {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f (clippedDelta7 u v seam))
    (hg : ContinuousOn g (clippedDelta7 u v seam))
    (hle : ∀ p ∈ clippedDelta7 u v seam, f p ≤ g p) :
    (∫ s in u..min v seam, ∫ t in s..v, f (s,t)) ≤
      ∫ s in u..min v seam, ∫ t in s..v, g (s,t) := by
  apply intervalIntegral.integral_mono_on (le_min huv hseam)
    (r63b3srcClipped_integrable7 huv hseam hf).1
    (r63b3srcClipped_integrable7 huv hseam hg).1
  intro s hs
  have hsv : s ≤ v := hs.2.trans (min_le_left _ _)
  have hm : MapsTo (fun t => (s,t)) (Icc s v) (clippedDelta7 u v seam) :=
    fun t ht => ⟨hs.1,le_min ht.1 (hs.2.trans (min_le_right _ _)),ht.2⟩
  exact intervalIntegral.integral_mono_on hsv
    ((hf.comp (by fun_prop) hm).intervalIntegrable_of_Icc hsv)
    ((hg.comp (by fun_prop) hm).intervalIntegrable_of_Icc hsv) (fun t ht => hle _ (hm ht))

/-- R63B-3-SRC-CLIPPED L157: linearity on Delta, with integrability
proved from continuity on Delta itself. -/
theorem r63b3srcClipped_bulkAdd7 {u v seam : ℝ} (huv : u ≤ v) (hseam : u ≤ seam)
    {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f (clippedDelta7 u v seam))
    (hg : ContinuousOn g (clippedDelta7 u v seam)) :
    (∫ s in u..min v seam, ∫ t in s..v, (f (s,t)+g (s,t))) =
      (∫ s in u..min v seam, ∫ t in s..v, f (s,t))+
      (∫ s in u..min v seam, ∫ t in s..v, g (s,t)) := by
  calc
    _ = ∫ s in u..min v seam, ((∫ t in s..v, f (s,t))+(∫ t in s..v, g (s,t))) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (le_min huv hseam)] at hs
      have hsv : s ≤ v := hs.2.trans (min_le_left _ _)
      have hm : MapsTo (fun t => (s,t)) (Icc s v) (clippedDelta7 u v seam) :=
        fun t ht => ⟨hs.1,le_min ht.1 (hs.2.trans (min_le_right _ _)),ht.2⟩
      exact intervalIntegral.integral_add
        ((hf.comp (by fun_prop) hm).intervalIntegrable_of_Icc hsv)
        ((hg.comp (by fun_prop) hm).intervalIntegrable_of_Icc hsv)
    _ = _ := intervalIntegral.integral_add (r63b3srcClipped_integrable7 huv hseam hf).1
      (r63b3srcClipped_integrable7 huv hseam hg).1

/-- R63B-3-SRC-CLIPPED L157: sliced quadratic densities cost at most
two source widths times their flux level. Only contained segments occur. -/
theorem r63b3srcClipped_density7 {u v seam F : ℝ}
    (huv : u ≤ v) (hseam : u ≤ seam) (hF : 0 ≤ F)
    {a b : ℝ × ℝ → ℝ} (ha : ContinuousOn a (clippedDelta7 u v seam))
    (hb : ContinuousOn b (clippedDelta7 u v seam))
    (hfa : ∀ t ∈ Icc u v, (∫ s in u..min t seam, (a (s,t))^2) ≤ F)
    (hfb : ∀ s ∈ Icc u (min v seam), (∫ t in s..v, (b (s,t))^2) ≤ F) :
    (∫ s in u..min v seam, ∫ t in s..v, ((a (s,t))^2+(b (s,t))^2)) ≤
      2*(v-u)*F := by
  have hA : ContinuousOn (fun p => (a p)^2) (clippedDelta7 u v seam) := ha.pow 2
  have hB : ContinuousOn (fun p => (b p)^2) (clippedDelta7 u v seam) := hb.pow 2
  have hiA := intervalIntegral.integral_mono_on huv
    (r63b3srcClipped_integrable7 huv hseam hA).2
    (intervalIntegrable_const (c := F)) hfa
  have hiB := intervalIntegral.integral_mono_on (le_min huv hseam)
    (r63b3srcClipped_integrable7 huv hseam hB).1
    (intervalIntegrable_const (c := F)) hfb
  rw [← r63b3srcClipped_swap7 huv hseam hA] at hiA
  rw [r63b3srcClipped_bulkAdd7 huv hseam hA hB]
  rw [intervalIntegral.integral_const] at hiA hiB
  simp only [smul_eq_mul] at hiA hiB
  have hm := mul_le_mul_of_nonneg_right (sub_le_sub_right (min_le_left v seam) u) hF
  linarith only [hiA,hiB,hm]

end CriticalCollapse.Ria279
