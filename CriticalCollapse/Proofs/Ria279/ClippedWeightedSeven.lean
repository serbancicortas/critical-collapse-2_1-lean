module

public import CriticalCollapse.Proofs.Ria279.ClippedIntegrabilitySeven
public import CriticalCollapse.Proofs.Ria279.ClippedSchwarzSeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory CentreExt Ri211

/-- R63B-3-SRC-CLIPPED, RR-63B-STEPS L153–157: incoming weighted
Schwarz on precisely the truncated incoming segments, then clipped Fubini. -/
theorem r63b3srcClipped_incomingWeighted7 {u v seam F : ℝ}
    (huv : u ≤ v) (hseam : u ≤ seam) (hF : 0 ≤ F)
    {w a : ℝ × ℝ → ℝ} {k : ℝ → ℝ}
    (hw : ContinuousOn w (clippedDelta7 u v seam))
    (ha : ContinuousOn a (clippedDelta7 u v seam))
    (hk : ContinuousOn k (Icc u v)) (hk0 : ∀ t ∈ Icc u v, 0 ≤ k t)
    (hkernel : ∀ t ∈ Icc u v, (∫ s in u..min t seam, (w (s,t))^2) ≤ (k t)^2)
    (hflux : ∀ t ∈ Icc u v, (∫ s in u..min t seam, (a (s,t))^2) ≤ F) :
    (∫ s in u..min v seam, ∫ t in s..v, |w (s,t)| * |a (s,t)|) ≤
      Real.sqrt F*(∫ t in u..v, k t) := by
  have hc : ContinuousOn (fun p => |w p| * |a p|) (clippedDelta7 u v seam) := hw.abs.mul ha.abs
  rw [r63b3srcClipped_swap7 huv hseam hc]
  have hle := intervalIntegral.integral_mono_on huv
    (r63b3srcClipped_integrable7 huv hseam hc).2
    ((hk.mul continuousOn_const).intervalIntegrable_of_Icc (μ := volume) huv) (fun t ht => by
      have hm : MapsTo (fun s => (s,t)) (Icc u (min t seam)) (clippedDelta7 u v seam) :=
        fun s hs => r63b3srcClipped_incoming7 ht hs
      exact riaEs_slice_schwarz (le_min ht.1 hseam) hF (hk0 t ht)
        (hw.comp (by fun_prop) hm) (ha.comp (by fun_prop) hm) (hkernel t ht) (hflux t ht))
  simp only [Pi.mul_apply] at hle
  rw [intervalIntegral.integral_mul_const] at hle
  nlinarith only [hle]

/-- R63B-3-SRC-CLIPPED, RR-63B-STEPS L153–157: outgoing flux is
used only for s up to min(v,seam). The sole extension is the explicit
nonnegative outer kernel, never a field or an energy flux. -/
theorem r63b3srcClipped_outgoingWeighted7 {u v seam F : ℝ}
    (huv : u ≤ v) (hseam : u ≤ seam) (hF : 0 ≤ F)
    {w a : ℝ × ℝ → ℝ} {k : ℝ → ℝ}
    (hw : ContinuousOn w (clippedDelta7 u v seam))
    (ha : ContinuousOn a (clippedDelta7 u v seam))
    (hk : ContinuousOn k (Icc u v)) (hk0 : ∀ t ∈ Icc u v, 0 ≤ k t)
    (hkernel : ∀ s ∈ Icc u (min v seam), (∫ t in s..v, (w (s,t))^2) ≤ (k s)^2)
    (hflux : ∀ s ∈ Icc u (min v seam), (∫ t in s..v, (a (s,t))^2) ≤ F) :
    (∫ s in u..min v seam, ∫ t in s..v, |w (s,t)| * |a (s,t)|) ≤
      Real.sqrt F*(∫ t in u..v, k t) := by
  have hc : ContinuousOn (fun p => |w p| * |a p|) (clippedDelta7 u v seam) := hw.abs.mul ha.abs
  have huc : u ≤ min v seam := le_min huv hseam
  have hsub : Icc u (min v seam) ⊆ Icc u v := Icc_subset_Icc_right (min_le_left _ _)
  have hle := intervalIntegral.integral_mono_on huc
    (r63b3srcClipped_integrable7 huv hseam hc).1
    (((hk.mono hsub).mul continuousOn_const).intervalIntegrable_of_Icc (μ := volume) huc)
    (fun s hs => by
      have hp : (s,s) ∈ clippedDelta7 u v seam :=
        ⟨hs.1,le_min le_rfl (hs.2.trans (min_le_right _ _)),hs.2.trans (min_le_left _ _)⟩
      exact r63b3srcClipped_outgoingSchwarz7 hp hF (hk0 s (hsub hs)) ha hw
        (hkernel s hs) (hflux s hs))
  simp only [Pi.mul_apply] at hle
  rw [intervalIntegral.integral_mul_const] at hle
  have he := r63b3srcClipped_majorant_extension7 huv hseam
    (hk.intervalIntegrable_of_Icc (μ := volume) huv) hk0
  nlinarith only [hle,mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg F)]

end CriticalCollapse.Ria279
