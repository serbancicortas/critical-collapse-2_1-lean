module

public import CriticalCollapse.Proofs.Ria279.ClippedFubiniSeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory CentreExt

/-- R63B-3-SRC-CLIPPED, RR-63B-STEPS L153–157: both iterated
integrals are integrable using continuity only on the clipped source region. -/
theorem r63b3srcClipped_integrable7 {u v seam : ℝ} (huv : u ≤ v) (hseam : u ≤ seam)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (clippedDelta7 u v seam)) :
    IntervalIntegrable (fun s => ∫ t in s..v, f (s,t)) volume u (min v seam) ∧
    IntervalIntegrable (fun t => ∫ s in u..min t seam, f (s,t)) volume u v := by
  let c := min v seam
  have huc : u ≤ c := le_min huv hseam
  have hcv : c ≤ v := min_le_left _ _
  let H : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let P := clippedDelta7 u v seam
  let G := H.indicator f
  have hH : MeasurableSet H := (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hP : IsClosed P :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst (continuous_snd.min continuous_const)).inter
        (isClosed_le continuous_snd continuous_const))
  have hPQ : P ⊆ Icc u c ×ˢ Icc u v := by
    intro p hp
    exact ⟨⟨hp.1,le_min ((le_min_iff.mp hp.2.1).1.trans hp.2.2)
      (le_min_iff.mp hp.2.1).2⟩,⟨hp.1.trans (le_min_iff.mp hp.2.1).1,hp.2.2⟩⟩
  have hPc : IsCompact P := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hP hPQ
  have hInt : IntegrableOn f P := hf.integrableOn_compact hPc
  have hG : IntegrableOn G (Ioc u c ×ˢ Ioc u v) := by
    apply (integrableOn_indicator_iff hH).2
    apply hInt.mono_set
    intro p hp
    exact ⟨hp.2.1.1.le,le_min hp.1.le (hp.2.1.2.trans (min_le_right _ _)),hp.2.2.2⟩
  have hGprod : Integrable G ((volume.restrict (Ioc u c)).prod (volume.restrict (Ioc u v))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hG
  have hleft : IntervalIntegrable (fun s => ∫ t in u..v, G (s,t)) volume u c := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le huc).2
    change Integrable (fun s => ∫ t in u..v, G (s,t)) (volume.restrict (Ioc u c))
    simpa only [intervalIntegral.integral_of_le huv] using hGprod.integral_prod_left
  have hright : IntervalIntegrable (fun t => ∫ s in u..c, G (s,t)) volume u v := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).2
    change Integrable (fun t => ∫ s in u..c, G (s,t)) (volume.restrict (Ioc u v))
    simpa only [intervalIntegral.integral_of_le huc] using hGprod.integral_prod_right
  constructor
  · apply hleft.congr
    intro s hs
    rw [uIoc_of_le huc] at hs
    change (∫ t in u..v, G (s,t)) = ∫ t in s..v, f (s,t)
    have he : (fun t => G (s,t)) = (Ioi s).indicator (fun t => f (s,t)) := by
      funext t
      simp [G,H,indicator_apply]
    rw [he,intervalIntegral.integral_of_le huv,integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi]
    have hslice : Ioi s ∩ Ioc u v = Ioc s v := by
      ext t
      simp only [mem_inter_iff,mem_Ioi,mem_Ioc]
      constructor
      · exact fun h => ⟨h.1,h.2.2⟩
      · exact fun h => ⟨h.1,lt_of_le_of_lt hs.1.le h.1,h.2⟩
    rw [hslice,intervalIntegral.integral_of_le (hs.2.trans hcv)]
  · apply hright.congr
    intro t ht
    rw [uIoc_of_le huv] at ht
    change (∫ s in u..c, G (s,t)) = ∫ s in u..min t seam, f (s,t)
    have hmin : min c t = min t seam := by
      apply le_antisymm
      · exact le_min (min_le_right _ _) ((min_le_left _ _).trans (min_le_right _ _))
      · exact le_min (le_min ((min_le_left _ _).trans ht.2) (min_le_right _ _)) (min_le_left _ _)
    rw [← hmin]
    by_cases htc : t ≤ c
    · rw [min_eq_right htc]
      have he : (∫ s in u..c, G (s,t)) =
          ∫ s in u..c, ({s : ℝ | s ≤ t}).indicator (fun s => f (s,t)) s := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [volume.ae_ne t] with s hst
        intro _
        simp only [G,H,indicator_apply,mem_ofPred_eq]
        simp [lt_iff_le_and_ne,hst]
      rw [he,intervalIntegral.integral_indicator ⟨ht.1.le,htc⟩]
    · rw [min_eq_left (le_of_not_ge htc)]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le huc] at hs
      simp [G,H,lt_of_le_of_lt hs.2 (lt_of_not_ge htc)]

end CriticalCollapse.Ria279
