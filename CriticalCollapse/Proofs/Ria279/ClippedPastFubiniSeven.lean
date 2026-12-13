module

public import CriticalCollapse.Proofs.Ria279.ClippedGeometrySeven
public import CriticalCollapse.Proofs.Gt18p.PastIntegration

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory Gt18p

/-- Graph node R63B-3-SRC-CLIPPED (RR-63B-STEPS L153–157):
Fubini on the clipped past region uses continuity only on that region.
The source function need not be continuous on the discarded part of the
full triangle. The proof integrates its exact measurable indicator. -/
theorem r63b3srcClipped_pastSwap7 {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (pastTriangle u v)) :
    (∫ x in 0..u, ∫ y in x..v, f (x, y)) =
      ∫ y in 0..v, ∫ x in 0..min u y, f (x, y) := by
  let H : Set (ℝ × ℝ) := {p | p.1 < p.2}
  let Q := Icc (0 : ℝ) u ×ˢ Icc (0 : ℝ) v
  let P := pastTriangle u v
  have hH : MeasurableSet H := (isOpen_lt continuous_fst continuous_snd).measurableSet
  have hP : IsClosed P :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_fst continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)))
  have hPQ : P ⊆ Q := by
    intro p hp
    exact ⟨⟨hp.1, hp.2.1⟩, ⟨hp.1.trans hp.2.2.1, hp.2.2.2⟩⟩
  have hPc : IsCompact P := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hP hPQ
  have hInt : IntegrableOn f P := hf.integrableOn_compact hPc
  let G := H.indicator f
  have hG : IntegrableOn G Q := by
    apply (integrableOn_indicator_iff hH).2
    apply hInt.mono_set
    intro p hp
    exact ⟨hp.2.1.1, hp.2.1.2, hp.1.le, hp.2.2.2⟩
  have hG' : IntegrableOn (Function.uncurry (fun x y => G (x, y)))
      (uIoc 0 u ×ˢ uIoc 0 v) := by
    rw [uIoc_of_le hu, uIoc_of_le (hu.trans huv)]
    exact hG.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap := intervalIntegral_intervalIntegral_swap hG'
  have hleft : (∫ x in 0..u, ∫ y in 0..v, G (x, y)) =
      ∫ x in 0..u, ∫ y in x..v, f (x, y) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hu] at hx
    change (∫ y in 0..v, G (x, y)) = ∫ y in x..v, f (x, y)
    have he : (fun y => G (x, y)) = (Ioi x).indicator (fun y => f (x, y)) := by
      funext y
      simp [G, H, indicator_apply]
    rw [he, intervalIntegral.integral_of_le (hu.trans huv), integral_indicator measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi]
    have hs : Ioi x ∩ Ioc 0 v = Ioc x v := by
      ext y
      simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      constructor
      · exact fun h => ⟨h.1, h.2.2⟩
      · exact fun h => ⟨h.1, lt_of_le_of_lt hx.1 h.1, h.2⟩
    rw [hs, intervalIntegral.integral_of_le (hx.2.trans huv)]
  have hright : (∫ y in 0..v, ∫ x in 0..u, G (x, y)) =
      ∫ y in 0..v, ∫ x in 0..min u y, f (x, y) := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (hu.trans huv)] at hy
    change (∫ x in 0..u, G (x, y)) = ∫ x in 0..min u y, f (x, y)
    by_cases hyu : y ≤ u
    · rw [min_eq_right hyu]
      have he : (∫ x in 0..u, G (x, y)) =
          ∫ x in 0..u, ({x : ℝ | x ≤ y}).indicator (fun x => f (x, y)) x := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [volume.ae_ne y] with x hxy
        intro _
        simp only [G, H, indicator_apply, mem_ofPred_eq]
        simp [lt_iff_le_and_ne, hxy]
      rw [he, intervalIntegral.integral_indicator ⟨hy.1, hyu⟩]
    · rw [min_eq_left (le_of_not_ge hyu)]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hu] at hx
      simp [G, H, lt_of_le_of_lt hx.2 (lt_of_not_ge hyu)]
  rw [hleft, hright] at hswap
  exact hswap


end CriticalCollapse.Ria279
