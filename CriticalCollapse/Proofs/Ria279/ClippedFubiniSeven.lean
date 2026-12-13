module

public import CriticalCollapse.Proofs.Ria279.ClippedPastFubiniSeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory CentreExt Gt18p

/-- Graph node R63B-3-SRC-CLIPPED (RR-63B-STEPS L153–157):
the two exact sliced descriptions of Delta have the same bulk integral.
Continuity is required only on Delta, including its source edges. -/
theorem r63b3srcClipped_swap7 {u v seam : ℝ} (huv : u ≤ v) (hseam : u ≤ seam)
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (clippedDelta7 u v seam)) :
    (∫ s in u..min v seam, ∫ t in s..v, f (s,t)) =
      ∫ t in u..v, ∫ s in u..min t seam, f (s,t) := by
  let c := min v seam
  let g : ℝ × ℝ → ℝ := fun p => f (p.1+u,p.2+u)
  have huc : u ≤ c := le_min huv hseam
  have hcv : c ≤ v := min_le_left _ _
  have hg : ContinuousOn g (pastTriangle (c-u) (v-u)) := by
    apply hf.comp (by fun_prop)
    intro p hp
    have hpC : p.1+u ≤ c := by linarith only [hp.2.1]
    exact ⟨by linarith only [hp.1],le_min (by linarith only [hp.2.2.1])
      (hpC.trans (min_le_right _ _)),by linarith only [hp.2.2.2]⟩
  have hi := r63b3srcClipped_pastSwap7 (sub_nonneg.mpr huc) (sub_le_sub_right hcv u) hg
  have hleft : (∫ s in 0..(c-u), ∫ t in s..(v-u), g (s,t)) =
      ∫ s in u..c, ∫ t in s..v, f (s,t) := by
    calc
      _ = ∫ s in 0..(c-u), ∫ t in (s+u)..v, f (s+u,t) := by
        apply intervalIntegral.integral_congr
        intro s hs
        dsimp only [g]
        simpa only [sub_add_cancel] using
          (intervalIntegral.integral_comp_add_right (fun t => f (s+u,t)) u (a := s) (b := v-u))
      _ = _ := by
        simpa only [zero_add,sub_add_cancel] using
          (intervalIntegral.integral_comp_add_right (fun s => ∫ t in s..v, f (s,t)) u (a := 0) (b := c-u))
  have hright : (∫ t in 0..(v-u), ∫ s in 0..min (c-u) t, g (s,t)) =
      ∫ t in u..v, ∫ s in u..min t seam, f (s,t) := by
    calc
      _ = ∫ t in 0..(v-u), ∫ s in u..min (t+u) seam, f (s,t+u) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (sub_nonneg.mpr huv)] at ht
        dsimp only [g]
        have hmin : min (c-u) t+u = min c (t+u) := by
          by_cases hc : c-u ≤ t
          · rw [min_eq_left hc,min_eq_left (by linarith only [hc] : c ≤ t+u)]
            ring
          · have hh : t ≤ c-u := (le_of_not_ge hc)
            rw [min_eq_right hh,min_eq_right (by linarith only [hh] : t+u ≤ c)]
        have hmin' : min c (t+u) = min (t+u) seam := by
          have htv : t+u ≤ v := by linarith only [ht.2]
          apply le_antisymm
          · exact le_min (min_le_right _ _) ((min_le_left _ _).trans (min_le_right _ _))
          · exact le_min (le_min ((min_le_left _ _).trans htv) (min_le_right _ _)) (min_le_left _ _)
        simpa only [zero_add,hmin,hmin'] using
          (intervalIntegral.integral_comp_add_right (fun s => f (s,t+u)) u (a := 0) (b := min (c-u) t))
      _ = _ := by
        simpa only [zero_add,sub_add_cancel] using
          (intervalIntegral.integral_comp_add_right (fun t => ∫ s in u..min t seam, f (s,t)) u (a := 0) (b := v-u))
  exact hleft.symm.trans (hi.trans hright)

end CriticalCollapse.Ria279
