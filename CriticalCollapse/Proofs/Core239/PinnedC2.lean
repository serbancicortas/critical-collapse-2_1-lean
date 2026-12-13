module

public import CriticalCollapse.Proofs.Core239.PinnedGain

@[expose] public section
namespace CriticalCollapse.Core239
open Set YClass

/-- Graph node CTX-VC, C² invariance from pinning
: the top Holder estimate and the old C²
bound control all three jets on the new interval. There is no global
regularity premise and no top-order datum in the old-width threshold. -/
theorem ctxVc_pinnedC2 {β η δ ε K R : ℝ} {F G : ℝ → ℝ}
    (hη : 0 < η) (hηδ : η ≤ δ) (hδε : δ ≤ η + ε) (hβ : 0 ≤ β)
    (hK : 1 ≤ K) (hmove : ε * (K + 1) ≤ 1 / 8)
    (hF : ContDiffOn ℝ 2 F (Icc 0 η)) (hFK : ckNorm 2 η F ≤ K)
    (hG : MemC2Holder β δ G) (hpin : EqOn G F (Icc 0 η))
    (hGR : holderSemi β δ (iteratedDerivWithin 2 G (Icc 0 δ)) ≤ R)
    (hRε : R * ε ^ β ≤ 1 / 2) : ckNorm 2 δ G ≤ K + 1 := by
  have hδ := hη.trans_le hηδ
  have hε : 0 ≤ ε := by linarith
  have hR0 : 0 ≤ R := Inv216.norm_two_nonneg_holder.trans hGR
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hjet := fun j hj => ctxVc_pinnedJets hη hηδ hG.1 hpin (j := j) hj
  have hold : ∀ j, j ≤ 2 → ∀ x, x ∈ Icc 0 η →
      |iteratedDerivWithin j G (Icc 0 δ) x| ≤ K := by
    intro j hj x hx
    rw [hjet j hj hx]
    exact (abs_le_ckNorm hF hj hx).trans hFK
  have h2 : ∀ x ∈ Icc 0 δ, |iteratedDerivWithin 2 G (Icc 0 δ) x| ≤ K + 1 / 2 := by
    intro x hx
    by_cases hxη : x ≤ η
    · exact (hold 2 le_rfl x ⟨hx.1, hxη⟩).trans (by linarith)
    have hηx : η < x := lt_of_not_ge hxη
    have ht : |x - η| ≤ ε := by rw [abs_of_pos (sub_pos.mpr hηx)]; linarith [hx.2]
    have hq := le_csSup hG.2 ⟨x, hx, η, ⟨hη.le, hηδ⟩, hηx.ne', rfl⟩
    have hq' := (div_le_iff₀ (Real.rpow_pos_of_pos
      (abs_pos.mpr (sub_ne_zero.mpr hηx.ne')) β)).mp (hq.trans hGR)
    have hdiff : |iteratedDerivWithin 2 G (Icc 0 δ) x - iteratedDerivWithin 2 G (Icc 0 δ) η| ≤ 1 / 2 :=
      hq'.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ht hβ) hR0).trans hRε)
    have hb := hold 2 le_rfl η ⟨hη.le, le_rfl⟩
    have ha := abs_sub_le (iteratedDerivWithin 2 G (Icc 0 δ) x)
      (iteratedDerivWithin 2 G (Icc 0 δ) η) 0
    simp only [sub_zero] at ha
    linarith
  have hd1 := hG.1.derivWithin (uniqueDiffOn_Icc hδ) (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)
  have h1 : ∀ x ∈ Icc 0 δ, |derivWithin G (Icc 0 δ) x| ≤ K + 1 := by
    intro x hx
    by_cases hxη : x ≤ η
    · have hb := hold 1 (by omega) x ⟨hx.1, hxη⟩
      simp only [iteratedDerivWithin_one] at hb
      linarith
    have hηx : η ≤ x := le_of_not_ge hxη
    have hseg : Icc η x ⊆ Icc (0 : ℝ) δ :=
      fun z hz => ⟨hη.le.trans hz.1, hz.2.trans hx.2⟩
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := K + 1 / 2)
      (fun z hz => (hd1.differentiableOn one_ne_zero z (hseg hz)).hasDerivWithinAt.mono hseg)
      (fun z hz => by simpa [iteratedDerivWithin_succ] using (h2 z (hseg hz)))
      (convex_Icc η x) (left_mem_Icc.mpr hηx) (right_mem_Icc.mpr hηx)
    have hm' : |derivWithin G (Icc 0 δ) x - derivWithin G (Icc 0 δ) η| ≤
        (K + 1 / 2) * ε := by
      have he : |x - η| ≤ ε := by rw [abs_of_nonneg (sub_nonneg.mpr hηx)]; linarith [hx.2]
      have hreal : |derivWithin G (Icc 0 δ) x - derivWithin G (Icc 0 δ) η| ≤
          (K + 1 / 2) * |x - η| := by simpa only [Real.norm_eq_abs] using hm
      exact hreal.trans (mul_le_mul_of_nonneg_left he (by linarith))
    have hb := hold 1 (by omega) η ⟨hη.le, le_rfl⟩
    simp only [iteratedDerivWithin_one] at hb
    have ha := abs_sub_le (derivWithin G (Icc 0 δ) x) (derivWithin G (Icc 0 δ) η) 0
    simp only [sub_zero] at ha
    nlinarith
  have h0 : ∀ x ∈ Icc 0 δ, |G x| ≤ K + 1 := by
    intro x hx
    by_cases hxη : x ≤ η
    · have hb := hold 0 (by omega) x ⟨hx.1, hxη⟩
      simp only [iteratedDerivWithin_zero] at hb
      linarith
    have hηx : η ≤ x := le_of_not_ge hxη
    have hseg : Icc η x ⊆ Icc (0 : ℝ) δ :=
      fun z hz => ⟨hη.le.trans hz.1, hz.2.trans hx.2⟩
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := K + 1)
      (fun z hz => (hG.1.differentiableOn two_ne_zero z (hseg hz)).hasDerivWithinAt.mono hseg)
      (fun z hz => by simpa only [Real.norm_eq_abs] using (h1 z (hseg hz)))
      (convex_Icc η x) (left_mem_Icc.mpr hηx) (right_mem_Icc.mpr hηx)
    have hm' : |G x - G η| ≤ (K + 1) * ε := by
      have he : |x - η| ≤ ε := by rw [abs_of_nonneg (sub_nonneg.mpr hηx)]; linarith [hx.2]
      have hreal : |G x - G η| ≤ (K + 1) * |x - η| := by simpa only [Real.norm_eq_abs] using hm
      exact hreal.trans (mul_le_mul_of_nonneg_left he (by linarith))
    have hb := hold 0 (by omega) η ⟨hη.le, le_rfl⟩
    simp only [iteratedDerivWithin_zero] at hb
    have ha := abs_sub_le (G x) (G η) 0
    simp only [sub_zero] at ha
    nlinarith
  apply ckNorm_le (by linarith : 0 ≤ K + 1)
  intro j hj x hx
  interval_cases j
  · simpa only [iteratedDerivWithin_zero] using h0 x hx
  · simpa only [iteratedDerivWithin_one] using h1 x hx
  · exact (h2 x hx).trans (by linarith)

end CriticalCollapse.Core239
