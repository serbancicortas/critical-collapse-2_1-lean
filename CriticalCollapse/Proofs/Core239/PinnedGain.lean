module

public import CriticalCollapse.Proofs.Core239.LowNorm

@[expose] public section
namespace CriticalCollapse.Core239
open Set YClass GAb1

/-- Graph node CTX-VC: pinning on a
nondegenerate old interval pins every within-domain jet through order two,
including the junction endpoint. -/
theorem ctxVc_pinnedJets {η δ : ℝ} (hη : 0 < η) (hηδ : η ≤ δ)
    {F G : ℝ → ℝ} (hG : ContDiffOn ℝ 2 G (Icc 0 δ))
    (hpin : EqOn G F (Icc 0 η)) {j : ℕ} (hj : j ≤ 2) :
    EqOn (iteratedDerivWithin j G (Icc 0 δ))
      (iteratedDerivWithin j F (Icc 0 η)) (Icc 0 η) := by
  intro x hx
  rw [← iteratedDerivWithin_Icc_restrict hη hηδ hG hj hx]
  exact iteratedDerivWithin_congr hpin hx

/-- Graph node CTX-VC, contraction step:
the low norm of a C² function on the source interval has a finite
first-derivative Holder seminorm. -/
theorem derivativeHolder_finite {β δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hβ1 : β ≤ 1) {G : ℝ → ℝ} (hG : ContDiffOn ℝ 2 G (Icc 0 δ)) :
    BddAbove (holderSet β δ (derivWithin G (Icc 0 δ))) := by
  refine ⟨ckNorm 2 δ G, ?_⟩
  rintro q ⟨x, hx, y, hy, hxy, rfl⟩
  have hp : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hp β)]
  have hd := hG.derivWithin (uniqueDiffOn_Icc hδ) (show (1 : WithTop ℕ∞) + 1 ≤ 2 by norm_num)
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := ckNorm 2 δ G)
    (fun z hz => (hd.differentiableOn one_ne_zero z hz).hasDerivWithinAt)
    (fun z hz => by simpa [iteratedDerivWithin_succ] using abs_le_ckNorm hG (j := 2) le_rfl hz)
    (convex_Icc (0 : ℝ) δ) hy hx
  have ht : |x - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hpβ : |x - y| ≤ |x - y| ^ β := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hp ht hβ1
  have hm' : |derivWithin G (Icc 0 δ) x - derivWithin G (Icc 0 δ) y| ≤
      ckNorm 2 δ G * |x - y| := by simpa only [Real.norm_eq_abs] using hm
  exact hm'.trans (mul_le_mul_of_nonneg_left hpβ ckNorm_nonneg)

/-- Graph node CTX-VC, contraction step:
a difference pinned to zero on the old interval gains exactly ε^β
in its derivative supremum. This is the datum-dependent smallness;
the estimate has no dependence on the top-order radius of the ball. -/
theorem ctxVc_derivativeGain {β η δ ε : ℝ} (hη : 0 < η) (hηδ : η ≤ δ)
    (hδε : δ ≤ η + ε) (hδ1 : δ ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    {G : ℝ → ℝ} (hG : ContDiffOn ℝ 2 G (Icc 0 δ))
    (hpin : EqOn G (fun _ => 0) (Icc 0 η)) :
    GtMisc.traceDerivativeSize 0 δ G ≤
      ε ^ β * sourceC1HolderNorm β δ G := by
  have hδ : 0 < δ := hη.trans_le hηδ
  have hε : 0 ≤ ε := by linarith
  have hb := derivativeHolder_finite hδ hδ1 hβ1 hG
  have hzero : ∀ x ∈ Icc 0 η, derivWithin G (Icc 0 δ) x = 0 := by
    intro x hx
    have hh := ctxVc_pinnedJets hη hηδ hG hpin (j := 1) (by omega) hx
    simpa [iteratedDerivWithin_one] using hh
  have hH0 : 0 ≤ holderSemi β δ (derivWithin G (Icc 0 δ)) := Inv216.norm_two_nonneg_holder
  have hHN : holderSemi β δ (derivWithin G (Icc 0 δ)) ≤ sourceC1HolderNorm β δ G := by
    unfold sourceC1HolderNorm sourceC1Norm
    linarith [supNorm_nonneg (ℓ := δ) (F := G),
      supNorm_nonneg (ℓ := δ) (F := derivWithin G (Icc 0 δ))]
  have hn : 0 ≤ ε ^ β * sourceC1HolderNorm β δ G :=
    mul_nonneg (Real.rpow_nonneg hε β) Ctr220.sourceC1HolderNorm_nonneg
  have hbound : ∀ x ∈ Icc 0 δ, |derivWithin G (Icc 0 δ) x| ≤
      ε ^ β * sourceC1HolderNorm β δ G := by
    intro x hx
    by_cases hxη : x ≤ η
    · rw [hzero x ⟨hx.1, hxη⟩, abs_zero]
      exact hn
    have hηx : η < x := lt_of_not_ge hxη
    have hp : 0 < |x - η| := abs_pos.mpr (sub_ne_zero.mpr hηx.ne')
    have hq := le_csSup hb ⟨x, hx, η, ⟨hη.le, hηδ⟩, hηx.ne', rfl⟩
    have hq' := (div_le_iff₀ (Real.rpow_pos_of_pos hp β)).mp hq
    have ht : |x - η| ≤ ε := by rw [abs_of_pos (sub_pos.mpr hηx)]; linarith [hx.2]
    have hr := Real.rpow_le_rpow (abs_nonneg (x - η)) ht hβ
    rw [hzero η ⟨hη.le, le_rfl⟩, sub_zero] at hq'
    calc |derivWithin G (Icc 0 δ) x| ≤ _ := hq'
      _ ≤ holderSemi β δ (derivWithin G (Icc 0 δ)) * ε ^ β := mul_le_mul_of_nonneg_left hr hH0
      _ ≤ sourceC1HolderNorm β δ G * ε ^ β := mul_le_mul_of_nonneg_right hHN (Real.rpow_nonneg hε β)
      _ = _ := by ring
  unfold GtMisc.traceDerivativeSize
  simp only [zero_add]
  apply max_le hn
  apply Real.sSup_le _ hn
  rintro q ⟨x, hx, rfl⟩
  exact hbound x hx

end CriticalCollapse.Core239
