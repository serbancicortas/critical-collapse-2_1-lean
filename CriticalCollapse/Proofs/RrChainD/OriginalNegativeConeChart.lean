module

public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set B0 BnChainA DoubleNull GammaCe

/-- Definition 6.1 and GT-32. The original negative cone chart is the
composition of the physical power map with the common cone coordinate.
The singular power-map endpoint is excluded from this chart. -/
theorem strip2G_originalNegativeConeChart {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : t < 0) {H F : ℝ → ℝ}
    (hHL : H (b0VGamma n t) = t)
    (hH : IsIncrDiffeoOn 4 H F (Icc (b0VGamma n t) 0) (Icc t (H 0))) :
    let K := H ∘ b0Vchart n
    let Ki := inverseOutgoingChart n ∘ F
    IsIncrDiffeoOn 4 K Ki (Ico t 0) (Ico t (H 0)) := by
  intro K Ki
  let L := b0VGamma n t
  have hPowMap : MapsTo (b0Vchart n) (Ico t 0) (Ico L 0) := by
    intro x hx
    exact ⟨(b0Vchart_le_iff hn ht hx.2).2 hx.1,b0Vchart_neg hx.2⟩
  have hInvPow (x : ℝ) (hx : x < 0) :
      b0Vchart n (inverseOutgoingChart n x) = x := by
    rw [inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn hx]
  have hPowInvMap : MapsTo (inverseOutgoingChart n) (Ico L 0) (Ico t 0) := by
    intro x hx
    have hq : inverseOutgoingChart n x < 0 := by
      rw [inverseOutgoingChart_eq_b0vOfV]
      exact b0vOfV_neg hx.2
    refine ⟨(b0Vchart_le_iff hn ht hq).1 ?_,hq⟩
    rw [hInvPow x hx.2]
    exact hx.1
  have hL : L < 0 := b0Vchart_neg ht
  have hMono := hH.strictMonoOn
  have hHMap : MapsTo H (Ico L 0) (Ico t (H 0)) := by
    intro x hx
    exact ⟨hHL ▸ hMono.monotoneOn ⟨le_rfl,hL.le⟩ (Ico_subset_Icc_self hx) hx.1,hMono (Ico_subset_Icc_self hx) ⟨hL.le,le_rfl⟩ hx.2⟩
  have hFMap : MapsTo F (Ico t (H 0)) (Ico L 0) := by
    intro y hy
    have hy' := Ico_subset_Icc_self hy
    have hF := hH.mapsTo_inv hy'
    refine ⟨hF.1,lt_of_le_of_ne hF.2 ?_⟩
    intro heq
    exact hy.2.ne ((hH.rightInvOn hy').symm.trans (congrArg H heq))
  have hPowSmooth : ContDiffOn ℝ 4 (b0Vchart n) (Ico t 0) :=
    ((bnc01_power_chart hn).1.of_le (by simp)).mono fun _ hx => hx.2
  have hInvSmooth : ContDiff ℝ 4 (inverseOutgoingChart n) := by
    unfold inverseOutgoingChart
    fun_prop
  refine ⟨inferInstance,inferInstance,?_,hHMap.comp hPowMap,hPowInvMap.comp hFMap,
    ?_,?_,hH.contDiffOn.comp hPowSmooth (fun x hx => Ico_subset_Icc_self (hPowMap hx)),
    hInvSmooth.contDiffOn.comp (hH.contDiffOn_inv.mono Ico_subset_Icc_self) (mapsTo_univ _ _),?_⟩
  · exact ⟨t,⟨le_rfl,ht⟩,t/2,⟨by linarith,by linarith⟩,by linarith⟩
  · intro x hx
    change inverseOutgoingChart n (F (H (b0Vchart n x))) = x
    rw [hH.leftInvOn (Ico_subset_Icc_self (hPowMap hx)),bnc01_power_inverse hn hx.2]
  · intro y hy
    change H (b0Vchart n (inverseOutgoingChart n (F y))) = y
    rw [hInvPow _ (hFMap hy).2,hH.rightInvOn (Ico_subset_Icc_self hy)]
  · intro x hx y hy hxy
    exact hMono (Ico_subset_Icc_self (hPowMap hx)) (Ico_subset_Icc_self (hPowMap hy))
      ((b0Vchart_lt_iff hn hx.2 hy.2).2 hxy)

end CriticalCollapse.RrChainD
