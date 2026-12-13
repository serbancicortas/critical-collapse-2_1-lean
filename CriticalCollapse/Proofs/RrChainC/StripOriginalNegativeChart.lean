module

public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set B0 BnChainA DoubleNull GammaCe

/-- STRIP2-B (Definition 6.1, GT-CONT §2.9). The original negative
coordinate is a diffeomorphism to the negative portion of the common
chart. The power-chart endpoint at zero is excluded on this side. -/
theorem strip2B_originalNegativeChart {n : ℕ} (hn : 1 ≤ n)
    {uIn vStar : ℝ} (hu : uIn < vStar) (hv : vStar < 0) :
    let H := bnc01CommonCoordinate n vStar
    let K := H ∘ b0Vchart n
    let Ki := inverseOutgoingChart n ∘ Function.invFunOn H (Icc (b0VGamma n uIn) 0)
    IsIncrDiffeoOn 4 K Ki (Ico uIn 0) (Ico uIn (H 0)) := by
  intro H K Ki
  have hu0 := hu.trans hv
  let L := b0VGamma n uIn
  let F := Function.invFunOn H (Icc L 0)
  have hL : L < 0 := b0Vchart_neg hu0
  have hHL : H L = uIn := bnc01_common_centre hn hv hu.le
  have hH : IsIncrDiffeoOn 4 H F (Icc L 0) (Icc uIn (H 0)) := by
    rw [← hHL]
    exact (bnc01_common_compact_charts hn hv hL).1
  have hPowMap : MapsTo (b0Vchart n) (Ico uIn 0) (Ico L 0) := by
    intro x hx
    exact ⟨(b0Vchart_le_iff hn hu0 hx.2).2 hx.1,b0Vchart_neg hx.2⟩
  have hInvPow (x : ℝ) (hx : x < 0) :
      b0Vchart n (inverseOutgoingChart n x) = x := by
    rw [inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn hx]
  have hPowInvMap : MapsTo (inverseOutgoingChart n) (Ico L 0) (Ico uIn 0) := by
    intro x hx
    have hq : inverseOutgoingChart n x < 0 := by
      rw [inverseOutgoingChart_eq_b0vOfV]
      exact b0vOfV_neg hx.2
    refine ⟨(b0Vchart_le_iff hn hu0 hq).1 ?_,hq⟩
    rw [hInvPow x hx.2]
    exact hx.1
  have hMono := (bnc01_common_smooth hn hv).2.1
  have hHMap : MapsTo H (Ico L 0) (Ico uIn (H 0)) := by
    intro x hx
    exact ⟨hHL ▸ hMono.monotone hx.1,hMono hx.2⟩
  have hFMap : MapsTo F (Ico uIn (H 0)) (Ico L 0) := by
    intro y hy
    have hy' := Ico_subset_Icc_self hy
    obtain ⟨hLow,hTop⟩ := hH.mapsTo_inv hy'
    exact ⟨hLow,(hMono.lt_iff_lt).1 ((hH.rightInvOn hy').trans_lt hy.2)⟩
  have hPowSmooth : ContDiffOn ℝ 4 (b0Vchart n) (Ico uIn 0) :=
    ((bnc01_power_chart hn).1.of_le (by simp)).mono fun _ hx => hx.2
  have hInvSmooth : ContDiff ℝ 4 (inverseOutgoingChart n) := by
    unfold inverseOutgoingChart
    fun_prop
  refine ⟨inferInstance,inferInstance,?_,hHMap.comp hPowMap,hPowInvMap.comp hFMap,
    ?_,?_,hH.contDiffOn.comp hPowSmooth (fun x hx => Ico_subset_Icc_self (hPowMap hx)),
    hInvSmooth.contDiffOn.comp (hH.contDiffOn_inv.mono Ico_subset_Icc_self) (mapsTo_univ _ _),?_⟩
  · exact ⟨uIn,⟨le_rfl,hu0⟩,uIn/2,⟨by linarith,by linarith⟩,by linarith⟩
  · intro x hx
    change inverseOutgoingChart n (F (H (b0Vchart n x))) = x
    rw [hH.leftInvOn (Ico_subset_Icc_self (hPowMap hx)),bnc01_power_inverse hn hx.2]
  · intro y hy
    change H (b0Vchart n (inverseOutgoingChart n (F y))) = y
    rw [hInvPow _ (hFMap hy).2,hH.rightInvOn (Ico_subset_Icc_self hy)]
  · intro x hx y hy hxy
    exact hMono ((b0Vchart_lt_iff hn hx.2 hy.2).2 hxy)

end CriticalCollapse.RrChainC
