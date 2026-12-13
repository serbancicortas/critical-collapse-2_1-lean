module

public import CriticalCollapse.Proofs.MiscBGB.CommonRegionITransfer
public import CriticalCollapse.Proofs.MiscBGB.SourceSplit

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem Ri211 NCData

/-- IIF-R/IIF-GAM actual first-strip Jacobian (II-F-CLOSE sections
2.1 and 5): every first-strip point lies in the actual source domain and
has a positive common-chart radial derivative. Both source cases and
the exact coordinate Jacobian are proved internally. -/
theorem iifBg_firstStrip_radial_positive {n : ℕ} (hn : 4 ≤ n)
    {Lambda : ℝ} (hLambda : Lambda < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hLambda ∧
    ∃ E > 0, E ≤ 1/16 ∧ ∀ eps uIn : ℝ,
      0 < eps → eps ≤ E → uIn ∈ Ico (-U) 0 →
      ∀ u v : ℝ, u ∈ Icc uIn (Elem.uEps eps) →
        vCurveEps (b0c n) Lambda eps u ≤ v →
        v ≤ vCurveEps (b0c n) Lambda eps (Elem.uEps eps) →
        (u,v) ∈ B0.b0D uIn ∧
        0 < partialV (B0.toUV n '' B0.b0D uIn)
          (bgCommonRadius hn hLambda uIn) (u,B0.b0Vchart n v) := by
  obtain ⟨C,_,UI,hUI,hUI1,hUIS,HI⟩ := bgSource_regionI_bounds hn hLambda
  obtain ⟨US,hUS,_,E,hE,hE16,HS⟩ :=
    iifBg_firstStrip_source_split hn (b0Par_c_sq n hn) hLambda
  let U := min UI (min (u9SourceCutoff hn hLambda) US)
  have hU : 0 < U := lt_min hUI (lt_min (u9SourceCutoff_spec hn hLambda).1 hUS)
  have hUI' : U ≤ UI := min_le_left _ _
  have hU9 : U ≤ u9SourceCutoff hn hLambda := (min_le_right _ _).trans (min_le_left _ _)
  have hUS' : U ≤ US := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨U,hU,hUI'.trans hUI1,hUI'.trans hUIS,E,hE,hE16,?_⟩
  intro eps uIn he heE huIn u v hu hvlo hvhi
  have hcut : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hLambda) 0 :=
    ⟨by linarith only [huIn.1,hUI',hUIS],huIn.2⟩
  have hs := HS eps uIn u v he heE (hcut.trans hUS') hu hvlo hvhi
  rcases hs.1 with hpI | hpII
  · have hp := hs.2 hpI
    have hpD := bgSource_regionI_subset hn hLambda uIn hp
    have hsol := (bgSource_solution hn hLambda uIn huS).1 2 le_rfl
    have hc := (bgCommon_regionI_pullback_partials hn hLambda uIn huS
      (hcut.trans hU9) (hsol.2.2.2.1.of_le (by norm_num)) (u,v) hp).2
    have hb := (HI uIn huIn.2 (hcut.trans hUI') (u,v) hp).1
    have hvraw : 0 < partialV
        (regionK (b0c n^2) ((4:ℝ)^(zC (b0c n)-1)*|Lambda|^(1/b0c n^2)) uIn)
        (bgSourceRadius hn hLambda uIn) (u,v) := by linarith only [hb]
    have hnR : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hV := B0.b0Vchart_neg (n := n) hpD.2.2
    refine ⟨hpD,?_⟩
    change 0 < partialV _ _ (B0.toUV n (u,v))
    change partialV (B0.toUV n '' B0.b0D uIn) (bgCommonRadius hn hLambda uIn)
      (B0.toUV n (u,v)) = _ at hc
    rw [hc]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hnR)
      (Real.rpow_pos_of_pos (abs_pos.mpr hV.ne) _)) hvraw
  · have hc : 0 < b0c n^2 := sq_pos_of_pos (b0Par_c_pos n hn)
    have hexp : 1+alphaC (b0c n)/b0c n^2 = b0c n^2+2 := by
      rw [alphaC,mul_div_cancel_left₀ _ hc.ne']; ring
    have hreg : B0.regionII n Lambda uIn = CriticalCollapse.regionII (b0c n) Lambda uIn := by
      simp only [B0.regionII,CriticalCollapse.regionII,b0vC,b0K,b0z,zC,hexp,neg_mul]
    have hp : (u,v) ∈ B0.regionII n Lambda uIn := by rwa [hreg]
    exact ⟨bgSource_regionII_subset hn hLambda uIn huS hp,
      (bgCommon_regionII_W_bound hn hLambda uIn huS
        (B0.toUV n (u,v)) ⟨(u,v),hp,rfl⟩).1⟩

end CriticalCollapse.MiscBGB
