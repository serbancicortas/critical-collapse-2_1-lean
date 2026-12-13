module

public import CriticalCollapse.Proofs.MiscBGB.FamiliesRestrict
public import CriticalCollapse.Proofs.MiscBGB.ActualBackgroundSlopes
public import CriticalCollapse.Proofs.MiscBGB.CommonRegionITransfer

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set B0 Elem Ri211

/-- S2-K20 common-chart radial denominator (BDFAM-CLOSE section 2.6):
the actual glued background has a positive outgoing radial derivative
on its complete negative chart. U9 controls the part through the matching
curve and the Region II lower estimate controls the rest. -/
theorem bgCommon_radial_positive {n : ℕ} (hn : 4 ≤ n) {Lambda : ℝ}
    (hLambda : Lambda < 0) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hLambda ∧ ∀ uIn ∈ Ico (-U) 0,
      let D := B0.toUV n '' B0.b0D uIn
      ∀ p ∈ D, 0 < partialV D (bgCommonRadius hn hLambda uIn) p := by
  obtain ⟨C,_,UI,hUI,hUI1,hUIS,HI⟩ := bgSource_regionI_bounds hn hLambda
  let U := min UI (u9SourceCutoff hn hLambda)
  have hU : 0 < U := lt_min hUI (u9SourceCutoff_spec hn hLambda).1
  have hUU : U ≤ UI := min_le_left _ _
  refine ⟨U,hU,hUU.trans hUI1,hUU.trans hUIS,?_⟩
  intro uIn huIn D p hp
  obtain ⟨q,hq,rfl⟩ := hp
  have huCut : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith only [huIn.1]
  have huS : uIn ∈ Ico (-bgSourceCutoff hn hLambda) 0 :=
    ⟨by linarith only [huIn.1,hUU.trans hUIS],huIn.2⟩
  have hq0 := hq.2.1.trans_lt hq.2.2
  rcases le_total q.2 (b0vC n Lambda q.1) with hv | hv
  · have hqI : q ∈ B0.regionI n Lambda uIn := ⟨hq.1,hq0,hq.2.1,hv⟩
    have hc : 0 < b0c n ^ 2 := sq_pos_of_pos (b0Par_c_pos n hn)
    have hexp : 1 + alphaC (b0c n) / b0c n ^ 2 = b0c n ^ 2 + 2 := by
      rw [alphaC,mul_div_cancel_left₀ _ hc.ne']
      ring
    have hreg : B0.regionI n Lambda uIn = CriticalCollapse.regionI (b0c n) Lambda uIn := by
      simp only [B0.regionI,CriticalCollapse.regionI,b0vC,b0K,b0z,zC,hexp,neg_mul]
    rw [hreg,Ria279.regionI_eq_regionK hc] at hqI
    have hqK := u9Bg_original_subset hLambda hqI
    have hsol := (bgSource_solution hn hLambda uIn huS).1 2 le_rfl
    have htransfer := (bgCommon_regionI_pullback_partials hn hLambda uIn huS
      (huCut.trans (min_le_right _ _)) (hsol.2.2.2.1.of_le (by norm_num)) q hqK).2
    have hlo := (HI uIn huIn.2 (huCut.trans hUU) q hqK).1
    have hvraw := (show (0 : ℝ) < 1 / 4 by norm_num).trans_le hlo
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hV := B0.b0Vchart_neg (n := n) hq.2.2
    change 0 < partialV (B0.toUV n '' B0.b0D uIn)
      (fun z => bgSourceRadius hn hLambda uIn (z.1,B0.b0vOfV n z.2)) (B0.toUV n q)
    rw [htransfer]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hn0)
      (Real.rpow_pos_of_pos (abs_pos.mpr hV.ne) _)) hvraw
  · have hqII : q ∈ B0.regionII n Lambda uIn := ⟨hq.1,hq0,hv,hq.2.2⟩
    exact (bgCommon_regionII_W_bound hn hLambda uIn huS
      (B0.toUV n q) ⟨q,hqII,rfl⟩).1

/-- S2-K20 Region II slope transfer (BDFAM-CLOSE section 2.6):
on Region II the sharp source estimates are estimates of within-domain
derivatives in the full negative background chart, including along the
physical matching curve and the initial edge. -/
theorem bgCommon_regionII_slopes {n : ℕ} (hn : 4 ≤ n)
    {Lambda : ℝ} (hLambda : Lambda < 0) (B : ℝ) (hB : 1 ≤ B) :
    ∃ U > 0, U ≤ 1 ∧ U ≤ bgSourceCutoff hn hLambda ∧
    ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      let D := B0.toUV n '' B0.b0D uIn
      let O := bgCommonLapse hn hLambda uIn
      let r := bgCommonRadius hn hLambda uIn
      let phi := bgCommonScalar hn hLambda uIn
      ∀ p ∈ B0.toUV n '' B0.regionII n Lambda uIn,
        |p.2| ≤ B * |p.1| ^ ((b0c n ^ 2 + 2) / (2 * (n : ℝ))) →
        (∀ q : KFamily, |partialV D (q.value D O r phi) p| ≤ C * |p.1| ^ (-12 : ℝ)) ∧
        |partialV D (KFamily.value .radialNull D O r phi) p| ≤ C * |p.1| ^ (-8 : ℝ) := by
  obtain ⟨UR,hUR,hUR1,hURS,HR⟩ := bgCommon_radial_positive hn hLambda
  obtain ⟨US,hUS,_,_,C,hC,HS⟩ := bgSource_regionII_slopes hn hLambda B hB
  let U := min UR US
  have hU : 0 < U := lt_min hUR hUS
  have hUU : U ≤ UR := min_le_left _ _
  have hUV : U ≤ US := min_le_right _ _
  refine ⟨U,hU,hUU.trans hUR1,hUU.trans hURS,C,hC,?_⟩
  intro uIn huIn D O r phi p hp hwidth
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by linarith only [huIn.1,hUU],huIn.2⟩
  have huS : uIn ∈ Ico (-US) 0 := ⟨by linarith only [huIn.1,hUV],huIn.2⟩
  have hu : uIn ∈ Ico (-bgSourceCutoff hn hLambda) 0 :=
    ⟨by linarith only [huR.1,hURS],huIn.2⟩
  let R := B0.toUV n '' B0.regionII n Lambda uIn
  have hsub : R ⊆ D := image_mono (bgSource_regionII_subset hn hLambda uIn hu)
  have hSol (k : ℕ) := bgSource_common_chart_solution hn hLambda uIn hu (max 2 k) (le_max_left _ _)
  have hDiff := (hSol 2).2.1
  have hDiffR := ((bgSource_spec hn hLambda uIn hu).2.1.2.1 2 le_rfl).2.1
  have hFields := bgCommon_regionII_eq hn hLambda uIn hu
  have hO (k : ℕ) : ContDiffOn ℝ k O D :=
    (hSol k).2.2.1.of_le (by exact_mod_cast (le_max_right 2 k))
  have hr (k : ℕ) : ContDiffOn ℝ k r D :=
    (hSol k).2.2.2.1.of_le (by exact_mod_cast (show k ≤ max 2 k + 1 by omega))
  have hphi (k : ℕ) : ContDiffOn ℝ k phi D :=
    (hSol k).2.2.2.2.1.of_le (by exact_mod_cast (le_max_right 2 k))
  have hEq (q : KFamily) := kFamily_slope_restrict hDiff hDiffR hsub
    hFields.1 hFields.2.1 hFields.2.2 hO hr hphi (fun z hz => (HR uIn huR z hz).ne') q hp
  have h := HS uIn huS p hp hwidth
  exact ⟨fun q => (hEq q).symm ▸ h.1 q,(hEq .radialNull).symm ▸ h.2⟩

end CriticalCollapse.MiscBGB
