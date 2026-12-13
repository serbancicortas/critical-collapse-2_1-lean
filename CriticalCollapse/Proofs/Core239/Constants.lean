module

public import CriticalCollapse.Proofs.Inv216.Main
public import CriticalCollapse.Proofs.Ctr220.Main

@[expose] public section
namespace CriticalCollapse.Core239
open Set Filter Topology YClass Inv216 Ctr220 ReadyD179 GtCt14

/-- The source trace ball B_F(a),: C²,β traces pinned
at the vertex with the sum of the C² norm and second Holder seminorm at most K. -/
def traceBall (β δ K a : ℝ) : Set (ℝ → ℝ) :=
  {F | MemC2Holder β δ F ∧ F 0 = a ∧
    ckNorm 2 δ F + holderSemi β δ (iteratedDerivWithin 2 F (Icc 0 δ)) ≤ K}

/-- The common threshold δ_*⁰ of CORE-GEN,.
Only (Λ,α,Mhat) enter, before the datum interval and the datum are chosen. -/
noncomputable def deltaStar (Λ α Mhat : ℝ) : ℝ :=
  min 1 (min (delta14 (bigM2 Λ (ballRadius α Mhat)))
    (min (1 / bigM2 Λ (ballRadius α Mhat))
      (min (deltaH2 Λ α (ballRadius α Mhat))
        (min (deltaL1 α (kK Λ α Mhat))
          (min (GtMisc.deltaX1 (kK Λ α Mhat) (lK Λ α Mhat) (α - 1 / 2))
            (min (delta3 Λ α Mhat) (delta4 Λ α Mhat)))))))

/-- Graph node GT-CT-CORE: δ₄ is strictly positive. -/
theorem delta4_pos {Λ α Mhat : ℝ} (hα : 1 / 2 < α ∧ α < 1) :
    0 < delta4 Λ α Mhat := by
  have hz : contractionFactor Λ α Mhat 0 = 0 := by
    unfold contractionFactor
    rw [Real.zero_rpow (by linarith [hα.2] : 1 - (α - 1 / 2) ≠ 0)]
    ring
  have ht : ∀ᶠ d in 𝓝 (0 : ℝ), contractionFactor Λ α Mhat d < 1 / 2 :=
    (contractionFactor_continuous Λ α Mhat hα).continuousAt.eventually
      (gt_mem_nhds (by rw [hz]; norm_num))
  obtain ⟨e, he, hevent⟩ := Metric.eventually_nhds_iff.mp ht
  let d := min (e / 2) (1 / 2 : ℝ)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hde : dist d 0 < e := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hd]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hm : d ∈ {d : ℝ | 0 ≤ d ∧ d ≤ 1 ∧ contractionFactor Λ α Mhat d ≤ 1 / 2} :=
    ⟨hd.le, (min_le_right _ _).trans (by norm_num), (hevent hde).le⟩
  exact hd.trans_le (le_csSup ⟨1, fun _ h => h.2.1⟩ hm)

/-- Graph node GT-CT-CORE: all eight source
thresholds have a positive minimum, independently of L and ψ. -/
theorem deltaStar_pos {Λ α Mhat : ℝ} (hα : 1 / 2 < α ∧ α < 1)
    (hMhat : 0 < Mhat) : 0 < deltaStar Λ α Mhat := by
  have hK := ballRadius_ge_one hα.1 hMhat.le
  have hM := bigM2_ge_four Λ (ballRadius α Mhat)
  have hMp : 0 < bigM2 Λ (ballRadius α Mhat) := by linarith
  have hd14 := (delta14_properties hM (le_refl _)).1
  have hc := cA2_ge_four hα.1
  have hs := cSN2_pos (Λ := Λ) hα.2 hK (by linarith : 0 ≤ ballRadius α Mhat)
  have hk : 0 < kK Λ α Mhat := by linarith [kK_ge_four Λ α Mhat]
  have hl := lK_pos (Λ := Λ) hα hMhat.le
  have hsmall : 0 < smallL2 Λ (ballRadius α Mhat) := by
    unfold smallL2 bigL2
    positivity
  have hdH : 0 < deltaH2 Λ α (ballRadius α Mhat) := by
    unfold deltaH2
    positivity
  have hd3 : 0 < delta3 Λ α Mhat := by
    unfold delta3
    positivity
  have hdL : 0 < deltaL1 α (kK Λ α Mhat) := by
    unfold deltaL1
    positivity
  have hdX : 0 < GtMisc.deltaX1 (kK Λ α Mhat) (lK Λ α Mhat) (α - 1 / 2) := by
    unfold GtMisc.deltaX1
    positivity
  have hd4 := delta4_pos (Λ := Λ) (Mhat := Mhat) hα
  unfold deltaStar
  positivity

/-- Graph node GT-CT-CORE: the common
threshold supplies the entire invariance threshold. -/
theorem deltaStar_le_invariance (Λ α Mhat : ℝ) :
    deltaStar Λ α Mhat ≤ min 1 (min (delta14 (bigM2 Λ (ballRadius α Mhat)))
      (min (1 / bigM2 Λ (ballRadius α Mhat))
        (min (deltaH2 Λ α (ballRadius α Mhat)) (delta3 Λ α Mhat)))) := by
  unfold deltaStar
  repeat' apply min_le_min le_rfl
  exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

/-- Graph node GT-CT-CORE: the common
threshold supplies the entire contraction threshold. -/
theorem deltaStar_le_contraction (Λ α Mhat : ℝ) :
    deltaStar Λ α Mhat ≤ min 1 (min (delta14 (bigM2 Λ (ballRadius α Mhat)))
      (min (1 / bigM2 Λ (ballRadius α Mhat))
        (min (deltaL1 α (kK Λ α Mhat))
          (min (GtMisc.deltaX1 (kK Λ α Mhat) (lK Λ α Mhat) (α - 1 / 2))
            (delta4 Λ α Mhat))))) := by
  unfold deltaStar
  repeat' apply min_le_min le_rfl
  exact (min_le_right _ _).trans (min_le_min le_rfl
    (min_le_min le_rfl (min_le_right _ _)))

end CriticalCollapse.Core239
