module

public import CriticalCollapse.Proofs.Loc4Thm171.RadiusConstants

@[expose] public section
namespace CriticalCollapse.Loc4Thm171
open Set Loc4 Loc4Tame157 GtCt14

/-- Source radius Mbar=4(2+K_4²), fixed before the datum. -/
noncomputable def mainRadius (K : ℝ) : ℝ := 4 * (2 + K ^ 2)

/-- Source δ_4(K_4) of the explicit table, independent of the fifth data norm
. -/
noncomputable def mainDelta4 (K : ℝ) : ℝ := radiusDeltaM (mainRadius K) (fun _ => K) 4

/-- Source C_4(K_4)=3L_4, fixed before the datum. -/
noncomputable def mainC4 (K : ℝ) : ℝ := 3 * radiusLSeq (mainRadius K) (fun _ => K) 4

/-- Graph node LOC4-MAIN: the explicit radius,
L_2,M_3,L_3,M_4,L_4 and δ_3,δ_4,δ_5 table, with its two final constants. -/
theorem loc4Main_constants (K : ℝ) :
    mainRadius K = 4 * (2 + K ^ 2) ∧
    radiusLSeq (mainRadius K) (fun _ => K) 2 = mainRadius K + 1 ∧
    radiusMSeq (mainRadius K) (fun _ => K) 3 = 2 * K + 1140 * (mainRadius K + 1) ^ 5 + 5 * K ^ 2 ∧
    radiusLSeq (mainRadius K) (fun _ => K) 3 = max (mainRadius K + 1)
      (radiusMSeq (mainRadius K) (fun _ => K) 3) ∧
    radiusMSeq (mainRadius K) (fun _ => K) 4 = 2 * K +
      48064 * radiusLSeq (mainRadius K) (fun _ => K) 3 ^ 6 + 12 * K ^ 2 ∧
    radiusLSeq (mainRadius K) (fun _ => K) 4 = max (radiusLSeq (mainRadius K) (fun _ => K) 3)
      (radiusMSeq (mainRadius K) (fun _ => K) 4) ∧
    radiusDeltaSeq (mainRadius K) (fun _ => K) 3 = 1 / (30 * (mainRadius K + 1)) ∧
    radiusDeltaSeq (mainRadius K) (fun _ => K) 4 = 1 / (45 * radiusLSeq (mainRadius K) (fun _ => K) 3) ∧
    radiusDeltaSeq (mainRadius K) (fun _ => K) 5 = 1 / (45 * radiusLSeq (mainRadius K) (fun _ => K) 4) ∧
    mainDelta4 K = min (min 1 (min (delta14 (mainRadius K)) ((2 * mainRadius K) ^ (-(1 / 2 : ℝ)))))
      (min (min (min 1 (radiusDeltaSeq (mainRadius K) (fun _ => K) 3))
        (radiusDeltaSeq (mainRadius K) (fun _ => K) 4)) (radiusDeltaSeq (mainRadius K) (fun _ => K) 5)) ∧
    mainC4 K = 3 * radiusLSeq (mainRadius K) (fun _ => K) 4 := by
  obtain ⟨hc3, hc4, _, hb3, hb4, hb5⟩ := loc4_c3_b3
  refine ⟨rfl, rfl, ?_, rfl, ?_, rfl, ?_, ?_, ?_, rfl, rfl⟩
  · norm_num [radiusMSeq, MStep, hc3, radiusLSeq]
  · simp only [radiusMSeq, MStep, hc4, show 4 - 1 = 3 by omega]
    norm_num
  · simp only [radiusDeltaSeq, hb3, show 3 - 1 = 2 by omega, radiusLSeq]
    norm_num
  · simp only [radiusDeltaSeq, hb4, show 4 - 1 = 3 by omega]
    norm_num
  · simp only [radiusDeltaSeq, hb5, show 5 - 1 = 4 by omega]
    norm_num

/-- Graph node LOC4-MAIN: the constants are positive
and the width cutoff is at most one, independently of the datum and Λ'. -/
theorem loc4Main_constants_positive (K : ℝ) : 0 < mainDelta4 K ∧ 0 < mainC4 K ∧ mainDelta4 K ≤ 1 := by
  have hM : 4 ≤ mainRadius K := by unfold mainRadius; nlinarith [sq_nonneg K]
  have hp := radiusConstants_positive hM (fun _ => K) 4
  exact ⟨hp.1, hp.2, (min_le_left _ _).trans (min_le_left _ _)⟩

end CriticalCollapse.Loc4Thm171
