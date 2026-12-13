module

public import CriticalCollapse.Proofs.Rho260.C3Constants

@[expose] public section
namespace CriticalCollapse.Rho260
open Set YClass ReadyD179 Core239 Rho254

/-- Graph node C3-CT-MAIN#rho-extension: the C3-X
threshold decreases when either lower-order size increases. -/
theorem delta3X_antitone {Λ α κ η K : ℝ} (hα : 1/2 < α ∧ α < 1)
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ K) (hη0 : 0 ≤ η) (hη : η ≤ K) :
    delta3X Λ α K K ≤ delta3X Λ α κ η := by
  have hK0 := hκ0.trans hκ
  have hden : 0 < 1-α := by linarith [hα.2]
  have hCA : 0 ≤ cA α := by unfold cA; positivity
  have hM := Pers251.gtCtPersL_jOpen_bigM2_mono Λ hκ0 hκ
  have hL : bigL2 Λ κ ≤ bigL2 Λ K := by unfold bigL2; linarith
  have hl := Pers251.gtCtPersL_jOpen_smallL2_mono Λ hκ0 hκ
  have hl0 : 0 ≤ smallL2 Λ κ := by unfold smallL2; positivity
  have hZ : z2Star Λ α κ η ≤ z2Star Λ α K K := by
    unfold z2Star
    gcongr
  have hZ0 : 0 ≤ z2Star Λ α κ η := by unfold z2Star; positivity
  have hL0 : 0 ≤ bigL2 Λ κ := by unfold bigL2 bigM2; positivity
  have hLK0 : 0 ≤ bigL2 Λ K := hL0.trans hL
  have hsmall : smallL3 Λ α κ η ≤ smallL3 Λ α K K := by
    unfold smallL3
    gcongr
  have hsmall0 : 0 < smallL3 Λ α κ η := by unfold smallL3 bigL2 bigM2; positivity
  unfold delta3X
  apply min_le_min (Pers251.gtCtPersL_jOpen_deltaH2_anti Λ α hα hκ0 hκ)
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsmall0.le hsmall 5) (by norm_num))
    (by apply neg_nonpos.mpr; exact div_nonneg zero_le_one (by linarith [hα.2]))

/-- Graph node C3-CT-MAIN#rho-extension: every trace
in the k=2 ball obeys the actual C3-X threshold under the common capped width. -/
theorem rhoC3_trace_width {Λ α M δ ρ c : ℝ} {F : ℝ → ℝ}
    (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M)
    (hδ : δ ≤ rhoC3Delta Λ α M ρ)
    (hF : F ∈ traceBall (α-1/2) δ (Inv216.ballRadius α (cE*M)) c) :
    kappa2 0 δ F ≤ Inv216.ballRadius α (cE*M) ∧
    etaJ 0 δ α 2 F ≤ Inv216.ballRadius α (cE*M) ∧
    δ ≤ delta3X Λ α (kappa2 0 δ F) (etaJ 0 δ α 2 F) := by
  have hME : 0 ≤ cE*M := mul_nonneg (by norm_num [cE]) hM
  have hK := Inv216.ballRadius_ge_one hα.1 hME
  have hκ := (traceBall_admissible (Λ := Λ) (zero_le_one.trans hK) hF).1
  have hη := (Inv216.etaJ_le_holderSemi hF.1.2).trans
    ((le_add_of_nonneg_left ckNorm_nonneg).trans hF.2.2)
  have hk : kappa2 0 δ F ≤ Inv216.ballRadius α (cE*M) := max_le hK hκ
  refine ⟨hk,hη,?_⟩
  have hd : δ ≤ delta3X Λ α (Inv216.ballRadius α (cE*M)) (Inv216.ballRadius α (cE*M)) :=
    hδ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  exact hd.trans (delta3X_antitone hα (zero_le_one.trans (le_max_left _ _)) hk
    ENNReal.toReal_nonneg hη)

end CriticalCollapse.Rho260
