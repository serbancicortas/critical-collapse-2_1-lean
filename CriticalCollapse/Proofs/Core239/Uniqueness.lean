module

public import CriticalCollapse.Proofs.Core239.Estimates

@[expose] public section
namespace CriticalCollapse.Core239
open Set YClass GAb1 GtCt14 Loc4 Abel GtCore148

/-- Graph node GT-CT-CORE, A-FP uniqueness:
two fixed traces in the source ball agree on their closed interval. -/
theorem gtCtCore_fixedPoint_unique {Λ α L Mhat δ : ℝ} {ψ F G : ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1 / 2 < α ∧ α < 1) (hL : 0 < L) (hL1 : L ≤ 1)
    (hψ : MemY α L ψ) (hψM : yNorm α L ψ ≤ Mhat) (hδ : 0 < δ)
    (hδstar : δ ≤ deltaStar Λ α Mhat) (hδL : 17 / 32 * δ ≤ L)
    (hF : F ∈ traceBall (α - 1 / 2) δ (Inv216.ballRadius α Mhat) (ψ 0))
    (hG : G ∈ traceBall (α - 1 / 2) δ (Inv216.ballRadius α Mhat) (ψ 0))
    {X Y : Triple} (hX : X ∈ classUJ Λ F 0 δ) (hY : Y ∈ classUJ Λ G 0 δ)
    (hfixF : EqOn F (abelInverse δ (fun v => ψ (centreConeRadius X v) -
      centreCorrection δ X v)) (Icc 0 δ))
    (hfixG : EqOn G (abelInverse δ (fun v => ψ (centreConeRadius Y v) -
      centreCorrection δ Y v)) (Icc 0 δ)) : EqOn F G (Icc 0 δ) := by
  have hc := (gtCtCore_contraction hΛ hα hL hL1 hψ hψM hδ hδstar hδL
    hF.1 hF.2.1 hF.2.2 hG.1 hG.2.1 hG.2.2).2.2 X hX Y hY
  have he := Ctr220.sourceC1HolderNorm_congr (β := α - 1 / 2)
    (fun v hv => congrArg₂ (fun a b : ℝ => a - b) (hfixF hv) (hfixG hv))
  rw [← he] at hc
  have hN : sourceC1HolderNorm (α - 1 / 2) δ (fun v => F v - G v) ≤ 0 := by
    linarith [hc.1, hc.2]
  intro v hv
  have ha := abs_le_supNorm (j := 0) (hF.1.1.sub hG.1.1) (by omega) hv
  simp only [iteratedDerivWithin_zero] at ha
  have hb : supNorm δ (fun v => F v - G v) ≤
      sourceC1HolderNorm (α - 1 / 2) δ (fun v => F v - G v) := by
    unfold sourceC1HolderNorm sourceC1Norm
    linarith [supNorm_nonneg (ℓ := δ) (F := derivWithin (fun v => F v - G v) (Icc 0 δ)),
      Inv216.norm_two_nonneg_holder (γ := α - 1 / 2) (δ := δ)
        (G := derivWithin (fun v => F v - G v) (Icc 0 δ))]
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ha.trans (hb.trans hN)) (abs_nonneg _)))

end CriticalCollapse.Core239
