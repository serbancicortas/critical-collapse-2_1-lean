module

public import CriticalCollapse.Proofs.ReadyD179.H3Tame
public import CriticalCollapse.Proofs.Znorm186.JetBounds

@[expose] public section
namespace CriticalCollapse.Znorm186
open Set ZClass ReadyD179 Abel Loc4 Loc4b GtCt14 Loc4Tame157 Loc4Inv163 Flat
open _root_.CriticalCollapse.Inv

/-- Graph node C3X-H3: all three unsmoothed
source sup norms are bounded by the displayed U=8L2*T+400L2^4.
The admissible ball discharges every LOC4-TAME source premise. -/
theorem c3xH3_sourceOrderBounds {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hδ0 : 0 < δ) (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hδ : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hr : ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ)) (hω : ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ))
    (hφ : ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ)) :
    fieldOrderNorm 3 (deltaJ t₀ δ) (SmallSet2.Unique.radiusSource Λ X) ≤
      8*bigL2 Λ (kappa2 t₀ δ F)*topTripleNorm 3 (deltaJ t₀ δ) X+400*bigL2 Λ (kappa2 t₀ δ F)^4 ∧
    fieldOrderNorm 2 (deltaJ t₀ δ) (SmallSet2.Unique.lapseSource Λ t₀ δ X) ≤
      8*bigL2 Λ (kappa2 t₀ δ F)*topTripleNorm 3 (deltaJ t₀ δ) X+400*bigL2 Λ (kappa2 t₀ δ F)^4 ∧
    fieldOrderNorm 2 (deltaJ t₀ δ) (SmallSet2.Unique.scalarSource t₀ δ X) ≤
      8*bigL2 Λ (kappa2 t₀ δ F)*topTripleNorm 3 (deltaJ t₀ δ) X+400*bigL2 Λ (kappa2 t₀ δ F)^4 := by
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)) := hF.of_le (by norm_num)
  have hκ2 : fC2Norm t₀ δ F ≤ kappa2 t₀ δ F := le_max_right _ _
  have hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ bigM2 Λ (kappa2 t₀ δ F) := by
    have h0 := fC2Norm_nonneg t₀ δ F
    unfold bigM2
    have : fC2Norm t₀ δ F ^ 2 ≤ kappa2 t₀ δ F ^ 2 := by gcongr
    linarith
  have hδ1 : δ ≤ min 1 (Real.sqrt (2 * bigM2 Λ (kappa2 t₀ δ F)))⁻¹ := by
    unfold delta3X deltaH2 at hδ
    exact le_min (hδ.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hδ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
  have hlow := lowOrder_of_ball hδ0 hΛ hF2 hM hδ1 hX
  have hM4 : 4 ≤ bigM2 Λ (kappa2 t₀ δ F) := by
    unfold bigM2; nlinarith [abs_nonneg Λ, sq_nonneg (kappa2 t₀ δ F)]
  have hL1 : 1 ≤ bigL2 Λ (kappa2 t₀ δ F) := by unfold bigL2; linarith
  have hLower : lowerTripleNorm 2 (deltaJ t₀ δ) X ≤ bigL2 Λ (kappa2 t₀ δ F) := by
    refine lowerNorm_le hδ0 (n := 2) (hr.of_le (by norm_num)) (hω.of_le (by norm_num)) (hφ.of_le (by norm_num)) hL1
      (fun i hi => (hlow.1 i hi).trans (by unfold bigL2; exact le_rfl))
      (fun i hi => (hlow.2.1 i hi).trans (by unfold bigL2; exact le_rfl))
      (fun i hi => (hlow.2.2 i hi).trans (by unfold bigL2; exact le_rfl))
      (fun i hi3 hi2 => by omega)
  let L := bigL2 Λ (kappa2 t₀ δ F)
  let T := topTripleNorm 3 (deltaJ t₀ δ) X
  have hT : 0 ≤ T := topTripleNorm_nonneg _ _ _
  have hL0 : 0 ≤ L := by dsimp [L]; linarith
  have hLsq : L^2 ≤ L^4 := by
    have hLs : 1 ≤ L^2 := one_le_pow₀ hL1
    nlinarith [sq_nonneg (L^2-1)]
  have hLcube : L^3 ≤ L^4 := by
    nlinarith [mul_nonneg (show 0 ≤ L-1 by dsimp [L]; linarith) (pow_nonneg hL0 3)]
  have hb := Loc4Ball156.loc4Ball hΛ hF2 hM hδ1 hX
  have hRhalf : ∀ p ∈ deltaJ t₀ δ, 1/2 ≤ loc4R t₀ δ X.1 p := fun p hp => (hb.2.2.2.1 p hp).2.2.1
  have hr0 : ∀ p ∈ deltaJ t₀ δ, |X.1 p| ≤ 1 := fun p hp => (hb.1.2.2.2 p hp).1.trans (hb.1.2.2.2 p hp).2
  have hexp : ∀ p ∈ deltaJ t₀ δ, Real.exp (X.2.1 p) ≤ 2 := fun p hp => (hb.2.2.2.2.1 p hp).le
  have hΛL : |Λ| ≤ L := by
    have hh := hb.2.2.2.2.2.2.1
    dsimp [L,bigL2]
    linarith
  obtain ⟨_,hrL,hωL,hφL,hRL,_hrT,hωT,hφT,hRT⟩ :=
    loc4Tame_inputBounds hδ0 (m := 3) le_rfl hr hω hφ hLower
  have hR := (loc4Prod_R t₀ hδ0 3 hr).1
  have hrb := (loc4Tame_radiusBounds hδ0 (m := 3) le_rfl hL1 hT hΛL hr hω hrL hωL hωT hr0 hexp).2
  have hwb := (loc4Tame_lapseBounds hδ0 (m := 3) le_rfl hL1 hT hΛL hω hφ hωL hφL hφT hexp).2
  have hnb := (loc4Tame_scalarBounds hδ0 (m := 3) le_rfl hL1 hT hR hφ hRL hφL hRT hφT hRhalf).2
  norm_num [Nat.bell,fubini,← Nat.range_succ_eq_Iic,Finset.sum_range_succ,Nat.choose,Nat.stirlingSecond] at hrb hwb hnb
  refine ⟨hrb.trans ?_,hwb.trans ?_,hnb.trans ?_⟩ <;> change _ ≤ 8*L*T+400*L^4 <;>
    nlinarith [mul_nonneg hL0 hT]

end CriticalCollapse.Znorm186
