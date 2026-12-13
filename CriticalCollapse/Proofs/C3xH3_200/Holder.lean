module

public import CriticalCollapse.Proofs.C3xH3_200.Smoothed

@[expose] public section
namespace CriticalCollapse.C3xH3_200
open Set ZClass ReadyD179 Znorm186 Loc4 Loc4b Flat Abel GtCt14 Loc4Tame157
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3X-H3: the full actual one-step Z3 estimate, with every source product discharged. -/
theorem c3xH3_holderEstimate {Λ α t₀ δ Z : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ)) (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) < ⊤)
    (hδ : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hr : ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ))
    (hw : ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ))
    (hp : ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ))
    (hz2 : zTwo α (deltaJ t₀ δ) X ≤ ENNReal.ofReal (z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)))
    (hZ : 0 ≤ Z) (hz3 : zThree α (deltaJ t₀ δ) X ≤ ENNReal.ofReal Z) :
    zThree α (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ F X) ≤
      ENNReal.ofReal (cA α*etaJ t₀ δ α 3 F+δ^(1-(α-1/2))*
        (1100*smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)^6+
          1100*smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)^5*topTripleNorm 3 (deltaJ t₀ δ) X+
          3100*smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)^5*Z)) := by
  let κ := kappa2 t₀ δ F
  let L := bigL2 Λ κ
  let l := smallL3 Λ α κ (etaJ t₀ δ α 2 F)
  let D := deltaJ t₀ δ
  let T := topTripleNorm 3 D X
  let d := δ^(1-(α-1/2))
  let U := 8*L*T+400*L^4
  have hT : 0 ≤ T := topTripleNorm_nonneg _ _ _
  have hd : 0 ≤ d := Real.rpow_nonneg hδ0.le _
  have hL : 1 ≤ L := by dsimp [L,bigL2,bigM2]; nlinarith [abs_nonneg Λ,sq_nonneg κ]
  have hL0 : 0 ≤ L := by linarith
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hη2 : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
  obtain ⟨hl16,hl100,_⟩ := smallL3_bounds (Λ := Λ) hκ1 hα1 hη2
  have hl0 : 0 ≤ l := by linarith
  have hLl : L ≤ l := by
    have hh : L ≤ 100*L^2 := by nlinarith [sq_nonneg (L-1)]
    exact hh.trans hl100
  have hκ2 : fC2Norm t₀ δ F ≤ κ := le_max_right _ _
  have hM : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ bigM2 Λ κ := by
    have hn := fC2Norm_nonneg t₀ δ F
    have hs : fC2Norm t₀ δ F^2 ≤ κ^2 := by gcongr
    dsimp [bigM2]; linarith
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)) := hF.of_le (by norm_num)
  have hdH := hδ.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := hdH.trans (min_le_left _ _)
  have hdB : δ ≤ min 1 (Real.sqrt (2*bigM2 Λ κ))⁻¹ :=
    le_min hδ1 (hdH.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hb := Loc4Ball156.loc4Ball hΛ hF2 hM hdB hX
  have hRp : ∀ p ∈ D, 0 < loc4R t₀ δ X.1 p := by
    intro p hp
    have hh := (hb.2.2.2.1 p hp).2.2.1
    linarith
  obtain ⟨cR,cW,cN⟩ := loc4Tame_sourcesRegular (Λ := Λ) hδ0 (m := 3) le_rfl hr hw hp hRp
  obtain ⟨nR,nW,nN⟩ := c3xH3_smoothedSources hΛ hα hα1 hδ0 hF hδ hX hr hw hp hz2 hZ hz3
  obtain ⟨sR,sW,sN⟩ := c3xH3_unsmoothed hΛ hα hα1 hδ0 hF hδ hX hr hw hp
  have rB := radius_fourth_semi hδ0 hδ1 hα hα1 cR (lt_of_le_of_lt nR ENNReal.ofReal_lt_top) sR
  have wB := wave_third_semi hδ0 hδ1 hα hα1 cW (lt_of_le_of_lt nW ENNReal.ofReal_lt_top) sW
  have pB := centreA_add_sideS_third hδ0 hδ1 hα hα1 hF hFH cN (lt_of_le_of_lt nN ENNReal.ofReal_lt_top) sN
  have rC := rB.trans (add_le_add le_rfl (mul_le_mul' le_rfl nR))
  have wC := wB.trans (add_le_add le_rfl (mul_le_mul' le_rfl nW))
  have pC := pB.trans (add_le_add le_rfl (mul_le_mul' le_rfl (add_le_add le_rfl (mul_le_mul' le_rfl nN))))
  have hCA : 0 ≤ cA α := by dsimp [cA]; positivity
  have hη3 : 0 ≤ etaJ t₀ δ α 3 F := ENNReal.toReal_nonneg
  have hdatum : ENNReal.ofReal (cA α)*holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) = ENNReal.ofReal (cA α*etaJ t₀ δ α 3 F) := by
    rw [etaJ,ENNReal.ofReal_mul hCA,ENNReal.ofReal_toReal hFH.ne]
  rw [hdatum] at pC
  have hh := add_le_add (add_le_add rC wC) pC
  change zThree α D (gtCt14Map Λ t₀ δ F X) ≤ _ at hh
  simp only [← ENNReal.ofReal_ofNat 2,← ENNReal.ofReal_ofNat 4] at hh
  repeat
    first
    | rw [← ENNReal.ofReal_mul (by positivity)] at hh
    | rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hh
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  change (2*(3*d*U)+(9*d)*(30*l^5*(l+T+3*Z)))+
    ((3*d*U)+(9*d)*(12*l^3*(l+T+3*Z)))+
    (cA α*etaJ t₀ δ α 3 F+4*((3*d*U)+(9*d)*(18*l^2*(l+T+3*Z)))) ≤
    cA α*etaJ t₀ δ α 3 F+d*(1100*l^6+1100*l^5*T+3100*l^5*Z)
  have ha := mul_le_mul_of_nonneg_left (c3xH3_rows_arithmetic hL0 hl16 hLl hT hZ) hd
  dsimp [U]
  nlinarith

end CriticalCollapse.C3xH3_200
