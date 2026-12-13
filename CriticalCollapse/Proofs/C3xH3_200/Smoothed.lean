module

public import CriticalCollapse.Proofs.C3xH3_200.OtherProducts
public import CriticalCollapse.Proofs.C3xH3_200.TopFactors
public import CriticalCollapse.Proofs.C3xH3_200.AuxFactors

@[expose] public section
namespace CriticalCollapse.C3xH3_200
open Set ZClass ReadyD179 Znorm186 Loc4 Loc4b Flat Abel GtCt14 Loc4Tame157
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3X-H3: all three actual smoothed source estimates, with the source constants and affine top dependence. -/
theorem c3xH3_smoothedSources {Λ α t₀ δ Z : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ0 : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hδ : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))
    (hX : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hr : ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ))
    (hw : ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ))
    (hp : ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ))
    (hz2 : zTwo α (deltaJ t₀ δ) X ≤ ENNReal.ofReal (z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)))
    (hZ : 0 ≤ Z) (hz3 : zThree α (deltaJ t₀ δ) X ≤ ENNReal.ofReal Z) :
    zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) false (pd (deltaJ t₀ δ) false (pd (deltaJ t₀ δ) false (SmallSet2.Unique.radiusSource Λ X)))) ≤
      ENNReal.ofReal (30*smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)^5*
        (smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)+topTripleNorm 3 (deltaJ t₀ δ) X+3*Z)) ∧
    zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) false (pd (deltaJ t₀ δ) false (SmallSet2.Unique.lapseSource Λ t₀ δ X))) ≤
      ENNReal.ofReal (12*smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)^3*
        (smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)+topTripleNorm 3 (deltaJ t₀ δ) X+3*Z)) ∧
    zNorm α (deltaJ t₀ δ) (pd (deltaJ t₀ δ) false (pd (deltaJ t₀ δ) false (SmallSet2.Unique.scalarSource t₀ δ X))) ≤
      ENNReal.ofReal (18*smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)^2*
        (smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)+topTripleNorm 3 (deltaJ t₀ δ) X+3*Z)) := by
  let κ := kappa2 t₀ δ F
  let l := smallL3 Λ α κ (etaJ t₀ δ α 2 F)
  let D := deltaJ t₀ δ
  let T := topTripleNorm 3 D X
  let B := T+3*Z
  have hT : 0 ≤ T := topTripleNorm_nonneg _ _ _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hκ1 : 1 ≤ κ := le_max_left _ _
  have hη : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
  obtain ⟨hl16,hl100,_⟩ := smallL3_bounds (Λ := Λ) hκ1 hα1 hη
  have hl : 1 ≤ l := by linarith
  have hl0 : 0 ≤ l := by linarith
  have hL : 1 ≤ bigL2 Λ κ := by dsimp [bigL2,bigM2]; nlinarith [abs_nonneg Λ,sq_nonneg κ]
  have hΛl : |Λ| ≤ l := by
    have hΛL : |Λ| ≤ bigL2 Λ κ := by dsimp [bigL2,bigM2]; nlinarith [abs_nonneg Λ,sq_nonneg κ]
    have hLL : bigL2 Λ κ ≤ 100*bigL2 Λ κ^2 := by nlinarith [sq_nonneg (bigL2 Λ κ-1)]
    exact hΛL.trans (hLL.trans hl100)
  have hu := uniqueDiffOn_deltaJ t₀ hδ0
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)) := hF.of_le (by norm_num)
  obtain ⟨nr,nw,np⟩ := c3xH3_lowerFieldJets hΛ hα hα1 hδ0 hF2 hδ hX hz2
  obtain ⟨nE,nQ,nQ₁,nQ₂,nR,nR₁⟩ := c3xH3_auxFactors hΛ hα hα1 hδ0 hF2 hδ hX hz2
  obtain ⟨_nrt,nwt,npt⟩ := c3xH3_topFieldJets hδ0 hZ hr hw hp hz3
  have nwtop : zNorm α D (pd D false (pd D false (pd D false X.2.1))) ≤ ENNReal.ofReal B :=
    (nwt [false,false,false] rfl).trans (ENNReal.ofReal_le_ofReal (by dsimp [B]; linarith))
  have nptop (i : Bool) : zNorm α D (pd D false (pd D false (pd D i X.2.2))) ≤ ENNReal.ofReal B :=
    (npt [false,false,i] rfl).trans (ENNReal.ofReal_le_ofReal (by dsimp [B]; linarith))
  have hR : ContDiffOn ℝ 3 (loc4R t₀ δ X.1) D := (loc4Prod_R t₀ hδ0 3 hr).1
  have nrT : fieldOrderNorm 4 D X.1 ≤ T := by
    dsimp [T,topTripleNorm]
    linarith [fieldOrderNorm_nonneg 3 D X.2.1,fieldOrderNorm_nonneg 3 D X.2.2]
  have nrZ : zTop 4 α D X.1 ≤ ENNReal.ofReal Z := (le_self_add.trans le_self_add).trans hz3
  have nRtop (i : Bool) := avgRadius_third_zNorm hδ0 hα hT hZ hr nrT nrZ false false i
  have hκ2 : fC2Norm t₀ δ F ≤ κ := le_max_right _ _
  have hM : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ bigM2 Λ κ := by
    have hn := fC2Norm_nonneg t₀ δ F
    have hs : fC2Norm t₀ δ F^2 ≤ κ^2 := by gcongr
    dsimp [bigM2]; linarith
  have hd := hδ.trans (min_le_left _ _)
  have hd1 : δ ≤ 1 := hd.trans (min_le_left _ _)
  have hdB : δ ≤ min 1 (Real.sqrt (2*bigM2 Λ κ))⁻¹ :=
    le_min hd1 (hd.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hb := Loc4Ball156.loc4Ball hΛ hF2 hM hdB hX
  have hRp : ∀ p ∈ D, loc4R t₀ δ X.1 p ≠ 0 := by
    intro p hp
    have hh := (hb.2.2.2.1 p hp).2.2.1
    linarith
  have nω1 := nw [false] (by simp)
  have nω2 := nw [false,false] (by simp)
  have nφ1 (i : Bool) := np [i] (by simp)
  have nφ2 (i : Bool) := np [false,i] (by simp)
  refine ⟨?_,?_,?_⟩
  · simpa only [add_assoc] using radius_third_of_factors hu (hr.of_le (by norm_num)) hw hl hB hΛl nE nr nω1 nω2 nwtop
  · simpa only [add_assoc] using lapse_second_of_factors hu hw hp hl hB hΛl nE nω1 nω2 nφ1 nφ2 nptop
  · simpa only [add_assoc] using scalar_second_of_factors hu hR hp hRp hl0 hB nQ (nQ₁ false) (nQ₂ false false)
      nR (fun i => nR₁ false i) nRtop nφ1 nφ2 nptop

end CriticalCollapse.C3xH3_200
