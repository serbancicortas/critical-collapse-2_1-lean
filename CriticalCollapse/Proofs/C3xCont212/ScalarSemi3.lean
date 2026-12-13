module

public import CriticalCollapse.Proofs.C3xCont212.Quant3
public import CriticalCollapse.Proofs.C3xH3_200.Smoothed
public import CriticalCollapse.Proofs.Znorm186.UnsmoothedH3
public import CriticalCollapse.Proofs.Znorm186.H3Operators

@[expose] public section
namespace CriticalCollapse.C3xCont212
open Set Loc4 Loc4b GtCt14 Flat ZClass ReadyD179 Loc4Tame157 Abel
open Loc4Thm171 Loc4Inv163 Znorm186 SmallSet2.Unique
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-X, scalar-correction Hölder step:
the third-order joint Hölder maximum of S[N] has the source small factor.
This is an intermediate estimate on the actual admissible ball. -/
theorem c3x_scalarThirdSemi {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hwidth : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))
    (hball : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hr : ContDiffOn ℝ 4 X.1 (deltaJ t₀ δ))
    (hw : ContDiffOn ℝ 3 X.2.1 (deltaJ t₀ δ))
    (hp : ContDiffOn ℝ 3 X.2.2 (deltaJ t₀ δ))
    (hz2 : zTwo α (deltaJ t₀ δ) X ≤
      ENNReal.ofReal (z2Star Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)))
    (hz3 : zThree α (deltaJ t₀ δ) X < ⊤) :
    zTop 3 α (deltaJ t₀ δ) (sideS (scalarSource t₀ δ X)) ≤
      ENNReal.ofReal (δ^(1-(α-1/2)) *
        (12*(8*bigL2 Λ (kappa2 t₀ δ F)*topTripleNorm 3 (deltaJ t₀ δ) X+
          400*bigL2 Λ (kappa2 t₀ δ F)^4) +
          648*smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)^2*
          (smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)+
            topTripleNorm 3 (deltaJ t₀ δ) X+3*(zThree α (deltaJ t₀ δ) X).toReal))) := by
  let D := deltaJ t₀ δ
  let L := bigL2 Λ (kappa2 t₀ δ F)
  let l := smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
  let T := topTripleNorm 3 D X
  let Z := (zThree α D X).toReal
  let U := 8*L*T+400*L^4
  let d := δ^(1-(α-1/2))
  have hL : 0 ≤ L := by dsimp [L,bigL2,bigM2]; positivity
  have hl : 0 ≤ l := by
    have hκ1 : 1 ≤ kappa2 t₀ δ F := le_max_left _ _
    have hη : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
    obtain ⟨h16,_,_⟩ := C3xH3_200.smallL3_bounds (Λ := Λ) hκ1 hα1 hη
    dsimp [l]
    linarith
  have hT : 0 ≤ T := topTripleNorm_nonneg _ _ _
  have hZ : 0 ≤ Z := ENNReal.toReal_nonneg
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hd : 0 ≤ d := Real.rpow_nonneg hδ.le _
  have hB : 0 ≤ l+T+3*Z := by positivity
  have hz3' : zThree α D X ≤ ENNReal.ofReal Z := by
    rw [ENNReal.ofReal_toReal hz3.ne]
  have hsrc := c3xH3_sourceOrderBounds hΛ hδ hF hwidth hball hr hw hp
  have huns := c3xH3_unsmoothed hΛ hα hα1 hδ hF hwidth hball hr hw hp
  have hsm := C3xH3_200.c3xH3_smoothedSources hΛ hα hα1 hδ hF hwidth hball
    hr hw hp hz2 hZ hz3'
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)) := hF.of_le (by norm_num)
  have hκF : fC2Norm t₀ δ F ≤ kappa2 t₀ δ F := le_max_right _ _
  have hM : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ bigM2 Λ (kappa2 t₀ δ F) := by
    have hh := fC2Norm_nonneg t₀ δ F
    dsimp [bigM2]
    nlinarith
  have hdB : δ ≤ min 1 (Real.sqrt (2*bigM2 Λ (kappa2 t₀ δ F)))⁻¹ := by
    unfold delta3X deltaH2 at hwidth
    exact le_min (hwidth.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hwidth.trans ((min_le_left _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))))
  have hb := Loc4Ball156.loc4Ball hΛ hF2 hM hdB hball
  have hRp : ∀ p ∈ D, 0 < loc4R t₀ δ X.1 p := by
    intro p hp'
    have hh := (hb.2.2.2.1 p hp').2.2.1
    linarith
  obtain ⟨_,_,hN⟩ := loc4Tame_sourcesRegular (Λ := Λ) hδ (m := 3) le_rfl hr hw hp hRp
  have hd1 : δ ≤ 1 := hdB.trans (min_le_left _ _)
  have hfin : zNorm α D (partialV D (partialV D (scalarSource t₀ δ X))) < ⊤ :=
    lt_of_le_of_lt (by simpa only [pd, Bool.false_eq_true, ite_false] using hsm.2.2) ENNReal.ofReal_lt_top
  have hS : ∀ j : Bool, zSemi α D (pd D j (scalarSource t₀ δ X)) ≤
      ENNReal.ofReal (3*d*U) := by
    intro j
    simpa only [D,d,U,L,T] using huns.2.2 j
  have hsemi := scalar_third_semi hδ hd1 hα hα1 hN hfin hS
  have hsm' : zNorm α D (partialV D (partialV D (scalarSource t₀ δ X))) ≤
      ENNReal.ofReal (18*l^2*(l+T+3*Z)) := by
    simpa only [D,l,T,Z,pd,Bool.false_eq_true,ite_false] using hsm.2.2
  have hbound : zTop 3 α D (sideS (scalarSource t₀ δ X)) ≤
      4*(ENNReal.ofReal (3*d*U)+ENNReal.ofReal (9*d)*
        ENNReal.ofReal (18*l^2*(l+T+3*Z))) := by
    exact hsemi.trans (by gcongr)
  refine hbound.trans ?_
  rw [← ENNReal.ofReal_mul (show 0 ≤ 9*d by positivity),
    ← ENNReal.ofReal_add (show 0 ≤ 3*d*U by positivity)
      (show 0 ≤ 9*d*(18*l^2*(l+T+3*Z)) by positivity),
    show (4:ENNReal) = ENNReal.ofReal (4:ℝ) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [D,L,l,T,Z,U,d]
  exact le_of_eq (by ring)

end CriticalCollapse.C3xCont212
