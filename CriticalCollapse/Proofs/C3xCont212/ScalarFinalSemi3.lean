module

public import CriticalCollapse.Proofs.C3xCont212.ScalarSemi3

@[expose] public section
namespace CriticalCollapse.C3xCont212
open Set Loc4 Loc4b GtCt14 Flat ZClass ReadyD179 Loc4Tame157 Znorm186 Abel
open Loc4Thm171 Loc4Inv163 SmallSet2.Unique
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-X, Hölder portion of the scalar correction: after the T3-star absorption, S[N] has the exact affine
source Hölder bound. This is proved on the admissible witness. -/
theorem c3x_scalarCorrectionSemi {Λ α t₀ δ : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 3 F (Icc t₀ (t₀+δ)))
    (hFH : holderSemi1 (α-1/2) (Icc t₀ (t₀+δ))
      (iteratedDerivWithin 3 F (Icc t₀ (t₀+δ))) < ⊤)
    (hwidth : δ ≤ delta3X Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F))
    (hball : X ∈ gtCt14Ball Λ t₀ δ F (bigM2 Λ (kappa2 t₀ δ F)))
    (hclass : X ∈ classUJ Λ F t₀ δ) :
    fieldCombinedSemi 3 (α-1/2) α (deltaJ t₀ δ)
        (sideS (scalarSource t₀ δ X)) ≤
      δ^(1-(α-1/2)) *
        (12*(8*bigL2 Λ (kappa2 t₀ δ F)*
          tThreeStar Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
            (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F)+
          400*bigL2 Λ (kappa2 t₀ δ F)^4)+
         648*smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)^2*
          (smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)+
            4*tThreeStar Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
              (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F))) := by
  let D := deltaJ t₀ δ
  let L := bigL2 Λ (kappa2 t₀ δ F)
  let l := smallL3 Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
  let T := topTripleNorm 3 D X
  let Z := (zThree α D X).toReal
  let Tstar := tThreeStar Λ α (kappa2 t₀ δ F) (etaJ t₀ δ α 2 F)
    (kappa3 t₀ δ F) (etaJ t₀ δ α 3 F)
  let d := δ^(1-(α-1/2))
  obtain ⟨hr,hw,hp,hz3,hz2⟩ := c3x_regular hΛ hα hα1 hδ hF hFH hwidth X hclass
  have ht := c3x_topBound hΛ hα hα1 hδ hF hFH hwidth X hclass
  have hT0 : 0 ≤ T := topTripleNorm_nonneg _ _ _
  have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
  have hT : T ≤ Tstar := by dsimp [Tstar,T,Z] at ht ⊢; linarith
  have hZ : Z ≤ Tstar := by dsimp [Tstar,T,Z] at ht ⊢; linarith
  have hTstar0 : 0 ≤ Tstar := le_trans hT0 hT
  have hL : 0 ≤ L := by dsimp [L,bigL2,bigM2]; positivity
  have hl : 0 ≤ l := by
    have hκ : 1 ≤ kappa2 t₀ δ F := le_max_left _ _
    have hη : 0 ≤ etaJ t₀ δ α 2 F := ENNReal.toReal_nonneg
    obtain ⟨h16,_,_⟩ := C3xH3_200.smallL3_bounds (Λ := Λ) hκ hα1 hη
    dsimp [l]
    linarith
  have hd : 0 ≤ d := Real.rpow_nonneg hδ.le _
  have hU : 8*L*T+400*L^4 ≤ 8*L*Tstar+400*L^4 := by
    nlinarith [mul_le_mul_of_nonneg_left hT (by positivity : 0 ≤ 8*L)]
  have hB : l+T+3*Z ≤ l+4*Tstar := by linarith
  have hactual := c3x_scalarThirdSemi hΛ hα hα1 hδ hF hwidth hball hr hw hp hz2 hz3
  have hC0 : 0 ≤ d*(12*(8*L*Tstar+400*L^4)+648*l^2*(l+4*Tstar)) := by positivity
  have hineq : d*(12*(8*L*T+400*L^4)+648*l^2*(l+T+3*Z)) ≤
      d*(12*(8*L*Tstar+400*L^4)+648*l^2*(l+4*Tstar)) := by
    apply mul_le_mul_of_nonneg_left _ hd
    nlinarith [mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 648*l^2)]
  have hz : zTop 3 α D (sideS (scalarSource t₀ δ X)) ≤
      ENNReal.ofReal (d*(12*(8*L*Tstar+400*L^4)+648*l^2*(l+4*Tstar))) :=
    hactual.trans (ENNReal.ofReal_le_ofReal (by simpa only [D,L,l,T,Z,Tstar,d] using hineq))
  have hreg : ContDiffOn ℝ 3 (sideS (scalarSource t₀ δ X)) D := by
    have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀+δ)) := hF.of_le (by norm_num)
    have hκF : fC2Norm t₀ δ F ≤ kappa2 t₀ δ F := le_max_right _ _
    have hM : 4*(1+|Λ|+fC2Norm t₀ δ F^2) ≤ bigM2 Λ (kappa2 t₀ δ F) := by
      have hκ0 : 0 ≤ kappa2 t₀ δ F := le_trans (by norm_num) (le_max_left _ _)
      have hf0 := fC2Norm_nonneg t₀ δ F
      have hsq : fC2Norm t₀ δ F^2 ≤ kappa2 t₀ δ F^2 := by nlinarith [le_max_right (1:ℝ) (fC2Norm t₀ δ F)]
      dsimp [bigM2]
      linarith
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
    have hN := (loc4Tame_sourcesRegular (Λ := Λ) hδ (m := 3) le_rfl hr hw hp hRp).2.2
    exact SmallSet2.loc4S_regularity hδ (m := 3) (by norm_num) hN
  exact (fieldSemis_le_zTop (uniqueDiffOn_deltaJ t₀ hδ) hreg hC0 hz).2.2

end CriticalCollapse.C3xCont212
