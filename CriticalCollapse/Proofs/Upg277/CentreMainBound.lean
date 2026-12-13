module

public import CriticalCollapse.Proofs.B03265.ThirdOwner

@[expose] public section
namespace CriticalCollapse.Upg277
open Set YClass Gt18L2 Rho254 GtCt14 GtCore148 Core239 Rho260 ReadyD179 C3xCont212 B03265
open Loc4 Loc4b Loc4Tame157 Flat Abel ZClass CentreExt DoubleNull
open SmallSet2.Unique
open _root_.CriticalCollapse.Inv

/-- Graph node C3-UPG(iv), quantitative MAIN/base in its centre gauge
(603–608,619–622): the actual C3-MAIN fixed point
has a top bound affine in the input Y3 norm. Both coefficients precede
the datum and radius and use only the second-order cap, alpha and Lambda.
The model-gauge conversion remains a separate quantitative step. -/
theorem c3Upg_centreMain_affine (Λ α M : ℝ) (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ (ρ : ℝ) (d : ℝ → ℝ), 0 < ρ → MemY3 α ρ d → yNorm α ρ d ≤ M →
      let δ := rhoC3Delta Λ α M ρ
      let K := Inv216.ballRadius α (cE*M)
      ∃ (F : ℝ → ℝ) (X : Triple),
        F ∈ thirdTraceBall (α-1/2) δ K (thirdRadius Λ α M (y3Norm α ρ d)) (d 0) ∧
        X ∈ classUJ Λ F 0 δ ∧
        EqOn F (abelInverse δ (fun v => ext3 (rhoHat ρ) d (centreConeRadius X v)-
          centreCorrection δ X v)) (Icc 0 δ) ∧
        ContDiffOn ℝ 4 X.1 (deltaJ 0 δ) ∧
        ContDiffOn ℝ 3 X.2.1 (deltaJ 0 δ) ∧ ContDiffOn ℝ 3 X.2.2 (deltaJ 0 δ) ∧
        zThree α (deltaJ 0 δ) X < ⊤ ∧
        topTripleNorm 3 (deltaJ 0 δ) X+(zThree α (deltaJ 0 δ) X).toReal ≤ A+B*y3Norm α ρ d := by
  let K := Inv216.ballRadius α (cE*M)
  let T0 := rhoC3T0 Λ α K
  let T1 := rhoC3T1 α K
  let Q := 2*c3Ab3CA α*thirdCompositionConstant Λ α M*cE
  let A := |T0|+|T1|
  let B := |T1| * |Q|
  refine ⟨A,B,by dsimp [A]; positivity,by dsimp [B]; positivity,?_⟩
  intro ρ d hρ hd hNorm
  dsimp only
  let δ := rhoC3Delta Λ α M ρ
  let P := y3Norm α ρ d
  let R3 := thirdRadius Λ α M P
  have hP : 0 ≤ P := y3Norm_nonneg
  have hR3 : 1 ≤ R3 := (thirdRadius_bounds hα hP).1
  obtain ⟨hδ,F,X,hF,hX,hfix,_⟩ := c3CtMainRouteBanach_trace Λ α M hΛ hα P ρ d hρ hd hNorm le_rfl
  obtain ⟨hκ,hη,hr,hw,hp,hz,hTop,_⟩ := c3CtMainRhoExtension_estimates hΛ hα hM
    le_rfl hδ le_rfl hF.1 hF.2.1 hF.2.2.1 hX
  have hK : 1 ≤ K := Inv216.ballRadius_ge_one hα.1 (mul_nonneg (by norm_num [cE]) hM)
  have hq0 : 0 ≤ kappa3 0 δ F := zero_le_one.trans
    ((le_max_left _ _ : (1:ℝ) ≤ kappa2 0 δ F).trans (le_max_left _ _))
  have hs0 : 0 ≤ etaJ 0 δ α 3 F := ENNReal.toReal_nonneg
  have hsizes := third_trace_sizes hR3 hF.2.1 hF.2.2.1 hF.2.2.2
  have hmono := (thirdConstants_mono (Λ := Λ) hα.2
    (zero_le_one.trans (le_max_left _ _ : (1:ℝ) ≤ kappa2 0 δ F)) hκ
    ENNReal.toReal_nonneg hη hq0 hs0).1
  have haff := (thirdConstants_affine_bound (Λ := Λ) hα.2 (zero_le_one.trans hK)
    hq0 hsizes.1 hs0 hsizes.2).1
  have hRbound : R3 ≤ |Q| * P+1 := by
    change Q*P+1 ≤ |Q| * P+1
    have hh := mul_le_mul_of_nonneg_right (le_abs_self Q) hP
    linarith
  have hnum : T0+T1*R3 ≤ A+B*P := by
    calc T0+T1*R3 ≤ |T0|+|T1| * R3 := add_le_add (le_abs_self _) (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
      _ ≤ |T0|+|T1| * (|Q| * P+1) := by
        have hh := mul_le_mul_of_nonneg_left hRbound (abs_nonneg T1)
        linarith
      _ = A+B*P := by dsimp [A,B]; ring
  exact ⟨F,X,hF,hX,hfix,hr,hw,hp,hz,(hTop.trans (hmono.trans haff)).trans hnum⟩

end CriticalCollapse.Upg277
