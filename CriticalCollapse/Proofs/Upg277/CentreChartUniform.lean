module

public import CriticalCollapse.Proofs.Upg277.CentreChartBounds

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4 Loc4b YClass ZClass GtCore148 Core239 Rho260
open GtCt14 Rho254 ReadyD179 C3xCont212 Cxt273
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG(iv), uniformly quantified actual first chart
(603–608,619–622): the low jets, slopes, fourth
supremum and Holder size, and the additive logarithmic third size
all have coefficients chosen before the radius, datum and high norm. -/
theorem c3Upg_centreChart_uniform (Λ α M : ℝ) (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) :
    ∃ B U E J : ℝ, 1 ≤ B ∧ 0 ≤ U ∧ 0 ≤ E ∧ 0 ≤ J ∧
    ∀ (ρ P : ℝ) (d F : ℝ → ℝ) (X : Triple),
      0 < ρ → MemY3 α ρ d → yNorm α ρ d ≤ M →
      F ∈ traceBall (α-1/2) (rhoC3Delta Λ α M ρ) (Inv216.ballRadius α (cE*M)) (d 0) →
      X ∈ classUJ Λ F 0 (rhoC3Delta Λ α M ρ) →
      ContDiffOn ℝ 4 X.1 (deltaJ 0 (rhoC3Delta Λ α M ρ)) →
      zTop 4 α (deltaJ 0 (rhoC3Delta Λ α M ρ)) X.1 < ⊤ →
      fieldOrderNorm 4 (deltaJ 0 (rhoC3Delta Λ α M ρ)) X.1+
        (zTop 4 α (deltaJ 0 (rhoC3Delta Λ α M ρ)) X.1).toReal ≤ P →
      let δ := rhoC3Delta Λ α M ρ
      let H := fun v => 2*X.1 (v/2,v/2)
      let g := Function.invFunOn H (Icc 0 δ)
      let I := Icc 0 (H δ)
      IsIncrDiffeoOn 4 g H I (Icc 0 δ) ∧ g 0=0 ∧ 0 < H δ ∧ H δ ≤ 2 ∧
      (∀ v ∈ I, (15/17:ℝ) ≤ derivWithin g I v ∧ derivWithin g I v ≤ (15/17:ℝ)⁻¹) ∧
      (∀ j, 1 ≤ j → j ≤ 3 → ∀ v ∈ I, |iteratedDerivWithin j g I v| ≤ B) ∧
      (∀ v ∈ I, |iteratedDerivWithin 4 g I v| ≤ U*(1+P)) ∧
      holderSemi1 (α-1/2) I (iteratedDerivWithin 4 g I) ≤ ENNReal.ofReal (E*(1+P)) ∧
      ContDiffOn ℝ 3 (fun v => Real.log (derivWithin g I v)) I ∧
      holderSemi1 (α-1/2) I
        (iteratedDerivWithin 3 (fun v => Real.log (derivWithin g I v)) I) ≤ ENNReal.ofReal (J*(1+P)) := by
  let Q := 2*bigM2 Λ (Inv216.ballRadius α (cE*M))+1
  let c := (15/16:ℝ)
  let B := 1+c⁻¹+Q*c⁻¹^3+Q*c⁻¹^4+3*Q^2*c⁻¹^5
  let U := 2*c⁻¹^5+10*Q^2*c⁻¹^6+15*Q^3*c⁻¹^7
  let J0 := 10*Q^2*c⁻¹^7+105*Q^3*c⁻¹^8+105*Q^4*c⁻¹^9
  let E := 2*c⁻¹^5*(c⁻¹)^(α-1/2)+60*Q*c⁻¹^7+2*J0
  let s := (15/17:ℝ)
  let J := s⁻¹*E+2*(4*B*U*s⁻¹^2+3*B^2*s⁻¹^2+12*B^3*s⁻¹^3+6*B^4*s⁻¹^4)
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith [Inv216.bigM2_ge_four Λ (Inv216.ballRadius α (cE*M))]
  have hQ0 := zero_le_one.trans hQ
  have hc : 0 < c := by norm_num [c]
  have hs : 0 < s := by norm_num [s]
  have hB : 1 ≤ B := by
    have h0 : 0 ≤ c⁻¹+Q*c⁻¹^3+Q*c⁻¹^4+3*Q^2*c⁻¹^5 := by positivity
    dsimp [B]; linarith
  have hB0 := zero_le_one.trans hB
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hE : 0 ≤ E := by dsimp [E,J0]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨B,U,E,J,hB,hU,hE,hJ,?_⟩
  intro ρ P d F X hρ hd hNorm hF hX hr hz hP
  dsimp only
  let δ := rhoC3Delta Λ α M ρ
  let H := fun v => 2*X.1 (v/2,v/2)
  let g := Function.invFunOn H (Icc 0 δ)
  let I := Icc 0 (H δ)
  have hh := c3Upg_centreChart_bounds hΛ hα hρ hd hNorm hF hX hr hz hP
  have hP0 : 0 ≤ P := (add_nonneg (fieldOrderNorm_nonneg _ _ _) ENNReal.toReal_nonneg).trans hP
  have hlog : ContDiffOn ℝ 3 (fun v => Real.log (derivWithin g I v)) I :=
    (hh.1.contDiffOn.derivWithin (uniqueDiffOn_Icc hh.2.2.1) (by norm_num)).log
      (fun v hv => (hs.trans_le (hh.2.2.2.2.1 v hv).1).ne')
  have hcap : ∀ v ∈ I, s ≤ derivWithin g I v ∧
      |iteratedDerivWithin 2 g I v| ≤ B ∧ |iteratedDerivWithin 3 g I v| ≤ B ∧
      |iteratedDerivWithin 4 g I v| ≤ U*(1+P) := fun v hv =>
    ⟨(hh.2.2.2.2.1 v hv).1,hh.2.2.2.2.2.1 2 (by norm_num) (by norm_num) v hv,
      hh.2.2.2.2.2.1 3 (by norm_num) le_rfl v hv,hh.2.2.2.2.2.2.1 v hv⟩
  have hbound := c3Upg_logGauge_third_holder_le hh.2.2.1 hs
    (show 0 ≤ α-1/2 ∧ α-1/2 ≤ 1 by constructor <;> linarith [hα.1,hα.2])
    hB0 (by positivity : 0 ≤ U*(1+P)) (by positivity : 0 ≤ E*(1+P))
    hh.1.contDiffOn hcap hh.2.2.2.2.2.2.2
  have hpw : (H δ)^(1-(α-1/2)) ≤ 2 := by
    calc _ ≤ (2:ℝ)^(1-(α-1/2)) := Real.rpow_le_rpow hh.2.2.1.le hh.2.2.2.1 (by linarith only [hα.2])
         _ ≤ (2:ℝ)^1 := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hα.1])
         _ = 2 := Real.rpow_one _
  refine ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2.1,
    hh.2.2.2.2.2.2.1,hh.2.2.2.2.2.2.2,hlog,hbound.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hrest : 0 ≤ 3*B^2*s⁻¹^2+12*B^3*s⁻¹^3+6*B^4*s⁻¹^4 := by positivity
  calc _ ≤ s⁻¹*(E*(1+P))+(4*B*(U*(1+P))*s⁻¹^2+3*B^2*s⁻¹^2+
        12*B^3*s⁻¹^3+6*B^4*s⁻¹^4)*2 := by gcongr
       _ ≤ J*(1+P) := by
         apply sub_nonneg.mp
         convert mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hrest) hP0 using 1
         dsimp [J]
         ring

end CriticalCollapse.Upg277
