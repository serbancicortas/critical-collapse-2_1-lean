module

public import CriticalCollapse.Proofs.Upg277.CentreConeLowBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4 Loc4b YClass ZClass GtCore148 Core239 Rho260
open GtCt14 Rho254 ReadyD179 C3xCont212
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG(iv), actual first inverse gauge estimate
(603–604,619–622): MAIN invariance supplies every
low chart cap and the actual inverse diffeomorphism. The inverse
fourth Holder cap is affine in the actual centre-gauge radius top
supremum plus tracked size; all coefficients use only M, alpha and
Lambda, independently of the datum's Y3 norm and radius. -/
theorem c3Upg_centreInverse_holder_uniform {Λ α M ρ P : ℝ} {d F : ℝ → ℝ} {X : Triple}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (hρ : 0 < ρ)
    (hd : MemY3 α ρ d) (hNorm : yNorm α ρ d ≤ M)
    (hF : F ∈ traceBall (α-1/2) (rhoC3Delta Λ α M ρ) (Inv216.ballRadius α (cE*M)) (d 0))
    (hX : X ∈ classUJ Λ F 0 (rhoC3Delta Λ α M ρ))
    (hr : ContDiffOn ℝ 4 X.1 (deltaJ 0 (rhoC3Delta Λ α M ρ)))
    (hz : zTop 4 α (deltaJ 0 (rhoC3Delta Λ α M ρ)) X.1 < ⊤)
    (hP : fieldOrderNorm 4 (deltaJ 0 (rhoC3Delta Λ α M ρ)) X.1+
      (zTop 4 α (deltaJ 0 (rhoC3Delta Λ α M ρ)) X.1).toReal ≤ P) :
    let δ := rhoC3Delta Λ α M ρ
    let H := fun v => 2*X.1 (v/2,v/2)
    let g := Function.invFunOn H (Icc 0 δ)
    let B := 2*bigM2 Λ (Inv216.ballRadius α (cE*M))+1
    let c := (15/16:ℝ)
    let J := 10*B^2*c⁻¹^7+105*B^3*c⁻¹^8+105*B^4*c⁻¹^9
    let A := 2*c⁻¹^5*(c⁻¹)^(α-1/2)+60*B*c⁻¹^7+2*J
    IsIncrDiffeoOn 4 H g (Icc 0 δ) (Icc 0 (H δ)) ∧
      holderSemi1 (α-1/2) (Icc 0 (H δ)) (iteratedDerivWithin 4 g (Icc 0 (H δ))) ≤
        ENNReal.ofReal (A*(1+P)) := by
  dsimp only
  let δ := rhoC3Delta Λ α M ρ
  let H := fun v => 2*X.1 (v/2,v/2)
  let g := Function.invFunOn H (Icc 0 δ)
  let B := 2*bigM2 Λ (Inv216.ballRadius α (cE*M))+1
  let c := (15/16:ℝ)
  let J := 10*B^2*c⁻¹^7+105*B^3*c⁻¹^8+105*B^4*c⁻¹^9
  have hM : 0 ≤ M := yNorm_nonneg.trans hNorm
  have hδ : 0 < δ := (rhoC3_constants_pos (Λ := Λ) hα hM hρ).2.2.1
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (rhoC3_constants_pos (Λ := Λ) hα hM hρ).2.1
  have hc : 0 < c := by norm_num [c]
  have hB : 1 ≤ B := by
    dsimp [B]
    linarith [Inv216.bigM2_ge_four Λ (Inv216.ballRadius α (cE*M))]
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hlow := c3Upg_centreCone_low hΛ hα hρ hd hNorm hF hX
  have hH0 : H 0=0 := hlow.1
  have hHc : ContDiffOn ℝ 4 H (Icc 0 δ) := contDiffOn_const.mul
    (hr.comp (by fun_prop) (fun v hv => Inv216.cone_mem hv))
  have hmono := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    (show (Icc (0:ℝ) δ).Nontrivial from ⟨0,⟨le_rfl,hδ.le⟩,δ,⟨hδ.le,le_rfl⟩,hδ.ne⟩)
    hHc (by norm_num) (fun v hv => hc.trans_le (hlow.2 v hv).1)
  have himage : H '' Icc (0:ℝ) δ=Icc 0 (H δ) := by
    simpa only [hH0] using hHc.continuousOn.image_Icc_of_monotoneOn hδ.le hmono.strictMonoOn.monotoneOn
  have hG : IsIncrDiffeoOn 4 H g (Icc 0 δ) (Icc 0 (H δ)) := by simpa only [himage] using hmono
  have hHd : 0 < H δ := by
    simpa only [hH0] using hG.strictMonoOn (show (0:ℝ) ∈ Icc 0 δ from ⟨le_rfl,hδ.le⟩)
      (show δ ∈ Icc 0 δ from ⟨hδ.le,le_rfl⟩) hδ
  have hHd2 : H δ ≤ 2 := by
    have hh := (convex_Icc (0:ℝ) δ).norm_image_sub_le_of_norm_derivWithin_le
      (hHc.differentiableOn (by norm_num)) (fun v hv => by
        rw [Real.norm_eq_abs,abs_of_pos (hc.trans_le (hlow.2 v hv).1)]
        exact (hlow.2 v hv).2.1) (show (0:ℝ) ∈ Icc 0 δ from ⟨le_rfl,hδ.le⟩)
      (show δ ∈ Icc 0 δ from ⟨hδ.le,le_rfl⟩)
    simp only [hH0,sub_zero,Real.norm_eq_abs,abs_of_pos hδ,abs_of_pos hHd] at hh
    linarith
  have hLow : ∀ v ∈ Icc 0 δ,
      c ≤ derivWithin H (Icc 0 δ) v ∧
      |iteratedDerivWithin 2 H (Icc 0 δ) v| ≤ B ∧ |iteratedDerivWithin 3 H (Icc 0 δ) v| ≤ B := by
    intro v hv
    exact ⟨(hlow.2 v hv).1,(hlow.2 v hv).2.2.1.trans hB,
      (hlow.2 v hv).2.2.2.trans (by dsimp [B]; linarith)⟩
  have hp0 : 0 ≤ P := (add_nonneg (fieldOrderNorm_nonneg _ _ _) ENNReal.toReal_nonneg).trans hP
  have hsup : fieldOrderNorm 4 (deltaJ 0 δ) X.1 ≤ P := (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hP
  have hsemi : (zTop 4 α (deltaJ 0 δ) X.1).toReal ≤ P :=
    (le_add_of_nonneg_left (fieldOrderNorm_nonneg _ _ _)).trans hP
  have hh := c3Upg_coneGauge_inverse_fourth_holder_le hδ hHd hc ⟨hα.1.le,hα.2.le⟩ hr hz hG hLow
  refine ⟨hG,hh.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hpow : (H δ)^(1-(α-1/2)) ≤ 2 := by
    calc _ ≤ (2:ℝ)^(1-(α-1/2)) := Real.rpow_le_rpow hHd.le hHd2 (by linarith only [hα.2])
      _ ≤ (2:ℝ)^1 := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hα.1])
      _ = 2 := Real.rpow_one _
  let K := 2*c⁻¹^5*(c⁻¹)^(α-1/2)+60*B*c⁻¹^7
  have hK : 0 ≤ K := by dsimp [K]; positivity
  calc
    _ ≤ c⁻¹^5*(2*P*(c⁻¹)^(α-1/2))+(15*B*c⁻¹^7*(2*P)+J)*2 := by
      rw [show 15*B*c⁻¹^7*(2*fieldOrderNorm 4 (deltaJ 0 δ) X.1)+10*B^2*c⁻¹^7+
          105*B^3*c⁻¹^8+105*B^4*c⁻¹^9 =
        15*B*c⁻¹^7*(2*fieldOrderNorm 4 (deltaJ 0 δ) X.1)+J by dsimp [J]; ring]
      gcongr
    _ = K*P+2*J := by dsimp [K]; ring
    _ ≤ K*(1+P)+(2*J)*(1+P) := add_le_add
      (mul_le_mul_of_nonneg_left (by linarith) hK)
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ 1+P by linarith) (by positivity : 0 ≤ 2*J))
    _ = _ := by dsimp [K]; ring

end CriticalCollapse.Upg277
