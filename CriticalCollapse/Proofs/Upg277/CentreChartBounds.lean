module

public import CriticalCollapse.Proofs.Upg277.CentreInverseUniform
public import CriticalCollapse.Proofs.Upg277.LogGaugeBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4 Loc4b YClass ZClass GtCore148 Core239 Rho260
open GtCt14 Rho254 ReadyD179 C3xCont212 Cxt273
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG(iv), complete actual first inverse chart
(603–608,619–622): MAIN gives the inverse cone
chart, uniformly bounded low jets and slopes, and an affine fourth
supremum and Holder bound. Its low coefficients precede the high
radius size and use only M, alpha and Lambda. -/
theorem c3Upg_centreChart_bounds {Λ α M ρ P : ℝ} {d F : ℝ → ℝ} {X : Triple}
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
    let Q := 2*bigM2 Λ (Inv216.ballRadius α (cE*M))+1
    let c := (15/16:ℝ)
    let B := 1+c⁻¹+Q*c⁻¹^3+Q*c⁻¹^4+3*Q^2*c⁻¹^5
    let U := 2*c⁻¹^5+10*Q^2*c⁻¹^6+15*Q^3*c⁻¹^7
    let J := 10*Q^2*c⁻¹^7+105*Q^3*c⁻¹^8+105*Q^4*c⁻¹^9
    let E := 2*c⁻¹^5*(c⁻¹)^(α-1/2)+60*Q*c⁻¹^7+2*J
    IsIncrDiffeoOn 4 g H (Icc 0 (H δ)) (Icc 0 δ) ∧
    g 0=0 ∧ 0 < H δ ∧ H δ ≤ 2 ∧
    (∀ v ∈ Icc 0 (H δ), (15/17:ℝ) ≤ derivWithin g (Icc 0 (H δ)) v ∧
      derivWithin g (Icc 0 (H δ)) v ≤ (15/17:ℝ)⁻¹) ∧
    (∀ j, 1 ≤ j → j ≤ 3 → ∀ v ∈ Icc 0 (H δ),
      |iteratedDerivWithin j g (Icc 0 (H δ)) v| ≤ B) ∧
    (∀ v ∈ Icc 0 (H δ), |iteratedDerivWithin 4 g (Icc 0 (H δ)) v| ≤ U*(1+P)) ∧
    holderSemi1 (α-1/2) (Icc 0 (H δ)) (iteratedDerivWithin 4 g (Icc 0 (H δ))) ≤
      ENNReal.ofReal (E*(1+P)) := by
  dsimp only
  let δ := rhoC3Delta Λ α M ρ
  let H := fun v => 2*X.1 (v/2,v/2)
  let g := Function.invFunOn H (Icc 0 δ)
  let Q := 2*bigM2 Λ (Inv216.ballRadius α (cE*M))+1
  let c := (15/16:ℝ)
  let B := 1+c⁻¹+Q*c⁻¹^3+Q*c⁻¹^4+3*Q^2*c⁻¹^5
  let U := 2*c⁻¹^5+10*Q^2*c⁻¹^6+15*Q^3*c⁻¹^7
  have hM : 0 ≤ M := yNorm_nonneg.trans hNorm
  have hδ : 0 < δ := (rhoC3_constants_pos (Λ := Λ) hα hM hρ).2.2.1
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (rhoC3_constants_pos (Λ := Λ) hα hM hρ).2.1
  have hc : 0 < c := by norm_num [c]
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith [Inv216.bigM2_ge_four Λ (Inv216.ballRadius α (cE*M))]
  have hQ0 := zero_le_one.trans hQ
  have hP0 : 0 ≤ P := (add_nonneg (fieldOrderNorm_nonneg _ _ _) ENNReal.toReal_nonneg).trans hP
  have hsup : fieldOrderNorm 4 (deltaJ 0 δ) X.1 ≤ P := (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hP
  have hlow := c3Upg_centreCone_low hΛ hα hρ hd hNorm hF hX
  have hH0 : H 0=0 := hlow.1
  have hinv := c3Upg_centreInverse_holder_uniform hΛ hα hρ hd hNorm hF hX hr hz hP
  have hG : IsIncrDiffeoOn 4 H g (Icc 0 δ) (Icc 0 (H δ)) := hinv.1
  have hHd : 0 < H δ := by
    simpa only [hH0] using hG.strictMonoOn (show (0:ℝ) ∈ Icc 0 δ from ⟨le_rfl,hδ.le⟩)
      (show δ ∈ Icc 0 δ from ⟨hδ.le,le_rfl⟩) hδ
  have hHd2 : H δ ≤ 2 := by
    have hh := (convex_Icc (0:ℝ) δ).norm_image_sub_le_of_norm_derivWithin_le
      (hG.contDiffOn.differentiableOn (by norm_num)) (fun v hv => by
        rw [Real.norm_eq_abs,abs_of_pos (hc.trans_le (hlow.2 v hv).1)]
        exact (hlow.2 v hv).2.1) (show (0:ℝ) ∈ Icc 0 δ from ⟨le_rfl,hδ.le⟩)
      (show δ ∈ Icc 0 δ from ⟨hδ.le,le_rfl⟩)
    simp only [hH0,sub_zero,Real.norm_eq_abs,abs_of_pos hδ,abs_of_pos hHd] at hh
    linarith
  have hcap : ∀ v ∈ Icc 0 δ, c ≤ derivWithin H (Icc 0 δ) v ∧
      |iteratedDerivWithin 2 H (Icc 0 δ) v| ≤ Q ∧ |iteratedDerivWithin 3 H (Icc 0 δ) v| ≤ Q := by
    intro v hv
    exact ⟨(hlow.2 v hv).1,(hlow.2 v hv).2.2.1.trans hQ,
      (hlow.2 v hv).2.2.2.trans (by dsimp [Q]; linarith)⟩
  have hG3 : IsIncrDiffeoOn 3 H g (Icc 0 δ) (Icc 0 (H δ)) :=
    { hG with contDiffOn := hG.contDiffOn.of_le (by norm_num)
              contDiffOn_inv := hG.contDiffOn_inv.of_le (by norm_num) }
  have hck := inverse_ckNorm_three_bound hδ hc hG3 hcap
  have hckB : ckNorm 3 (H δ) g ≤ B := hck.trans (by dsimp [B]; linarith)
  have htop : ∀ v ∈ Icc 0 δ, |iteratedDerivWithin 4 H (Icc 0 δ) v| ≤ 2*P := by
    intro v hv
    rw [iteratedDerivWithin_const_mul_field,abs_mul]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left
      ((abs_le_supNorm (hr.comp (by fun_prop) (fun v hv => Inv216.cone_mem hv)) le_rfl hv).trans
        ((B03265.third_cone_top_bound hδ hr).trans hsup)) (by norm_num)
  have hbound := inverse_fourth_bound hδ hHd hc hG
    (fun v hv => ⟨(hcap v hv).1,(hcap v hv).2.1,(hcap v hv).2.2,htop v hv⟩)
  refine ⟨hG.symm,?_,hHd,hHd2,?_,?_,?_,hinv.2⟩
  · simpa only [hH0] using hG.leftInvOn (show (0:ℝ) ∈ Icc 0 δ from ⟨le_rfl,hδ.le⟩)
  · intro v hv
    rw [hG.derivWithin_inv_eq (by norm_num) hv]
    have hh := hlow.2 (g v) (hG.mapsTo_inv hv)
    have hp : 0 < derivWithin H (Icc 0 δ) (g v) := by linarith [hh.1]
    constructor
    · have hi := (inv_le_inv₀ (by norm_num : (0:ℝ) < 17/16) hp).mpr hh.2.1
      norm_num at hi ⊢
      linarith
    · have hi := (inv_le_inv₀ hp (by norm_num : (0:ℝ) < 15/16)).mpr hh.1
      norm_num at hi ⊢
      linarith
  · intro j _ hj v hv
    exact (abs_le_ckNorm (hG.contDiffOn_inv.of_le (by norm_num)) hj hv).trans hckB
  · intro v hv
    apply (hbound v hv).trans
    have h0 : 0 ≤ 10*Q^2*c⁻¹^6+15*Q^3*c⁻¹^7 := by positivity
    have h1 : 0 ≤ 2*c⁻¹^5 := by positivity
    have hh := mul_nonneg h0 hP0
    change c⁻¹^5*(2*P)+10*Q^2*c⁻¹^6+15*Q^3*c⁻¹^7 ≤ U*(1+P)
    dsimp [U]
    nlinarith

end CriticalCollapse.Upg277
