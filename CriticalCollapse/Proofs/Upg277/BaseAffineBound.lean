module

public import CriticalCollapse.Proofs.Upg277.CentreTransport
public import CriticalCollapse.Proofs.Cxt273.UpgradeBase

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4 Loc4b YClass ZClass GtCore148 Core239 Rho260
open GtCt14 Rho254 ReadyD179 C3xCont212 Cxt273 Loc4Tame157 SmallSet2.Unique
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG(iv), actual quantitative base
(619–622): the original development's tracked
sum on min(a,l0) has a uniform affine bound in its Y3 datum norm.
MAIN, the actual inverse chart, both lapse slope terms and comparison
with the original development are supplied internally. -/
theorem c3Upg_base_affine (Λ α M : ℝ) (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
    ∀ (R a : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment 2 Λ R d D Ω r φ → MemY3 α R d → yNorm α R d ≤ M →
      0 < a → a ≤ 2*R → centreTriangle 0 a ⊆ D →
      let t := min a (rhoC3V0 Λ α M)
      c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 t)) (pullbackRhoT φ)+
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 t)) (pullbackRhoT r)+
      c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 t))
        (pullbackRhoT (fun p => Real.log (Ω p))) ≤ ENNReal.ofReal (A+B*y3Norm α R d) := by
  obtain ⟨A0,B0,hA0,hB0,hmain⟩ := c3Upg_centreMain_affine Λ α M hΛ hα hM
  obtain ⟨C,hC,htransport⟩ := c3Upg_centreTransport_affine Λ α M hΛ hα hM
  refine ⟨C*(1+A0),C*B0,by positivity,by positivity,?_⟩
  intro R a d D Ω r φ hdev hd hNorm ha haR hD
  dsimp only
  let δ := rhoC3Delta Λ α M R
  let V := rhoC3VStar Λ α M R
  let t := min a (rhoC3V0 Λ α M)
  let P := A0+B0*y3Norm α R d
  obtain ⟨F,X,hF,hX,hfix,hr,hw,hp,hz,hP⟩ := hmain R d hdev.1 hd hNorm
  let H := fun s => 2*toNullField X.1 (0,s)
  let g := Function.invFunOn H (Icc 0 δ)
  let rm := fun p : ℝ × ℝ => toNullField X.1 (g p.1,g p.2)
  let φm := fun p : ℝ × ℝ => toNullField X.2.2 (g p.1,g p.2)
  let Ωm := fun p : ℝ × ℝ => Real.exp (toNullField X.2.1 (g p.1,g p.2)) /
    (derivWithin H (Icc 0 δ) (g p.1)*derivWithin H (Icc 0 δ) (g p.2))
  have heH : (fun v => 2*X.1 (v/2,v/2))=H := by
    funext v
    simp only [H,toNullField,Function.comp_apply,rhoTMap,sub_zero,add_zero]
  have hc := rhoC3_constants_pos (Λ := Λ) hα hM hdev.1
  have hδ : 0 < δ := hc.2.2.1
  have hsource := c3CtMainRhoExtension_fixedPoint hΛ hα hdev.1 hd hNorm
    hF.1 hF.2.1 hF.2.2.1 hX hfix
  have hreach : V ≤ H δ := hsource.2.2.2.2.1
  have hmodel : IsDevelopment 3 Λ (V/2) d (centreTriangle 0 V) Ωm rm φm := hsource.2.2.2.2.2.2.1
  have hi := c3Upg_centreMain_high_inputs hδ hr hw hp hz hP
  have hRZ : zTop 4 α (deltaJ 0 δ) X.1 < ⊤ := (le_self_add.trans le_self_add).trans_lt hz
  have hchart := c3Upg_centreChart_bounds hΛ hα hdev.1 hd hNorm hF.1 hX hr hRZ hi.2.2.2.2.2.2.2
  rw [heH] at hchart
  have hG : IsIncrDiffeoOn 4 H g (Icc 0 δ) (Icc 0 (H δ)) := hchart.1.symm
  have hHd : 0 < H δ := hchart.2.2.1
  have hH0 : H 0=0 := by
    simpa only [H,toNullField,Function.comp_apply,rhoTMap,sub_zero,add_zero] using (c3Upg_centreCone_low hΛ hα hdev.1 hd hNorm hF.1 hX).1
  have hcore := classUJ_isDoubleNullSolution_three hΛ hδ hX hr hw hp
  have hrc := classUJ_regularCentre hΛ hδ hX
  simp only [zero_add] at hrc
  obtain ⟨_,_,hH,_,_,hfull0,_,_⟩ := C3Gauge.c3G_modelGauge hΛ hδ hcore hrc
  have hfull : IsDoubleNullSolution 3 Λ (centreTriangle 0 (H δ)) Ωm rm φm := by
    change IsIncrDiffeoOn 4 H g (Icc 0 δ) (H '' Icc 0 δ) at hH
    have him := GAb1.diagonalImage_triangle hδ hH
    change IsDoubleNullSolution 3 Λ ((fun p : ℝ × ℝ => (H p.1,H p.2)) '' centreTriangle 0 δ) Ωm rm φm at hfull0
    rw [him] at hfull0
    change IsDoubleNullSolution 3 Λ (centreTriangle (H 0) (H δ)) Ωm rm φm at hfull0
    rw [hH0] at hfull0
    exact hfull0
  let S := rhoTDomain (centreTriangle 0 (H δ))
  let ψ := diagonalGaugeRhoT g
  let W := fun q => (X.2.1 ∘ ψ) q+
    (Real.log (derivWithin g (Icc 0 (H δ)) (q.2-q.1))+
      Real.log (derivWithin g (Icc 0 (H δ)) (q.2+q.1)))
  have hback (f : ℝ × ℝ → ℝ) :
      pullbackRhoT (fun p : ℝ × ℝ => toNullField f (g p.1,g p.2))=f ∘ ψ := by
    funext q
    change f (rhoTMap (g (q.2-q.1),g (q.2+q.1)))=f (diagonalGaugeRhoT g q)
    congr 1
  have hlog : EqOn (pullbackRhoT (fun p => Real.log (Ωm p))) W S := by
    intro q hq
    have hq' : 0 ≤ q.2-q.1 ∧ q.2-q.1 ≤ q.2+q.1 ∧ q.2+q.1 ≤ H δ := hq
    have hu : q.2-q.1 ∈ Icc 0 (H δ) := ⟨hq'.1,hq'.2.1.trans hq'.2.2⟩
    have hv : q.2+q.1 ∈ Icc 0 (H δ) := ⟨hq'.1.trans hq'.2.1,hq'.2.2⟩
    have hd1 := (hG.derivWithin_pos (by norm_num) (hG.mapsTo_inv hu)).ne'
    have hd2 := (hG.derivWithin_pos (by norm_num) (hG.mapsTo_inv hv)).ne'
    have he := congrFun (hback X.2.1) q
    change toNullField X.2.1 (g (q.2-q.1),g (q.2+q.1))=(X.2.1 ∘ ψ) q at he
    change Real.log (Real.exp (toNullField X.2.1 (g (q.2-q.1),g (q.2+q.1))) /
      (derivWithin H (Icc 0 δ) (g (q.2-q.1))*derivWithin H (Icc 0 δ) (g (q.2+q.1))))=W q
    rw [Real.log_div (Real.exp_ne_zero _) (mul_ne_zero hd1 hd2),Real.log_exp,Real.log_mul hd1 hd2,he]
    dsimp only [W]
    rw [hG.derivWithin_inv_eq (by norm_num) hu,hG.derivWithin_inv_eq (by norm_num) hv,
      Real.log_inv,Real.log_inv]
    ring
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hHd)
  have hφC := contDiffOn_pullbackRhoT hfull.2.2.2.2.1
  have hrC := contDiffOn_pullbackRhoT hfull.2.2.2.1
  have hwC := contDiffOn_pullbackRhoT (hfull.2.2.1.log (fun p hp => (hfull.2.2.2.2.2.1 p hp).ne'))
  rw [hback X.2.2] at hφC
  rw [hback X.1] at hrC
  have hWC : ContDiffOn ℝ 3 W S := hwC.congr (fun q hq => (hlog hq).symm)
  have hbound := htransport R P d F X hdev.1 hd hNorm hF.1 hF.2.1 hF.2.2.1 hX hr hw hp hz hP
  rw [heH] at hbound
  have ht : 0 < t := lt_min ha hc.2.2.2.1
  have htV : t ≤ V := le_min (min_le_right _ _) ((min_le_left _ _).trans haR)
  have htH : t ≤ H δ := htV.trans hreach
  have hsmall : centreTriangle 0 t ⊆ centreTriangle 0 (H δ) := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans htH⟩
  have htD : centreTriangle 0 t ⊆ D := fun p hp => hD ⟨hp.1,hp.2.1,hp.2.2.trans (min_le_left _ _)⟩
  have hrest := Rho254.isDevelopment_restrict_triangle hdev ht ((min_le_left _ _).trans haR) htD (fun _ _ => rfl)
  have heq := B03265.c3CtMain_commonTriangle (development_three_to_two hmodel) hrest
  rw [min_eq_right htV] at heq
  have eΩ : EqOn Ω Ωm (centreTriangle 0 t) := fun p hp => (congrArg (fun z => z.2.1) (heq hp)).symm
  have er : EqOn r rm (centreTriangle 0 t) := fun p hp => (congrArg Prod.fst (heq hp)).symm
  have eφ : EqOn φ φm (centreTriangle 0 t) := fun p hp => (congrArg (fun z => z.2.2) (heq hp)).symm
  have hsub : rhoTDomain (centreTriangle 0 t) ⊆ S := fun _ h => hsmall h
  have hQ := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle ht)
  have hφb := weightedSize_mono_congr (α := α) hsub hQ hS hφC
    (fun q hq => (eφ hq).trans (congrFun (hback X.2.2) q))
  have hrb := holderSize_mono_congr (β := α-1/2) hsub hQ hS hrC
    (fun q hq => (er hq).trans (congrFun (hback X.1) q))
  have hwb := holderSize_mono_congr (β := α-1/2) hsub hQ hS hWC
    (fun q hq => (congrArg Real.log (eΩ hq)).trans (hlog (hsub hq)))
  apply (add_le_add (add_le_add hφb hrb) hwb).trans
  apply hbound.trans
  apply ENNReal.ofReal_le_ofReal
  dsimp [P]
  ring_nf
  exact le_rfl

end CriticalCollapse.Upg277
