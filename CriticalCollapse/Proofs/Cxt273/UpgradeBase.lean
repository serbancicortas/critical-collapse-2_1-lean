module

public import CriticalCollapse.Proofs.Cxt273.ConeFourth
public import CriticalCollapse.Proofs.Cxt273.ModelTracked
public import CriticalCollapse.Proofs.Cxt273.TrackedRestriction
public import CriticalCollapse.Proofs.B03265.ThirdOwner

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt YClass DoubleNull Loc4 Loc4b GtCt14 Core239 Rho260 ReadyD179
open SmallSet2.Unique ZClass
open scoped ENNReal

/-- Graph node C3-UPG#base: the free initial
width is fixed before the datum, its third-order norm and the fields.
The actual C2 development has classical C3 regularity and all three
finite tracked quantities on the exact closed base triangle. -/
theorem c3Upg_base (Λ α R M : ℝ) (hΛ : Λ < 0)
    (hα : 1/2 < α ∧ α < 1) (hR : 0 < R) (hM : 0 ≤ M) :
    let l0 := rhoC3V0 Λ α M
    0 < l0 ∧
    ∀ (d : ℝ → ℝ), MemY3 α R d → yNorm α R d ≤ M →
    ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment 2 Λ R d D Ω r φ →
    ∀ a : ℝ, 0 < a → a ≤ 2*R → centreTriangle 0 a ⊆ D →
      let τ0 := min a l0
      ContDiffOn ℝ 3 Ω (centreTriangle 0 τ0) ∧
      ContDiffOn ℝ 4 r (centreTriangle 0 τ0) ∧
      ContDiffOn ℝ 3 φ (centreTriangle 0 τ0) ∧
      c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 τ0)) (pullbackRhoT φ) < ⊤ ∧
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 τ0)) (pullbackRhoT r) < ⊤ ∧
      c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 τ0))
        (pullbackRhoT (fun p => Real.log (Ω p))) < ⊤ := by
  dsimp only
  have hc := rhoC3_constants_pos (Λ := Λ) hα hM hR
  refine ⟨hc.2.2.2.1,?_⟩
  intro d hd hNorm D Ω r φ hdev a ha haR hD
  obtain ⟨_,hV,_,_,F,X,hF,hX,_,hreach,hH4,hmodel,_,_,_,_,_,_,_,hagree⟩ :=
    B03265.c3CtMain Λ α M hΛ hα (y3Norm α R d) R d hR hd hNorm le_rfl
  let δ := rhoC3Delta Λ α M R
  let V := rhoC3VStar Λ α M R
  let H := fun s => 2*toNullField X.1 (0,s)
  let g := Function.invFunOn H (Icc 0 δ)
  let Ωc := fun p : ℝ × ℝ => Real.exp (toNullField X.2.1 p)
  let rc := toNullField X.1
  let φc := toNullField X.2.2
  let rm := fun p : ℝ × ℝ => rc (g p.1,g p.2)
  let φm := fun p : ℝ × ℝ => φc (g p.1,g p.2)
  let Ωm := fun p : ℝ × ℝ => Ωc (g p.1,g p.2) /
    (derivWithin H (Icc 0 δ) (g p.1)*derivWithin H (Icc 0 δ) (g p.2))
  have hδ : 0 < δ := hc.2.2.1
  obtain ⟨_,_,hr,hw,hp,hz,_⟩ := c3CtMainRhoExtension_estimates hΛ hα hM
    (show δ ≤ rhoC3Delta Λ α M R from le_rfl) hδ le_rfl hF.1 hF.2.1 hF.2.2.1 hX
  have hcore := classUJ_isDoubleNullSolution_three hΛ hδ hX hr hw hp
  have hrc := classUJ_regularCentre hΛ hδ hX
  simp only [zero_add] at hrc
  obtain ⟨_,_,hH,hH0,_,hmodelFull,_,_⟩ := C3Gauge.c3G_modelGauge hΛ hδ hcore hrc
  change IsIncrDiffeoOn 4 H g (Icc 0 δ) (H '' Icc 0 δ) at hH
  change H 0 = 0 at hH0
  have hHi : H '' Icc 0 δ = Icc 0 (H δ) := by
    simpa only [hH0] using hH.contDiffOn.continuousOn.image_Icc_of_monotoneOn hδ.le hH.strictMonoOn.monotoneOn
  have hH' : IsIncrDiffeoOn 4 H g (Icc 0 δ) (Icc 0 (H δ)) := by simpa only [hHi] using hH
  have hHδ : 0 < H δ := by
    simpa only [hH0] using hH.strictMonoOn (show (0:ℝ) ∈ Icc 0 δ from ⟨le_rfl,hδ.le⟩)
      (show δ ∈ Icc 0 δ from ⟨hδ.le,le_rfl⟩) hδ
  have hfull : IsDoubleNullSolution 3 Λ (centreTriangle 0 (H δ)) Ωm rm φm := by
    have him := GAb1.diagonalImage_triangle hδ hH
    change IsDoubleNullSolution 3 Λ ((fun p : ℝ × ℝ => (H p.1,H p.2)) '' centreTriangle 0 δ) Ωm rm φm at hmodelFull
    rw [him,hH0] at hmodelFull
    exact hmodelFull
  have hback (f : ℝ × ℝ → ℝ) : pullbackRhoT (toNullField f) = f := by
    funext q
    simp only [pullbackRhoT,toNullField,Function.comp_apply,rhoTMap_rhoTInv]
  have hdom : rhoTDomain (centreTriangle 0 δ) = deltaJ 0 δ := by
    simpa only [zero_add] using C3Gauge.loc4Gauge_deltaJ 0 δ
  have hφ3 : c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 δ)) (pullbackRhoT φc) < ⊤ := by
    rw [hdom,hback,Znorm186.weightedSize_eq_zTop]
    exact (le_add_self : zTop 3 α (deltaJ 0 δ) X.2.2 ≤ zThree α (deltaJ 0 δ) X).trans_lt hz
  have hholder (n : ℕ) (f : ℝ × ℝ → ℝ) :
      c3xHolderDerivativeSize n (α-1/2) (deltaJ 0 δ) f ≤ zTop n α (deltaJ 0 δ) f := by
    rw [← Znorm186.weightedSize_eq_zTop]
    unfold c3xHolderDerivativeSize c3xWeightedDerivativeSize
    exact iSup_mono fun _ => le_self_add
  have hr4 : c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 δ)) (pullbackRhoT rc) < ⊤ := by
    rw [hdom,hback]
    exact ((hholder 4 X.1).trans (le_self_add.trans le_self_add)).trans_lt hz
  have hlog : (fun p => Real.log (Ωc p)) = toNullField X.2.1 := by
    funext p
    exact Real.log_exp _
  have hω3 : c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 δ))
      (pullbackRhoT (fun p => Real.log (Ωc p))) < ⊤ := by
    rw [hlog,hdom,hback]
    exact ((hholder 3 X.2.1).trans (le_add_self.trans le_self_add)).trans_lt hz
  have hcone4 : holderSemi1 (α-1/2) (Icc 0 δ) (iteratedDerivWithin 4 H (Icc 0 δ)) < ⊤ := by
    have hh := cone_fourth_holder hδ hα.1.le hr
      ((le_self_add.trans le_self_add : zTop 4 α (deltaJ 0 δ) X.1 ≤ zThree α (deltaJ 0 δ) X).trans_lt hz)
    simpa only [H,toNullField,Function.comp_apply,rhoTMap,sub_zero,add_zero] using hh
  have hΩlaw : ∀ p ∈ centreTriangle 0 (H δ), Ωc (g p.1,g p.2) =
      Ωm p / (derivWithin g (Icc 0 (H δ)) p.1*derivWithin g (Icc 0 (H δ)) p.2) := by
    intro p hp'
    have h1 : p.1 ∈ Icc 0 (H δ) := ⟨hp'.1,hp'.2.1.trans hp'.2.2⟩
    have h2 : p.2 ∈ Icc 0 (H δ) := ⟨hp'.1.trans hp'.2.1,hp'.2.2⟩
    rw [hH'.derivWithin_inv_eq (by norm_num) h1,hH'.derivWithin_inv_eq (by norm_num) h2]
    dsimp only [Ωm]
    have hn1 := (hH'.derivWithin_pos (by norm_num) (hH'.mapsTo_inv h1)).ne'
    have hn2 := (hH'.derivWithin_pos (by norm_num) (hH'.mapsTo_inv h2)).ne'
    field_simp
  have htracked := modelGauge_tracked hα hδ hHδ hH' hH0
    (fun _ _ => rfl) (fun _ _ => rfl) hΩlaw
    hcore.2.2.2.1 hcore.2.2.2.2.1 hcore.2.2.1 hcore.2.2.2.2.2.1 hcone4 hφ3 hr4 hω3
  let τ := min a (rhoC3V0 Λ α M)
  have hτ : 0 < τ := lt_min ha hc.2.2.2.1
  have hτV : τ ≤ V := le_min (min_le_right _ _) ((min_le_left _ _).trans haR)
  have hτH : τ ≤ H δ := hτV.trans hreach
  have hsmall : centreTriangle 0 τ ⊆ centreTriangle 0 (H δ) := fun p hp' =>
    ⟨hp'.1,hp'.2.1,hp'.2.2.trans hτH⟩
  have hτD : centreTriangle 0 τ ⊆ D := fun p hp' => hD ⟨hp'.1,hp'.2.1,hp'.2.2.trans (min_le_left _ _)⟩
  have hrest := Rho254.isDevelopment_restrict_triangle hdev hτ
    ((min_le_left _ _).trans haR) hτD (fun _ _ => rfl)
  have heq := hagree τ Ω r φ hrest
  rw [min_eq_right hτV] at heq
  have eΩ : EqOn Ω Ωm (centreTriangle 0 τ) := fun p hp' =>
    (congrArg (fun z => z.2.1) (heq hp')).symm
  have er : EqOn r rm (centreTriangle 0 τ) := fun p hp' =>
    (congrArg Prod.fst (heq hp')).symm
  have eφ : EqOn φ φm (centreTriangle 0 τ) := fun p hp' =>
    (congrArg (fun z => z.2.2) (heq hp')).symm
  have hsub : rhoTDomain (centreTriangle 0 τ) ⊆ rhoTDomain (centreTriangle 0 (H δ)) := fun _ hp' => hsmall hp'
  have hQ := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hτ)
  have hB := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hHδ)
  refine ⟨(hfull.2.2.1.mono hsmall).congr eΩ,(hfull.2.2.2.1.mono hsmall).congr er,
    (hfull.2.2.2.2.1.mono hsmall).congr eφ,?_,?_,?_⟩
  · exact (weightedSize_mono_congr hsub hQ hB (contDiffOn_pullbackRhoT hfull.2.2.2.2.1)
      (fun q hq => eφ hq)).trans_lt htracked.1
  · exact (holderSize_mono_congr hsub hQ hB (contDiffOn_pullbackRhoT hfull.2.2.2.1)
      (fun q hq => er hq)).trans_lt htracked.2.1
  · exact (holderSize_mono_congr hsub hQ hB (contDiffOn_pullbackRhoT
      (hfull.2.2.1.log (fun p hp' => (hfull.2.2.2.2.2.1 p hp').ne')))
      (fun q hq => congrArg Real.log (eΩ hq))).trans_lt htracked.2.2

end CriticalCollapse.Cxt273
