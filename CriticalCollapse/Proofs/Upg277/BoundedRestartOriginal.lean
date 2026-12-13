module

public import CriticalCollapse.Proofs.Upg277.BoundedTwoGauge
public import CriticalCollapse.Proofs.Upg277.TwoGaugePhysicalIdentity

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4 Loc4b YClass ZClass GtCore148 Core239 Rho260
open GtCt14 Rho254 ReadyD179 C3xCont212 Cxt273 Loc4Tame157 BdBondi Rs264 SmallSet2.Unique CextO2 CextO3
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG(iv), actual original-field restart bound
(619–622): the full two-gauge estimate is
identified with the original development using GT-18/19 on the exact
closed scheduled restart triangle. Actual MAIN trace/class/top outputs
and its canonical datum remain explicit predecessor inputs. -/
theorem c3Upg_restartOriginal_boundedScale (Λ α M K s eta C : ℝ)
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (hM : 0 ≤ M) (hK : 1 ≤ K)
    (hs : 0 < s) (hη : 0 < eta) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧
    ∀ (a : ℝ), 0 < a → a ≤ s →
    ∀ (R τ l0 : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ → MemY3 α R d → centreTriangle 0 a ⊆ D →
      (∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      (∀ t ∈ Ioc 0 a, truncatedTopTwo α t Ω r φ ≤ ENNReal.ofReal C) →
      eta ≤ τ → τ<a → eta=l0/4 → l0=rhoC3V0 Λ α M →
      ∀ P T Q : ℝ, 0 ≤ T → 0 ≤ Q →
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r) ≤ ENNReal.ofReal T →
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT r) ≤ ENNReal.ofReal Q →
      let u := τ-eta
      let t := min a (u+2*l0)
      let l := t-u
      let ρ := r (u,u+l)
      let f := coneDatum r φ u l
      MemY3 α ρ f → yNorm α ρ f ≤ M →
      ∀ (F : ℝ → ℝ) (X : Triple),
      let δ := rhoC3Delta Λ α M ρ
      F ∈ traceBall (α-1/2) δ (Inv216.ballRadius α (cE*M)) (f 0) →
      ContDiffOn ℝ 3 F (Icc 0 δ) →
      BddAbove (holderSet (α-1/2) δ (iteratedDerivWithin 3 F (Icc 0 δ))) →
      X ∈ classUJ Λ F 0 δ →
      EqOn F (Abel.abelInverse δ (fun v => ext3 (rhoHat ρ) f (centreConeRadius X v)-centreCorrection δ X v)) (Icc 0 δ) →
      ContDiffOn ℝ 4 X.1 (deltaJ 0 δ) → ContDiffOn ℝ 3 X.2.1 (deltaJ 0 δ) → ContDiffOn ℝ 3 X.2.2 (deltaJ 0 δ) →
      zThree α (deltaJ 0 δ) X < ⊤ → topTripleNorm 3 (deltaJ 0 δ) X+(zThree α (deltaJ 0 δ) X).toReal ≤ P →
      let b := min a (τ+3*l0/4)
      let S := rhoTDomain (centreTriangle u b)
      c3xWeightedDerivativeSize 3 α S (pullbackRhoT φ)+
      c3xHolderDerivativeSize 4 (α-1/2) S (pullbackRhoT r)+
      c3xHolderDerivativeSize 3 (α-1/2) S (pullbackRhoT (fun p => Real.log (Ω p))) ≤
        ENNReal.ofReal (A*(1+P+T+Q)) := by
  obtain ⟨A,hA,htransport⟩ := c3Upg_scheduledTwoGauge_boundedScale Λ α M K s eta C hΛ hα hM hK hs hη hC
  refine ⟨A,hA,?_⟩
  intro a ha has R τ l0 d D Ω r φ haR hdev hd hD hv hb hTop hητ hτa hstep hwidth P T Q hT hQ hOld hFar
  dsimp only
  intro hcan hNorm F X hF hF3 hFH hX hfix hr hw hp hz hP
  let u := τ-eta
  let t := min a (u+2*l0)
  let l := t-u
  let ρ := r (u,u+l)
  let f := coneDatum r φ u l
  let δ := rhoC3Delta Λ α M ρ
  let H := fun v => 2*toNullField X.1 (0,v)
  let g := Function.invFunOn H (Icc 0 δ)
  let G := fun v => 2*r (u,v)
  let I := Icc u t
  let b := min a (τ+3*l0/4)
  let S := rhoTDomain (centreTriangle u b)
  let V := rhoC3VStar Λ α M ρ
  let rm := fun p : ℝ × ℝ => toNullField X.1 (g p.1,g p.2)
  let fm := fun p : ℝ × ℝ => toNullField X.2.2 (g p.1,g p.2)
  let Ωm := fun p : ℝ × ℝ => Real.exp (toNullField X.2.1 (g p.1,g p.2)) /
    (derivWithin H (Icc 0 δ) (g p.1)*derivWithin H (Icc 0 δ) (g p.2))
  have hu : 0 ≤ u := by dsimp [u]; linarith only [hητ]
  have htn : τ < t := by dsimp [t,u]; apply lt_min hτa; linarith only [hη,hstep]
  have hl : 0 < l := by dsimp [l,u]; linarith only [htn,hη]
  have hbn : τ < b := by dsimp [b]; apply lt_min hτa; linarith only [hη,hstep]
  have hub : u < b := by dsimp [u]; linarith only [hbn,hη]
  have hbt : b ≤ t := by dsimp [b,t]; apply min_le_min_left; dsimp [u]; linarith only [hη,hstep]
  have hend : u+l=t := by dsimp [l]; ring
  have hS : ∀ v ∈ Icc u (u+l), (u,v) ∈ D := fun v hv' =>
    hD ⟨hu,hv'.1,by rw [hend] at hv'; exact hv'.2.trans (min_le_left _ _)⟩
  have hpos : ∀ v ∈ Icc u (u+l), 0 < partialV D r (u,v) := fun v hv' =>
    hv _ ⟨hu,hv'.1,by rw [hend] at hv'; exact hv'.2.trans (min_le_left _ _)⟩
  have hcone := gtCtRs_coneChart hdev hl hS hpos
  have hρ : 0 < ρ := hcone.2.2.1
  have hsource := c3CtMainRhoExtension_fixedPoint hΛ hα hρ hcan hNorm hF hF3 hFH hX hfix
  have hmodel : IsDevelopment 3 Λ (V/2) f (centreTriangle 0 V) Ωm rm fm := hsource.2.2.2.2.2.2.1
  have hreachMain : V ≤ H δ := hsource.2.2.2.2.1
  have heH : (fun v => 2*X.1 (v/2,v/2))=H := by
    funext v
    simp only [H,toNullField,Function.comp_apply,rhoTMap,sub_zero,add_zero]
  have hδ : 0 < δ := (rhoC3_constants_pos (Λ := Λ) hα hM hρ).2.2.1
  have hi := c3Upg_centreMain_high_inputs hδ hr hw hp hz hP
  have hRZ : zTop 4 α (deltaJ 0 δ) X.1 < ⊤ := (le_self_add.trans le_self_add).trans_lt hz
  have hhc := c3Upg_centreChart_bounds hΛ hα hρ hcan hNorm hF hX hr hRZ hi.2.2.2.2.2.2.2
  rw [heH] at hhc
  have hH : IsIncrDiffeoOn 4 H g (Icc 0 δ) (Icc 0 (H δ)) := hhc.1.symm
  have hG3 : IsIncrDiffeoOn 3 G (Function.invFunOn G I) I (G '' I) := by simpa only [hend] using hcone.1
  have hGc : ContDiffOn ℝ 4 G I := (c3Upg_scheduledGauge_bounds hdev hΛ hd hα ha haR hK hD hv hb hC hTop
    hη hητ hτa hstep hT hQ hOld hFar).1
  have hG : IsIncrDiffeoOn 4 G (Function.invFunOn G I) I (G '' I) :=
    Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
      (show I.Nontrivial from ⟨u,⟨le_rfl,by dsimp [l] at hl; linarith only [hl]⟩,t,
        ⟨by dsimp [l] at hl; linarith only [hl],le_rfl⟩,by dsimp [l] at hl; linarith only [hl]⟩)
      hGc (by norm_num) (fun v hv => hG3.derivWithin_pos (by norm_num) hv)
  have hGblow : G b ≤ l0 := by
    have hflat := (BpMon4.gt08_radiusFlatBound hdev hΛ (hS b ⟨hub.le,by rw [hend]; exact hbt⟩)).2
    have hbwidth : b-u ≤ l0 := by dsimp [b,u]; have hh := min_le_right a (τ+3*l0/4); linarith only [hh,hstep]
    dsimp only [G]
    linarith only [hflat,hbwidth]
  have hGbrho : G b ≤ 2*ρ := by
    have hh := hG.strictMonoOn.monotoneOn (show b ∈ I from ⟨hub.le,hbt⟩)
      (show t ∈ I from ⟨by dsimp [l] at hl; linarith only [hl],le_rfl⟩) hbt
    simpa only [G,ρ,hend] using hh
  have hreach : G b ≤ V := le_min (by rw [← hwidth]; exact hGblow) hGbrho
  have hTD : centreTriangle u b ⊆ D := fun p hp => hD ⟨hu.trans hp.1,hp.2.1,hp.2.2.trans (min_le_left _ _)⟩
  have he := gtCtRs_agreement hdev hl hS hpos hub (by rw [hend]; exact hbt) hreach (development_three_to_two hmodel)
  have hbox : centreTriangle u b ⊆ I ×ˢ I := fun p hp =>
    ⟨⟨hp.1,(hp.2.1.trans hp.2.2).trans hbt⟩,⟨hp.1.trans hp.2.1,hp.2.2.trans hbt⟩⟩
  have hG0 : G u=0 := hcone.2.1
  have hmap : ∀ p ∈ centreTriangle u b, G p.1 ∈ Icc 0 (H δ) ∧ G p.2 ∈ Icc 0 (H δ) := by
    intro p hp
    have hboxp := hbox hp
    have huI : u ∈ I := ⟨le_rfl,hub.le.trans hbt⟩
    have hbI : b ∈ I := ⟨hub.le,hbt⟩
    have h1lo := hG.strictMonoOn.monotoneOn huI hboxp.1 hp.1
    have h2lo := hG.strictMonoOn.monotoneOn huI hboxp.2 (hp.1.trans hp.2.1)
    have h1hi := (hG.strictMonoOn.monotoneOn hboxp.1 hbI (hp.2.1.trans hp.2.2)).trans (hreach.trans hreachMain)
    have h2hi := (hG.strictMonoOn.monotoneOn hboxp.2 hbI hp.2.2).trans (hreach.trans hreachMain)
    rw [hG0] at h1lo h2lo
    exact ⟨⟨h1lo,h1hi⟩,⟨h2lo,h2hi⟩⟩
  have heΩ : ∀ p ∈ centreTriangle u b, Ω p=
      Real.exp (toNullField X.2.1 (g (G p.1),g (G p.2))) /
        (derivWithin H (Icc 0 δ) (g (G p.1))*derivWithin H (Icc 0 δ) (g (G p.2))) *
        (derivWithin G I p.1*derivWithin G I p.2) := by
    intro p hp
    simpa only [hend] using (he p ⟨hTD hp,hp⟩).1.symm
  have her : ∀ p ∈ centreTriangle u b, r p=toNullField X.1 (g (G p.1),g (G p.2)) :=
    fun p hp => (he p ⟨hTD hp,hp⟩).2.1.symm
  have hef : ∀ p ∈ centreTriangle u b, φ p=toNullField X.2.2 (g (G p.1),g (G p.2)) :=
    fun p hp => (he p ⟨hTD hp,hp⟩).2.2.symm
  have hid := c3Upg_twoGauge_physical_identity hH hG hbox hmap heΩ her hef
  have hreg := Cxt273.c3Upg_classical_tracked hΛ hα ha haR hdev hd hD hv
  have hsub : centreTriangle u b ⊆ centreTriangle 0 a := fun p hp => ⟨hu.trans hp.1,hp.2.1,hp.2.2.trans (min_le_left _ _)⟩
  have hφc := contDiffOn_pullbackRhoT (hreg.2.2.1.mono hsub)
  have hrc := contDiffOn_pullbackRhoT (hreg.2.1.mono hsub)
  have hwc := contDiffOn_pullbackRhoT ((hreg.1.log
    (fun p hp => (hdev.2.2.2.2.2.1.2.2.2.2.2.1 p (hD hp)).ne')).mono hsub)
  have hUS : UniqueDiffOn ℝ S := uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hub)
  have hfb := weightedSize_mono_congr (α := α) Subset.rfl hUS hUS
    (hφc.congr (fun q hq => (hid.1 hq).symm)) hid.1
  have hrb := holderSize_mono_congr (β := α-1/2) Subset.rfl hUS hUS
    (hrc.congr (fun q hq => (hid.2.1 hq).symm)) hid.2.1
  have hwb := holderSize_mono_congr (β := α-1/2) Subset.rfl hUS hUS
    (hwc.congr (fun q hq => (hid.2.2 hq).symm)) hid.2.2
  have hbound := htransport a ha has R τ l0 d D Ω r φ haR hdev hd hD hv hb hTop hητ hτa hstep hwidth
    P T Q hT hQ hOld hFar hcan hNorm F X hF hF3 hFH hX hfix hr hw hp hz hP
  rw [heH] at hbound
  exact (add_le_add (add_le_add hfb hrb) hwb).trans hbound

end CriticalCollapse.Upg277
