module

public import CriticalCollapse.Proofs.Upg277.BoundedRestartOriginal
public import CriticalCollapse.Proofs.Upg277.ConeLowDatumBound
public import CriticalCollapse.Proofs.Upg277.BoundedFarRestart
public import CriticalCollapse.Proofs.Upg277.BoundedCover

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4 Loc4b YClass ZClass GtCore148 Core239 Rho260
open GtCt14 Rho254 ReadyD179 C3xCont212 Cxt273 Loc4Tame157 BdBondi Rs264 CextO2 CextO3
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG(iv), coefficients uniform in the actual scale
(619–622): the low persistence cap fixes every
coefficient before a, the datum, the fields and time. The two persistence
premises are its top-two and area-datum conclusions, consumed directly. -/
theorem c3Upg_step_CP_affine_of_persistence (Λ α CP : ℝ)
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (hCP1 : 1 ≤ CP) :
    ∃ G A : ℝ, 0 ≤ G ∧ 1 ≤ A ∧
    let l0 := rhoC3V0 Λ α CP
    let eta := l0/4
    ∀ (a R : ℝ), 0 < a → a ≤ 2*CP → 0 < R →
    ∀ (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      a ≤ 2*R → IsDevelopment 2 Λ R d D Ω r φ → MemY3 α R d → yNorm α R d ≤ CP →
      centreTriangle 0 a ⊆ D → (∀ p ∈ centreTriangle 0 a, 0 < partialV D r p) →
      LowerBounds CP (lowerRegion a D) D Ω r φ →
      (∀ t ∈ Ioc 0 a, truncatedTopTwo α t Ω r φ ≤ ENNReal.ofReal CP) →
      (∀ u ∈ Ico 0 a, ∃ F : ℝ → ℝ, MemY α (r (u,a)) F ∧
        yNorm α (r (u,a)) F ≤ CP ∧ ∀ v ∈ Icc u a, φ (u,v)=F (r (u,v))) →
      ∀ τ : ℝ, eta ≤ τ → τ<a →
      ∀ P W T : ℝ, 0 ≤ P → 0 ≤ W → 0 ≤ T →
      c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT φ) ≤ ENNReal.ofReal P →
      c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 τ))
        (pullbackRhoT (fun p => Real.log (Ω p))) ≤ ENNReal.ofReal W →
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 τ)) (pullbackRhoT r) ≤ ENNReal.ofReal T →
      let S := rhoTDomain (centreTriangle (τ-eta) (min a (τ+3*l0/4)))
      c3xWeightedDerivativeSize 3 α S (pullbackRhoT φ)+
      c3xHolderDerivativeSize 4 (α-1/2) S (pullbackRhoT r)+
      c3xHolderDerivativeSize 3 (α-1/2) S (pullbackRhoT (fun p => Real.log (Ω p))) ≤
        ENNReal.ofReal (G*(1+y3Norm α R d+P+W+T)) ∧
      let Qn := rhoTDomain (centreTriangle 0 (min a (τ+3*l0/4)))
      c3xWeightedDerivativeSize 3 α Qn (pullbackRhoT φ)+
      c3xHolderDerivativeSize 4 (α-1/2) Qn (pullbackRhoT r)+
      c3xHolderDerivativeSize 3 (α-1/2) Qn (pullbackRhoT (fun p => Real.log (Ω p))) ≤
        ENNReal.ofReal (A*(1+y3Norm α R d+P+W+T)) := by
  have hCP : 0 ≤ CP := zero_le_one.trans hCP1
  let M2 := CP
  let l0 := rhoC3V0 Λ α M2
  let eta := l0/4
  have hM2 : 0 ≤ M2 := hCP
  have hc := rhoC3_constants_pos (Λ := Λ) hα hM2 (by norm_num : (0:ℝ)<1)
  have hl0 : 0 < l0 := hc.2.2.2.1
  have hη : 0 < eta := by dsimp [eta]; positivity
  have hl01 : l0 ≤ 1 := hc.2.2.2.2.1.trans (by norm_num)
  obtain ⟨F,Acan,hF,hAcan,hfar⟩ := c3Upg_far_and_restart_boundedScale CP CP (2*CP) (|Λ|) α eta CP hCP1 hCP (by positivity) (abs_nonneg Λ) hα hη hCP
  obtain ⟨A0,B0,hA0,hB0,hmain⟩ := c3Upg_centreMain_affine Λ α M2 hΛ hα hM2
  obtain ⟨Arest,hArest,hrestart⟩ := c3Upg_restartOriginal_boundedScale Λ α M2 CP (2*CP) eta CP hΛ hα hM2 hCP1 (by positivity) hη hCP
  let G := Arest*(2+A0+B0*Acan+F)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  obtain ⟨A,hA,hwhole⟩ := c3Upg_step_tracked_boundedScale CP CP (2*CP) (|Λ|) α eta CP G hCP1 hCP (by positivity) (abs_nonneg Λ) hα hη hCP hG
  refine ⟨G,A,hG,hA,?_⟩
  dsimp only
  intro a R ha haCP hR d D Ω r φ haR hdev hd hNorm hD hv hb hTop hArea τ hητ hτa P W T hP hW hT hp hw hr
  have hNormCP : yNorm α R d ≤ CP := hNorm
  have hbCP := hb
  change eta ≤ τ at hητ
  let Z := 1+y3Norm α R d+P+W+T
  let Q := F*Z
  let u := τ-eta
  let t := min a (u+2*l0)
  let l := t-u
  let ρ := r (u,u+l)
  let f := coneDatum r φ u l
  have hY : 0 ≤ y3Norm α R d := y3Norm_nonneg
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith only [hY,hP,hW,hT]
  have hZ0 := zero_le_one.trans hZ
  have hQ : 0 ≤ Q := mul_nonneg hF hZ0
  have hfar0 := hfar a ha haCP Λ R τ l0 d D Ω r φ rfl hΛ haR hdev hd hNormCP hD hv hbCP hTop hητ hτa rfl hl01
    P W T hP hW hT hp hw hr
  have hcan : MemY3 α ρ f := hfar0.2.1
  have hcanHigh : y3Norm α ρ f ≤ Acan*Z := hfar0.2.2
  have hFarR : c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (c3RestartFar a τ eta l0)) (pullbackRhoT r) ≤ ENNReal.ofReal Q :=
    (le_add_self.trans le_self_add).trans hfar0.1
  have hu : 0 ≤ u := by dsimp [u]; linarith only [hητ]
  have hua : u < a := by dsimp [u]; linarith only [hτa,hη]
  have htn : τ < t := by
    dsimp [t,u]
    apply lt_min hτa
    have he : eta=l0/4 := rfl
    linarith only [hl0,he]
  have hut : u < t := by dsimp [u]; linarith only [htn,hη]
  have hS : ∀ v ∈ Icc u a, (u,v) ∈ D := fun v hv => hD ⟨hu,hv.1,hv.2⟩
  have hpos : ∀ v ∈ Icc u a, 0 < partialV D r (u,v) := fun v hv' => hv _ ⟨hu,hv'.1,hv'.2⟩
  obtain ⟨Fa,hFa,hFaN,hFaRep⟩ := hArea u ⟨hu,hua⟩
  have hcanLow0 := c3Upg_coneDatum_yNorm_of_area_datum hdev hut (min_le_left a (u+2*l0)) hS hpos hFa hFaN hFaRep
  have hend : u+l=t := by dsimp [l]; ring
  have hcanLow : yNorm α ρ f ≤ M2 := by
    have hn : yNorm α ρ f ≤ CP := by simpa only [ρ,f,hend] using hcanLow0.2
    exact hn
  have hconeS : ∀ v ∈ Icc u (u+l), (u,v) ∈ D := by simpa only [hend] using (fun v (hv : v ∈ Icc u t) => hS v ⟨hv.1,hv.2.trans (min_le_left _ _)⟩)
  have hconeV : ∀ v ∈ Icc u (u+l), 0 < partialV D r (u,v) := by simpa only [hend] using (fun v (hv' : v ∈ Icc u t) => hpos v ⟨hv'.1,hv'.2.trans (min_le_left _ _)⟩)
  have hρ : 0 < ρ := (gtCtRs_coneChart hdev (sub_pos.mpr hut) hconeS hconeV).2.2.1
  obtain ⟨Fm,X,hFm,hX,hfix,hrX,hwX,hfX,hzX,hPX⟩ := hmain ρ f hρ hcan hcanLow
  let PX := A0+B0*y3Norm α ρ f
  have hPZ : PX ≤ (A0+B0*Acan)*Z := by
    have h0 : A0 ≤ A0*Z := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hZ hA0
    calc PX ≤ A0*Z+B0*(Acan*Z) := add_le_add h0 (mul_le_mul_of_nonneg_left hcanHigh hB0)
         _ = (A0+B0*Acan)*Z := by ring
  have hbound := hrestart a ha haCP R τ l0 d D Ω r φ haR hdev hd hD hv hbCP hTop hητ hτa rfl rfl
    PX T Q hT hQ hr hFarR hcan hcanLow Fm X hFm.1 hFm.2.1 hFm.2.2.1 hX hfix hrX hwX hfX hzX hPX
  have hRestart : c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle u (min a (τ+3*l0/4)))) (pullbackRhoT φ)+
      c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle u (min a (τ+3*l0/4)))) (pullbackRhoT r)+
      c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle u (min a (τ+3*l0/4))))
        (pullbackRhoT (fun p => Real.log (Ω p))) ≤ ENNReal.ofReal (G*Z) := by
    apply hbound.trans (ENNReal.ofReal_le_ofReal ?_)
    have hTZ : T ≤ Z := by dsimp [Z]; linarith only [hY,hP,hW]
    calc Arest*(1+PX+T+Q) ≤ Arest*(Z+(A0+B0*Acan)*Z+Z+F*Z) := by dsimp [Q]; gcongr
         _ = G*Z := by dsimp [G]; ring
  exact ⟨hRestart,hwhole a ha haCP Λ R τ l0 d D Ω r φ rfl hΛ haR hdev hd hNormCP hD hv hbCP hTop
    hητ hτa rfl hl01 P W T hP hW hT hp hw hr hRestart⟩

end CriticalCollapse.Upg277
