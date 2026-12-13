module

public import CriticalCollapse.Proofs.Upg277.TwoGaugeAffine
public import CriticalCollapse.Proofs.Upg277.BoundedChart
public import CriticalCollapse.Proofs.Upg277.TriangleMetricBounds
public import CriticalCollapse.Proofs.Cxt273.ThirdRestart

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4 Loc4b YClass ZClass GtCore148 Core239 Rho260
open GtCt14 Rho254 ReadyD179 C3xCont212 Cxt273 Loc4Tame157 BdBondi Rs264 SmallSet2.Unique CextO2 CextO3
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node C3-UPG(iv), actual scheduled two-gauge transport
(619–622): the source MAIN reach and the actual
outgoing chart supply every second-domain inclusion, metric and
low/affine chart input. The resulting bound is affine in the actual
MAIN high size and old/far radius sizes. The remaining original-field
identification is the GT-18/19 comparison, not a chart hypothesis. -/
theorem c3Upg_scheduledTwoGauge_boundedScale (Λ α M K s eta C : ℝ)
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
      let H := fun v => 2*X.1 (v/2,v/2)
      let g := Function.invFunOn H (Icc 0 δ)
      let Im := Icc 0 (H δ)
      let G := fun v => 2*r (u,v)
      let I := Icc u t
      let b := min a (τ+3*l0/4)
      let S := rhoTDomain (centreTriangle u b)
      let rm := X.1 ∘ diagonalGaugeRhoT g
      let fm := X.2.2 ∘ diagonalGaugeRhoT g
      let wm := fun q => (X.2.1 ∘ diagonalGaugeRhoT g) q+
        (Real.log (derivWithin g Im (q.2-q.1))+Real.log (derivWithin g Im (q.2+q.1)))
      c3xWeightedDerivativeSize 3 α S (fm ∘ diagonalGaugeRhoT G)+
      c3xHolderDerivativeSize 4 (α-1/2) S (rm ∘ diagonalGaugeRhoT G)+
      c3xHolderDerivativeSize 3 (α-1/2) S (fun q => (wm ∘ diagonalGaugeRhoT G) q+
        (Real.log (derivWithin G I (q.2-q.1))+Real.log (derivWithin G I (q.2+q.1)))) ≤
        ENNReal.ofReal (A*(1+P+T+Q)) := by
  obtain ⟨B,U,E,J,hB,hU,hE,hJ,hchart⟩ := c3Upg_scheduledChart_boundedScale K s (|Λ|) α eta C hK hs (abs_nonneg Λ) hα hη hC
  let c := (2*K)⁻¹
  let N := Nat.ceil (2/c^2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc2 : 0 < c^2 := sq_pos_of_pos hc
  have hN : 2 ≤ c^2*(N:ℝ) := by
    have hh := (div_le_iff₀ hc2).mp (Nat.le_ceil (2/c^2))
    simpa only [N,mul_comm] using hh
  obtain ⟨A,hA,htransport⟩ := c3Upg_twoGauge_affine Λ α M c (2*s+1) B U E J N hΛ hα hM hc
    (by linarith only [hs]) hU hE hJ hN
  refine ⟨A,hA,?_⟩
  intro a ha has R τ l0 d D Ω r φ haR hdev hd hD hv hb hTop hητ hτa hstep hwidth P T Q hT hQ hOld hFar
  dsimp only
  let u := τ-eta
  let t := min a (u+2*l0)
  let l := t-u
  let ρ := r (u,u+l)
  let f := coneDatum r φ u l
  intro hcan hNorm F X hF hF3 hFH hX hfix hr hw hp hz hP
  let δ := rhoC3Delta Λ α M ρ
  let H := fun v => 2*X.1 (v/2,v/2)
  let g := Function.invFunOn H (Icc 0 δ)
  let G := fun v => 2*r (u,v)
  let I := Icc u t
  let b := min a (τ+3*l0/4)
  let S := rhoTDomain (centreTriangle u b)
  have htn : τ < t := by dsimp [t,u]; apply lt_min hτa; linarith only [hη,hstep]
  have hl : 0 < l := by dsimp [l,u]; linarith only [htn,hη]
  have hu : 0 ≤ u := by dsimp [u]; linarith only [hητ]
  have hbn : τ < b := by dsimp [b]; apply lt_min hτa; linarith only [hη,hstep]
  have hub : u < b := by dsimp [u]; linarith only [hbn,hη]
  have hbt : b ≤ t := by
    dsimp [b,t]
    apply min_le_min_left
    dsimp [u]
    linarith only [hη,hstep]
  have hend : u+l=t := by dsimp [l]; ring
  have hS : ∀ v ∈ Icc u (u+l), (u,v) ∈ D := by
    intro v hv'
    apply hD
    exact ⟨hu,hv'.1,by rw [hend] at hv'; exact hv'.2.trans (min_le_left _ _)⟩
  have hpos : ∀ v ∈ Icc u (u+l), 0 < partialV D r (u,v) := by
    intro v hv'
    apply hv
    exact ⟨hu,hv'.1,by rw [hend] at hv'; exact hv'.2.trans (min_le_left _ _)⟩
  have hcone := gtCtRs_coneChart hdev hl hS hpos
  have hρ : 0 < ρ := hcone.2.2.1
  obtain ⟨hG,hG0,hslope,hGlow,hGtop,hGHol,hlog,hLogHol⟩ :=
    hchart a ha has Λ R τ l0 d D Ω r φ rfl hΛ haR hdev hd hD hv hb hTop hητ hτa hstep T Q hT hQ hOld hFar
  have hsource := c3CtMainRhoExtension_fixedPoint hΛ hα hρ hcan hNorm hF hF3 hFH hX hfix
  have hreachMain : rhoC3VStar Λ α M ρ ≤ H δ := by
    simpa only [H,toNullField,Function.comp_apply,rhoTMap,sub_zero,add_zero] using hsource.2.2.2.2.1
  have hGblow : G b ≤ l0 := by
    have hflat := (BpMon4.gt08_radiusFlatBound hdev hΛ (hS b ⟨hub.le,by rw [hend]; exact hbt⟩)).2
    have hbwidth : b-u ≤ l0 := by dsimp [b,u]; have hh := min_le_right a (τ+3*l0/4); linarith only [hh,hstep]
    dsimp only [G]
    linarith only [hflat,hbwidth]
  have hGbrho : G b ≤ 2*ρ := by
    have hh := hG.strictMonoOn.monotoneOn (show b ∈ I from ⟨hub.le,hbt⟩)
      (show t ∈ I from ⟨by dsimp [l] at hl; linarith only [hl],le_rfl⟩) hbt
    simpa only [G,ρ,hend] using hh
  have hreach : G b ≤ H δ := (le_min (by rw [← hwidth]; exact hGblow) hGbrho).trans hreachMain
  have hcoord : ∀ q ∈ S, q.2-q.1 ∈ I ∧ q.2+q.1 ∈ I := by
    intro q hq
    change u ≤ q.2-q.1 ∧ q.2-q.1 ≤ q.2+q.1 ∧ q.2+q.1 ≤ b at hq
    exact ⟨⟨hq.1,(hq.2.1.trans hq.2.2).trans hbt⟩,⟨hq.1.trans hq.2.1,hq.2.2.trans hbt⟩⟩
  have hm0 := c3Upg_diagonal_triangle_mapsTo hG (Icc_subset_Icc le_rfl hbt) hG0 hreach le_rfl
  have hm : MapsTo (diagonalGaugeRhoT G) S (rhoTDomain (centreTriangle 0 (H δ))) := by
    have he : rhoTDomain (centreTriangle 0 (H δ))=deltaJ 0 (H δ) := by
      simpa only [zero_add] using C3Gauge.loc4Gauge_deltaJ 0 (H δ)
    rw [he]
    exact hm0
  have hmetric := c3Upg_triangle_metric_bounds hu (min_le_left a (τ+3*l0/4)) ha.le
  have hout := htransport ρ P (T+Q) f F X hρ hcan hNorm hF hF3 hFH hX hr hw hp hz hP
    (add_nonneg hT hQ) S I (G '' I) G (Function.invFunOn G I)
    (uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hub))
    (GC3.rhoTDomain_convex (convex_centreTriangle _ _)) (uniqueDiffOn_Icc (by dsimp [l] at hl; linarith only [hl]))
    hG hslope hcoord
    (fun q hq => ⟨(hmetric.1 q hq).1,((hmetric.1 q hq).2).trans (by linarith only [has])⟩)
    (fun x hx y hy => (hmetric.2 x hx y hy).trans (by linarith only [has])) hm hGlow
    (fun z hz => by simpa only [add_assoc] using hGtop z hz)
    (by simpa only [add_assoc] using hGHol) hlog (by simpa only [add_assoc] using hLogHol)
  simpa only [add_assoc] using hout

end CriticalCollapse.Upg277
