module

public import CriticalCollapse.Proofs.Pers259.GaugeThird
public import CriticalCollapse.Proofs.Core239.VcRoot

@[expose] public section
namespace CriticalCollapse.Pers259
open Set CentreExt CextO CextO2 BdBondi DoubleNull CtxGs187 Ctx202 Loc4 ReadyD179 Pers251
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-nonempty: the initial
cone datum in the actual centre-normalised gauge is the original scalar datum as a function
of the gauge-invariant area radius. -/
theorem gtCtPersL_initial_cnDatum {Λ R a ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hℓ : 0 < ℓ) (hℓR : ℓ ≤ 2*R)
    (hsub : centreTriangle 0 ℓ ⊆ lowerRegion a D) :
    ∀ v ∈ Icc 0 (cnConeLength r 0 ℓ),
      cnField r 0 ℓ φ (0,v) = d (cnField r 0 ℓ r (0,v)) := by
  have hQD : centreTriangle 0 (0+ℓ) ⊆ D := by
    intro p hp
    exact (hsub (by simpa only [zero_add] using hp)).2.2.2
  have hQ := uniqueDiffOn_centreTriangle (show (0:ℝ) < 0+ℓ by simpa using hℓ)
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs (regularCentre_of_development hdev) hQD hQ
  obtain ⟨hdif,hfix,_,_⟩ := C3Gauge.loc4Gauge_diffeomorphism (show (0:ℝ) < 0+ℓ by simpa using hℓ) hsQ hcQ
  change IsIncrDiffeoOn 3 (coneGauge r 0 ℓ)
    (Function.invFunOn (coneGauge r 0 ℓ) (Icc 0 (0+ℓ))) (Icc 0 (0+ℓ)) (coneGauge r 0 ℓ '' Icc 0 (0+ℓ)) at hdif
  simp only [zero_add] at hdif
  change coneGauge r 0 ℓ 0 = 0 at hfix
  have hzero : Function.invFunOn (coneGauge r 0 ℓ) (Icc 0 ℓ) 0 = 0 := by
    have hh := hdif.leftInvOn (show (0:ℝ) ∈ Icc 0 ℓ from ⟨le_rfl,hℓ.le⟩)
    rwa [hfix] at hh
  intro v hv
  have hvimg : v ∈ coneGauge r 0 ℓ '' Icc 0 ℓ := by
    have he : cnConeLength r 0 ℓ = coneGauge r 0 ℓ ℓ := by simp only [cnConeLength,zero_add,sub_zero]
    rw [he] at hv
    have hv' : v ∈ Icc (coneGauge r 0 ℓ 0) (coneGauge r 0 ℓ ℓ) := ⟨by simpa only [hfix] using hv.1,hv.2⟩
    exact intermediate_value_Icc hℓ.le hdif.contDiffOn.continuousOn hv'
  have hw := hdif.mapsTo_inv hvimg
  have hh := hdev.2.2.2.2.2.2.2.2
    (0,Function.invFunOn (coneGauge r 0 ℓ) (Icc 0 ℓ) v) ⟨rfl,hw.1,hw.2.trans hℓR⟩
  simp only [cnField,zero_add,hzero]
  rw [hh.1]
  exact hh.2

/-- Graph node GT-CT-PERS-L#J-nonempty: a CORE
solution of the same area-radius datum with finite Z₂ identifies the development in its
centre-normalised initial triangle, as soon as that triangle lies within the CORE width.
CORE's source conclusion is the explicit input of this intermediate lemma. -/
theorem gtCtPersL_initial_zTwoCn_of_core {Λ R a α ℓ δ : ℝ} {d F : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {Y : GtCt14.Triple}
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hℓR : ℓ ≤ 2*R) (hsub : centreTriangle 0 ℓ ⊆ lowerRegion a D)
    (hY : Y ∈ classUJ Λ F 0 δ)
    (hdata : ∀ v ∈ Icc 0 δ, Y.2.2 (v/2,v/2) = d (GtCore148.centreConeRadius Y v))
    (hz : zTwo α (deltaJ 0 δ) Y < ⊤) (hwidth : cnConeLength r 0 ℓ ≤ δ) :
    zTwoCn α Ω r φ 0 ℓ < ⊤ := by
  have hsub' : centreTriangle 0 (0+ℓ) ⊆ lowerRegion a D := by simpa only [zero_add] using hsub
  have hQD : centreTriangle 0 (0+ℓ) ⊆ D := fun p hp => (hsub' hp).2.2.2
  obtain ⟨hδ,hs,hRC,hn,hO⟩ := gtCtPersL_jOpen_cnSolution hdev hℓ hQD
  have hY' := gtCtPersL_jOpen_classUJ_restrict hδ hwidth hY
  have hz' := (gtCtPersL_jOpen_zTwo_mono_width hδ hwidth hY).trans_lt hz
  have hd' : ∀ v ∈ Icc 0 (0+cnConeLength r 0 ℓ),
      Y.2.2 ((v-0)/2,(0+v)/2) = d (C3xCont212.coneRadius 0 Y v) := by
    intro v hv
    simp only [zero_add] at hv
    simpa only [zero_add,sub_zero,C3xCont212.coneRadius,GtCore148.centreConeRadius] using
      hdata v ⟨hv.1,hv.2.trans hwidth⟩
  have he := Core239.ctxVc_frozenUniqueness hΛ hδ hY' hd' hs hRC hn hO
    (by simpa only [zero_add] using gtCtPersL_initial_cnDatum hdev hℓ hℓR hsub)
  exact gtCtPersL_jOpen_zTwoCn_of_eq hΛ hdev hℓ hsub' he.1 he.2.1 he.2.2 hz'

end CriticalCollapse.Pers259
