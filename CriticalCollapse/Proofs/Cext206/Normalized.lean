module

public import CriticalCollapse.Proofs.Ctx202.GaugeCarriers
public import CriticalCollapse.Proofs.C3Gauge.Assembly

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO2 CtxGs187 Ctx202 CtxSmall3 Loc4 Loc4b DoubleNull

/-- Graph nodes CTX-NEAR / CTX-PERS#step0: every actual development subtriangle, after its source local
centre normalization, belongs to U_J with a C² centre trace and has the
uniform lower-order κ bound. The local-domain image, field equations,
centre data and exponential/logarithm carrier conversion are proved here. -/
theorem ctxNear_normalized_inputs {Λ R a K c ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 ≤ a)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : BdBondi.LowerBounds K (BdBondi.lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hsub : centreTriangle c (c+ℓ) ⊆ BdBondi.lowerRegion a D) :
    let δ := cnConeLength r c ℓ
    let X := cnTriple Ω r φ c ℓ
    let F := fun t => cnField r c ℓ φ (t,t)
    0 < δ ∧ ContDiffOn ℝ 2 F (Icc c (c+δ)) ∧ X ∈ classUJ Λ F c δ ∧
      LowerOrderSizeBound Λ (kappaWitness K |BdBondi.geometryBound K a (|Λ|)| |Λ|)
        (deltaJ c δ) (fun p => Real.exp (X.2.1 p)) X.1 X.2.2 (loc4R c δ X.1) := by
  dsimp only
  let Q := centreTriangle c (c+ℓ)
  let f := coneGauge r c ℓ
  let fi := Function.invFunOn f (Icc c (c+ℓ))
  let Db := cnNullDomain r c ℓ
  let Ωb := cnLapseSquared Ω r c ℓ
  let rb := cnField r c ℓ r
  let φb := cnField r c ℓ φ
  let δ := cnConeLength r c ℓ
  have hcℓ : c < c+ℓ := by linarith
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_centreTriangle hcℓ
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  obtain ⟨hdif,hfc,hfb,hder,hpos,htri,hnew,hRC,hnorm⟩ :=
    C3Gauge.loc4Gauge_transport hcℓ hsQ hcQ
  change c < f (c+ℓ) at hfb
  have hδ : 0 < δ := by dsimp [δ,cnConeLength]; exact sub_pos.mpr hfb
  have hcd : c+δ = f (c+ℓ) := by dsimp [δ,cnConeLength]; ring
  change Db = centreTriangle c (f (c+ℓ)) at htri
  have hDb : Db = centreTriangle c (c+δ) := by rw [hcd]; exact htri
  change IsDoubleNullSolution 2 Λ Db Ωb rb φb at hnew
  change HasRegularCentreOn Λ Db centerLine Ωb rb at hRC
  have hn : ∀ t ∈ Icc c (c+δ), partialV (centreTriangle c (c+δ)) rb (t,t) = 1/2 := by
    intro t ht
    rw [hcd] at ht
    have hh := (hnorm t ht).1
    change partialV Db rb (t,t) = 1/2 at hh
    rwa [hDb] at hh
  have hΩ : ∀ t ∈ Icc c (c+δ), Ωb (t,t) = 1 := by
    intro t ht
    rw [hcd] at ht
    exact (hnorm t ht).2
  have hN := C3Gauge.loc4Gauge_allRestrictions hΛ (hDb ▸ hnew) (hDb ▸ hRC) hn hΩ
    c δ hδ (Subset.refl _)
  change ContDiffOn ℝ 2 (fun t => φb (t,t)) (Icc c (c+δ)) ∧
    cnTriple Ω r φ c ℓ ∈ classUJ Λ (fun t => φb (t,t)) c δ at hN
  have hE : rhoTDomain Db = deltaJ c δ := by
    rw [hDb,C3Gauge.loc4Gauge_deltaJ]
  have hκ := (Fix158.ctxPersStep0_of_bounds ha hdev hb).2 c (c+ℓ) hcℓ
    (by linarith) hsub |>.2.2
  change LowerOrderSizeBound Λ (kappaWitness K |BdBondi.geometryBound K a (|Λ|)| |Λ|)
    (rhoTDomain Db) (pullbackRhoT Ωb) (pullbackRhoT rb) (pullbackRhoT φb)
      (avgI 0 (partialU (rhoTDomain Db) (pullbackRhoT rb))) at hκ
  rw [hE] at hκ
  refine ⟨hδ,hN.1,hN.2,?_⟩
  simpa only [cnTriple,pullbackRhoT,LowerOrderSizeBound,Real.log_exp,loc4R_eq_avgI,Function.comp_def,Ωb,rb,φb,δ] using hκ

end CriticalCollapse.Cext206
