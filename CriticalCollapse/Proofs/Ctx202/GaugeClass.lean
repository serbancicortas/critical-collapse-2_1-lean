module

public import CriticalCollapse.Proofs.Ctx202.GaugeCarriers
public import CriticalCollapse.Proofs.C3Gauge.Assembly

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set CtxGs187 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull

/-- Graph node CTX-GC (688-696): the image domain
is a positive-length centre triangle, and the literal normalized carriers
belong to U_J with their actual C2 centre trace. This supplies the classical
class needed to apply MT1/MT2 in the normalized gauge; no quantitative
Holder or norm-conversion conclusion is assumed. -/
theorem ctxGc_normalizedClass {Λ R a u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    0 < cnConeLength r u₁ ℓ ∧
    cnNullDomain r u₁ ℓ = centreTriangle u₁ (u₁+cnConeLength r u₁ ℓ) ∧
    ContDiffOn ℝ 2 (cnCentreTrace r φ u₁ ℓ) (Icc u₁ (u₁+cnConeLength r u₁ ℓ)) ∧
    cnTriple Ω r φ u₁ ℓ ∈ classUJ Λ (cnCentreTrace r φ u₁ ℓ) u₁ (cnConeLength r u₁ ℓ) := by
  have hcb : u₁ < u₁+ℓ := by linarith
  have hQ : UniqueDiffOn ℝ (centreTriangle u₁ (u₁+ℓ)) := uniqueDiffOn_centreTriangle hcb
  have hQD : centreTriangle u₁ (u₁+ℓ) ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  obtain ⟨_hdif,_hfix,hend,_hder,_hpos,htri,hnew,hRC,hnorm⟩ :=
    C3Gauge.loc4Gauge_transport hcb hsQ hcQ
  change u₁ < coneGauge r u₁ ℓ (u₁+ℓ) at hend
  change cnNullDomain r u₁ ℓ = centreTriangle u₁ (coneGauge r u₁ ℓ (u₁+ℓ)) at htri
  change IsDoubleNullSolution 2 Λ (cnNullDomain r u₁ ℓ) (cnLapseSquared Ω r u₁ ℓ)
    (cnField r u₁ ℓ r) (cnField r u₁ ℓ φ) at hnew
  change HasRegularCentreOn Λ (cnNullDomain r u₁ ℓ) centerLine
    (cnLapseSquared Ω r u₁ ℓ) (cnField r u₁ ℓ r) at hRC
  change ∀ t ∈ Icc u₁ (coneGauge r u₁ ℓ (u₁+ℓ)),
    partialV (cnNullDomain r u₁ ℓ) (cnField r u₁ ℓ r) (t,t) = 1/2 ∧
      cnLapseSquared Ω r u₁ ℓ (t,t) = 1 at hnorm
  have he : u₁+cnConeLength r u₁ ℓ = coneGauge r u₁ ℓ (u₁+ℓ) := by
    unfold cnConeLength
    ring
  have hlen : 0 < cnConeLength r u₁ ℓ := sub_pos.mpr hend
  have htri' : cnNullDomain r u₁ ℓ = centreTriangle u₁ (u₁+cnConeLength r u₁ ℓ) := by
    rw [he]
    exact htri
  rw [htri'] at hnew hRC hnorm
  have hclass := C3Gauge.loc4Gauge_classUJ hΛ hlen hnew hRC
    (fun t ht => (hnorm t (by rwa [he] at ht)).1)
    (fun t ht => (hnorm t (by rwa [he] at ht)).2)
  exact ⟨hlen,htri',hclass.1,hclass.2⟩

end CriticalCollapse.Ctx202
