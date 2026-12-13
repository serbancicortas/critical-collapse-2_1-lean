module

public import CriticalCollapse.Proofs.Pers259.RepairedDatum
public import CriticalCollapse.Proofs.Pers251.ZTwoTransfer

@[expose] public section
namespace CriticalCollapse.Pers259.Repaired
open Set CtxGs187 Ctx202 CentreExt CextO CextO2 BdBondi DoubleNull Pers251
open scoped ENNReal

/-- Graph node GT-CT-PERS-L#J-open: every
representative of the repaired datum gives the centre-normalised cone data. -/
theorem representative_cnDatum {Λ R u₁ ℓ b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hQD : centreTriangle u₁ (u₁+ℓ) ⊆ D)
    (hℓb : u₁ + ℓ ≤ b) (hinj : InjOn (fun v => r (u₁,v)) (Icc u₁ b))
    (himage : (fun v => r (u₁,v)) '' Icc u₁ b = Icc 0 (r (u₁,b)))
    {F : ℝ → ℝ}
    (hF : ∀ x, F x.1 = areaRadiusDatumInterval r φ u₁ b hinj himage x) :
    ∀ v ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ),
      cnField r u₁ ℓ φ (u₁, v) = F (cnField r u₁ ℓ r (u₁, v)) := by
  intro v hv
  have hcb : u₁ < u₁+ℓ := by linarith
  have hQ : UniqueDiffOn ℝ (centreTriangle u₁ (u₁+ℓ)) := uniqueDiffOn_centreTriangle hcb
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  obtain ⟨hdif, hfix, -, -⟩ := C3Gauge.loc4Gauge_diffeomorphism hcb hsQ hcQ
  change IsIncrDiffeoOn 3 (coneGauge r u₁ ℓ)
    (Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) (Icc u₁ (u₁+ℓ))
    (coneGauge r u₁ ℓ '' Icc u₁ (u₁+ℓ)) at hdif
  change coneGauge r u₁ ℓ u₁ = u₁ at hfix
  have hcont : ContinuousOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) := hdif.contDiffOn.continuousOn
  have hv' : v ∈ coneGauge r u₁ ℓ '' Icc u₁ (u₁+ℓ) := by
    have hv2 : v ∈ Icc (coneGauge r u₁ ℓ u₁) (coneGauge r u₁ ℓ (u₁+ℓ)) := by
      rw [hfix]
      refine ⟨hv.1, ?_⟩
      have h2 := hv.2
      unfold cnConeLength at h2
      linarith
    exact intermediate_value_Icc hcb.le hcont hv2
  have hw : Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v ∈ Icc u₁ (u₁+ℓ) :=
    hdif.mapsTo_inv hv'
  have hu : Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) u₁ = u₁ := by
    have h := hdif.leftInvOn (left_mem_Icc.mpr hcb.le)
    rw [hfix] at h
    exact h
  have hwb : Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v ∈ Icc u₁ b :=
    ⟨hw.1, hw.2.trans hℓb⟩
  simp only [cnField, hu]
  exact representative_modelDatum hinj himage hF hwb

/-- Graph node GT-CT-PERS-L#J-open: the CTX-VC
cone equation holds for every representative of the source interval datum. -/
theorem representative_vcCone {Λ R u₁ ℓ b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hQD : centreTriangle u₁ (u₁+ℓ) ⊆ D)
    (hℓb : u₁ + ℓ ≤ b) (hinj : InjOn (fun v => r (u₁,v)) (Icc u₁ b))
    (himage : (fun v => r (u₁,v)) '' Icc u₁ b = Icc 0 (r (u₁,b)))
    {F : ℝ → ℝ}
    (hF : ∀ x, F x.1 = areaRadiusDatumInterval r φ u₁ b hinj himage x) :
    ∀ v ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ),
      (cnTriple Ω r φ u₁ ℓ).2.2 ((v - u₁) / 2, (u₁ + v) / 2) =
        F (C3xCont212.coneRadius u₁ (cnTriple Ω r φ u₁ ℓ) v) := by
  intro v hv
  have hq : rhoTInv ((v - u₁) / 2, (u₁ + v) / 2) = (u₁, v) := by
    simp only [rhoTInv, Prod.mk.injEq]
    constructor <;> ring
  change pullbackRhoT (cnField r u₁ ℓ φ) ((v - u₁) / 2, (u₁ + v) / 2) =
    F (pullbackRhoT (cnField r u₁ ℓ r) ((v - u₁) / 2, (u₁ + v) / 2))
  simp only [pullbackRhoT, Function.comp_apply, hq]
  exact representative_cnDatum hdev hℓ hQD hℓb hinj himage hF v hv

end CriticalCollapse.Pers259.Repaired
