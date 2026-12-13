module

public import CriticalCollapse.Proofs.Pers251.CnCompetitor
public import CriticalCollapse.Proofs.C3xCont212.Causality
public import CriticalCollapse.Proofs.CextO2.Monotonicity

@[expose] public section

/-!
# GT-CT-PERS-L#J-open: inputs of CTX-VC at the restart vertex

Source: L.780-790 (step 5 of the J-argument). With `τ ∈ J` and the
restart vertex `u₁ := τ − η₀`, the hypotheses of CTX-VC "with `s := τ` in local centre-normalised
coordinates" are (L.788-790): `X ∈ 𝒰` on `Δ(u₁,τ)` with `F ∈ C^{2,β}` (from `τ ∈ J` and
CTX-GC(d)); the cone datum `φ_c` with `r(u₁,τ) < r(u₁,τ+ε₀′)`; and `η₀ ≤ η̄`. This file proves,
in the carriers of the `Core239.ctxVc`: the old-triangle finiteness `top₂(Δ(u₁,τ)) < ∞`
from `τ ∈ J` (L.788, the input of CTX-GC(d)); the cone-datum identity `hcone`
(`φ̄(u₁,v̄) = φ_c(r̄(u₁,v̄))`, L.786, L.791); and the radius gap `hgap`
(`r(u₁,τ) < r(u₁,τ+ε₀′)`, L.789), the area radius being gauge invariant.
-/

namespace CriticalCollapse.Pers251

open Set CtxGs187 Ctx202 CentreExt CextO CextO2 BdBondi DoubleNull
open scoped ENNReal

/-- GT-CT-PERS-L#J-open: for `τ ∈ J` the old triangle
`Δ(u₁,τ) ⊆ Δ(0,τ)`, `0 ≤ u₁ < τ`, has `top₂(Δ(u₁,τ)) < ∞` in the model gauge
(`top₂` is monotone under inclusion of carriers). -/
theorem gtCtPersL_jOpen_oldTriangle_finite {Λ R a α u₁ τ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hτ : τ ∈ Ioo 0 a) (hu : 0 ≤ u₁) (huτ : u₁ < τ)
    (hfin : truncatedTopTwo α τ Ω r φ < ⊤) :
    topTwo α (rhoTDomain (centreTriangle u₁ τ))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤ := by
  have hTD := truncatedTriangle_subset_lowerRegion hdev hfill hτ.2
  have hsub : centreTriangle 0 τ ⊆ D := fun p hp => (hTD hp).2.2.2
  have hsol := hdev.2.2.2.2.2.1
  unfold truncatedTopTwo at hfin
  refine lt_of_le_of_lt ?_ hfin
  apply topTwo_mono (Q := rhoTDomain (centreTriangle u₁ τ))
    (D := rhoTDomain (centreTriangle 0 τ))
    (fun q hq => ⟨hu.trans hq.1, hq.2.1, hq.2.2⟩)
    (uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle huτ))
    (uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle hτ.1))
  · exact contDiffOn_pullbackRhoT ((hsol.2.2.1.log
      (fun p hp => (hsol.2.2.2.2.2.1 p hp).ne')).mono hsub)
  · exact contDiffOn_pullbackRhoT (hsol.2.2.2.1.mono hsub)
  · exact contDiffOn_pullbackRhoT (hsol.2.2.2.2.1.mono hsub)

/-- GT-CT-PERS-L#J-open: the inverse of the local
centre-normalised gauge map of `Δ(u₁,u₁+ℓ)` fixes the vertex and sends the barred endpoint
`u₁+δ` back to `u₁+ℓ`. -/
theorem gtCtPersL_jOpen_gaugeInverse {Λ R u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hQD : centreTriangle u₁ (u₁+ℓ) ⊆ D) :
    Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) u₁ = u₁ ∧
    Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) (u₁ + cnConeLength r u₁ ℓ) = u₁ + ℓ := by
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
  constructor
  · have h := hdif.leftInvOn (left_mem_Icc.mpr hcb.le)
    rw [hfix] at h
    exact h
  · have he : u₁ + cnConeLength r u₁ ℓ = coneGauge r u₁ ℓ (u₁+ℓ) := by
      unfold cnConeLength
      ring
    rw [he]
    exact hdif.leftInvOn (right_mem_Icc.mpr hcb.le)

/-- GT-CT-PERS-L#J-open: the cone-datum hypothesis of
CTX-VC for the development in the local centre-normalised gauge of
`Δ(u₁,u₁+ℓ) ⊆ D` and `ψ := φ_c` on `{u₁} × [u₁,b]`, `u₁+ℓ ≤ b`, `χ` injective on `[u₁,b]`:
`φ̄_X(u₁,v̄) = φ_c(r̄_X(u₁,v̄))` for `v̄ ∈ [u₁, u₁+δ]`. -/
theorem gtCtPersL_jOpen_vcCone {Λ R u₁ ℓ b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hQD : centreTriangle u₁ (u₁+ℓ) ⊆ D)
    (hℓb : u₁ + ℓ ≤ b) (hinj : InjOn (fun v => r (u₁,v)) (Icc u₁ b)) :
    ∀ v ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ),
      (cnTriple Ω r φ u₁ ℓ).2.2 ((v - u₁) / 2, (u₁ + v) / 2) =
        areaRadiusDatum r φ u₁ b (C3xCont212.coneRadius u₁ (cnTriple Ω r φ u₁ ℓ) v) := by
  intro v hv
  have hq : rhoTInv ((v - u₁) / 2, (u₁ + v) / 2) = (u₁, v) := by
    simp only [rhoTInv, Prod.mk.injEq]
    constructor <;> ring
  change pullbackRhoT (cnField r u₁ ℓ φ) ((v - u₁) / 2, (u₁ + v) / 2) =
    areaRadiusDatum r φ u₁ b (pullbackRhoT (cnField r u₁ ℓ r) ((v - u₁) / 2, (u₁ + v) / 2))
  simp only [pullbackRhoT, Function.comp_apply, hq]
  exact gtCtPersL_jOpen_cnDatum_eq hdev hℓ hQD hℓb hinj v hv

/-- GT-CT-PERS-L#J-open: the radius-gap hypothesis of CTX-VC,
`r(u₁,τ) < r(u₁,τ+ε₀′)`: the barred area radius at the barred endpoint of
`Δ(u₁,u₁+ℓ)` is `r(u₁,u₁+ℓ)`, which is `< r(u₁,b)` for `u₁+ℓ < b` when `Δ(u₁,b)` lies in the
region (strict monotonicity of `χ` from (K)). -/
theorem gtCtPersL_jOpen_vcGap {Λ R a K u₁ ℓ b : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hK : 0 < K) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓb : u₁ + ℓ < b) (hsub : centreTriangle u₁ b ⊆ lowerRegion a D) :
    C3xCont212.coneRadius u₁ (cnTriple Ω r φ u₁ ℓ) (u₁ + cnConeLength r u₁ ℓ) < r (u₁, b) := by
  have hQD : centreTriangle u₁ (u₁+ℓ) ⊆ D :=
    fun p hp => (hsub ⟨hp.1, hp.2.1, hp.2.2.trans hℓb.le⟩).2.2.2
  obtain ⟨hu, hend⟩ := gtCtPersL_jOpen_gaugeInverse hdev hℓ hQD
  have hq : rhoTInv ((u₁ + cnConeLength r u₁ ℓ - u₁) / 2,
      (u₁ + (u₁ + cnConeLength r u₁ ℓ)) / 2) = (u₁, u₁ + cnConeLength r u₁ ℓ) := by
    simp only [rhoTInv, Prod.mk.injEq]
    constructor <;> ring
  change pullbackRhoT (cnField r u₁ ℓ r) ((u₁ + cnConeLength r u₁ ℓ - u₁) / 2,
      (u₁ + (u₁ + cnConeLength r u₁ ℓ)) / 2) < r (u₁, b)
  simp only [pullbackRhoT, Function.comp_apply, hq, cnField, hu, hend]
  exact gtCtPersL_jOpen_coneRadius_strictMono hK hdev hb
    (fun v hv => hsub ⟨le_rfl, hv.1, hv.2⟩) ⟨by linarith, hℓb.le⟩ ⟨by linarith, le_rfl⟩ hℓb

end CriticalCollapse.Pers251
