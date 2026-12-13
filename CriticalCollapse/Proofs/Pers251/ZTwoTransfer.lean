module

public import CriticalCollapse.Proofs.Pers251.GaugeNested
public import CriticalCollapse.Proofs.Gc229.GcDWide
public import CriticalCollapse.Proofs.Znorm186.H2FixedPoint

@[expose] public section

/-!
# GT-CT-PERS-L#J-open: transfer of the finite `Z₂` of the CTX-VC solution to the development

Source: L.791: the CTX-VC solution has finite Hölder norms
(`Z₂(Σ(G*)) < ∞`, CTX-VC conclusion) and coincides with `D` in the local gauge of the cone `{u₁}`
(GT-18′, GT-19); "its finiteness transfers to the global model gauge by CTX-GC(d)". The first half of
that transfer is recorded here: once the development in the local centre-normalised gauge equals
the CTX-VC solution on `Δ(u₁,u₁+δ)`, its `Z₂^cn` is the `Z₂` of that solution on `Δ_J`, hence
finite. The second half is `gtCtPersL_jOpen_modelTopTwo_of_cnFinite` (CnReturn.lean).
-/

namespace CriticalCollapse.Pers251

open Set CtxGs187 Ctx202 CentreExt CextO2 BdBondi Loc4 ReadyD179
open scoped ENNReal

/--: `Z₂^cn` is the `Z₂` of C3-X on the `(ρ̄,t̄)` image of the triangle
(the `weightedSize_eq_zTop` identification). -/
theorem gtCtPersL_jOpen_zTwoCn_eq (α : ℝ) (Ω r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ) :
    zTwoCn α Ω r φ u₁ ℓ =
      zTwo α (rhoTDomain (cnNullDomain r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ) := by
  unfold zTwoCn CtxSmall.levelTwoSize zTwo
  rw [Znorm186.weightedSize_eq_zTop, Znorm186.weightedSize_eq_zTop,
    Znorm186.weightedSize_eq_zTop]

/-- A null-coordinate field equal on `S` to a `(ρ,t)` field pulled back to null coordinates has,
after the `(ρ,t)` pullback, that `(ρ,t)` field on `rhoTDomain S`. -/
theorem gtCtPersL_jOpen_pullback_eq {f g : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (h : EqOn f (g ∘ rhoTMap) S) : EqOn (pullbackRhoT f) g (rhoTDomain S) := by
  intro q hq
  have hfq := h hq
  simp only [pullbackRhoT, Function.comp_apply] at hfq ⊢
  rw [hfq, rhoTMap_rhoTInv]

/-- GT-CT-PERS-L#J-open: if the development in the local
centre-normalised gauge of `Δ(u₁,u₁+ℓ)` (a triangle in the region) coincides on `Δ(u₁,u₁+δ)` with
a `(ρ̄,t̄)` triple `(Y₁,Y₂,Y₃)` (radius, logarithmic lapse, scalar) of finite `Z₂` on `Δ_J`, then
`Z₂^cn < ∞`. -/
theorem gtCtPersL_jOpen_zTwoCn_of_eq {Λ R a u₁ ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ Y₁ Y₂ Y₃ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D)
    (h₁ : EqOn (cnField r u₁ ℓ r) (Y₁ ∘ rhoTMap)
      (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)))
    (h₂ : EqOn (cnLapseSquared Ω r u₁ ℓ) (fun p => Real.exp (Y₂ (rhoTMap p)))
      (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)))
    (h₃ : EqOn (cnField r u₁ ℓ φ) (Y₃ ∘ rhoTMap)
      (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)))
    (hz : zTwo α (deltaJ u₁ (cnConeLength r u₁ ℓ)) (Y₁, Y₂, Y₃) < ⊤) :
    zTwoCn α Ω r φ u₁ ℓ < ⊤ := by
  obtain ⟨-, htri, -, -⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  have hE : rhoTDomain (cnNullDomain r u₁ ℓ) = deltaJ u₁ (cnConeLength r u₁ ℓ) := by
    rw [htri]
    exact C3Gauge.loc4Gauge_deltaJ _ _
  rw [gtCtPersL_jOpen_zTwoCn_eq, hE]
  have e₁ : EqOn (cnTriple Ω r φ u₁ ℓ).1 Y₁ (deltaJ u₁ (cnConeLength r u₁ ℓ)) := by
    rw [← C3Gauge.loc4Gauge_deltaJ]
    exact gtCtPersL_jOpen_pullback_eq h₁
  have e₂ : EqOn (cnTriple Ω r φ u₁ ℓ).2.1 Y₂ (deltaJ u₁ (cnConeLength r u₁ ℓ)) := by
    rw [← C3Gauge.loc4Gauge_deltaJ]
    intro q hq
    have hfq := h₂ hq
    simp only [cnTriple, pullbackRhoT, Function.comp_apply]
    rw [hfq]
    simp only [rhoTMap_rhoTInv, Real.log_exp]
  have e₃ : EqOn (cnTriple Ω r φ u₁ ℓ).2.2 Y₃ (deltaJ u₁ (cnConeLength r u₁ ℓ)) := by
    rw [← C3Gauge.loc4Gauge_deltaJ]
    exact gtCtPersL_jOpen_pullback_eq h₃
  unfold zTwo at hz ⊢
  rw [Znorm186.zTop_congr e₁, Znorm186.zTop_congr e₂, Znorm186.zTop_congr e₃]
  exact hz

/-- GT-CT-PERS-L#J-open: from the CTX-VC output on
`Δ(u₁, u₁+δ)`, `δ` the centre-normalised cone length of `Δ(u₁,u₁+ℓ)` (a triangle in the region
with `u₁+ℓ ≤ b`, `χ` injective on `[u₁,b]`): its GT-18′/GT-19 uniqueness clause with cone datum
`φ_c` identifies it with the development in the local centre-normalised gauge, and its finite `Z₂`
gives `Z₂^cn(Δ(u₁,u₁+ℓ)) < ∞`. -/
theorem gtCtPersL_jOpen_zTwoCn_of_vcUnique {Λ R a u₁ ℓ b α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ Y₁ Y₂ Y₃ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D)
    (hℓb : u₁ + ℓ ≤ b) (hinj : InjOn (fun v => r (u₁,v)) (Icc u₁ b))
    (huniq : ∀ (O r' φ' : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 2 Λ (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)) O r' φ' →
      DoubleNull.HasRegularCentreOn Λ (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ))
        centerLine O r' →
      (∀ t ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ),
        partialV (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)) r' (t, t) = 1 / 2) →
      (∀ t ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ), O (t, t) = 1) →
      (∀ v ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ),
        φ' (u₁, v) = areaRadiusDatum r φ u₁ b (r' (u₁, v))) →
      EqOn r' (Y₁ ∘ rhoTMap) (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)) ∧
      EqOn O (fun p => Real.exp (Y₂ (rhoTMap p)))
        (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)) ∧
      EqOn φ' (Y₃ ∘ rhoTMap) (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)))
    (hz : zTwo α (deltaJ u₁ (cnConeLength r u₁ ℓ)) (Y₁, Y₂, Y₃) < ⊤) :
    zTwoCn α Ω r φ u₁ ℓ < ⊤ := by
  have hQD : centreTriangle u₁ (u₁+ℓ) ⊆ D := fun p hp => (hsub hp).2.2.2
  obtain ⟨h₁, h₂, h₃⟩ := gtCtPersL_jOpen_cnFields_eq_of_unique hdev hℓ hQD hℓb hinj huniq
  exact gtCtPersL_jOpen_zTwoCn_of_eq hΛ hdev hℓ hsub h₁ h₂ h₃ hz

/-- GT-CT-PERS-L#J-open: the restart triangle is finite in the
model gauge once the CTX-VC output is identified with the development (`zTwoCn_of_vcUnique`) and
`Ψ‴ ∈ C^β` on `[u₁,u₁+ℓ]` (CTX-GC(d)). -/
theorem gtCtPersL_jOpen_restart_of_vcUnique {Λ R a u₁ ℓ b α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ Y₁ Y₂ Y₃ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D)
    (hℓb : u₁ + ℓ ≤ b) (hinj : InjOn (fun v => r (u₁,v)) (Icc u₁ b))
    (hG3 : ZClass.holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
      (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) < ⊤)
    (huniq : ∀ (O r' φ' : ℝ × ℝ → ℝ),
      IsDoubleNullSolution 2 Λ (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)) O r' φ' →
      DoubleNull.HasRegularCentreOn Λ (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ))
        centerLine O r' →
      (∀ t ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ),
        partialV (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)) r' (t, t) = 1 / 2) →
      (∀ t ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ), O (t, t) = 1) →
      (∀ v ∈ Icc u₁ (u₁ + cnConeLength r u₁ ℓ),
        φ' (u₁, v) = areaRadiusDatum r φ u₁ b (r' (u₁, v))) →
      EqOn r' (Y₁ ∘ rhoTMap) (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)) ∧
      EqOn O (fun p => Real.exp (Y₂ (rhoTMap p)))
        (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)) ∧
      EqOn φ' (Y₃ ∘ rhoTMap) (centreTriangle u₁ (u₁ + cnConeLength r u₁ ℓ)))
    (hz : zTwo α (deltaJ u₁ (cnConeLength r u₁ ℓ)) (Y₁, Y₂, Y₃) < ⊤) :
    CextO.topTwo α (rhoTDomain (centreTriangle u₁ (u₁+ℓ)))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤ :=
  gtCtPersL_jOpen_modelTopTwo_of_cnFinite hα hdev hℓ hsub hG3
    (gtCtPersL_jOpen_zTwoCn_of_vcUnique hΛ hdev hℓ hsub hℓb hinj huniq hz)

end CriticalCollapse.Pers251
