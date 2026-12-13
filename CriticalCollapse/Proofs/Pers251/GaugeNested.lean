module

public import CriticalCollapse.Proofs.Pers251.ConeLength

@[expose] public section

/-!
# GT-CT-PERS-L#J-open: the local centre-normalised gauge of nested centre triangles

Source: L.667 (step 0 item 3) and L.787-791: CTX-VC is applied in
the local centre-normalised gauge of the old triangle `Δ(u₁,τ)`, and its output is compared with
`D` "in the local model gauge of the cone `{u₁}`" on the larger triangle `Δ(u₁, τ+ε)`. Both are
the gauge `Ψ(t) = u₁ + ∫_{u₁}^t 2∂_v r(s,s) ds` of the same development, so the gauge of
`Δ(u₁,u₁+ℓ₂)` restricts to the gauge of `Δ(u₁,u₁+ℓ₁)` on `[u₁,u₁+ℓ₁]` when `ℓ₁ ≤ ℓ₂` (the
within-triangle partials agree with the within-`D` partial on the diagonal).
-/

namespace CriticalCollapse.Pers251

open Set CtxGs187 Ctx202 CentreExt CextO2 BdBondi

/--: on the diagonal of a centre triangle `Δ(u₁,u₁+ℓ) ⊆ D`, the
within-triangle partial `∂_v r` is the within-`D` partial. -/
theorem gtCtPersL_jOpen_partialV_diagonal {Λ R u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hQD : centreTriangle u₁ (u₁+ℓ) ⊆ D) :
    ∀ s ∈ Icc u₁ (u₁+ℓ),
      partialV (centreTriangle u₁ (u₁+ℓ)) r (s,s) = partialV D r (s,s) := by
  intro s hs
  have hQ : UniqueDiffOn ℝ (centreTriangle u₁ (u₁+ℓ)) :=
    uniqueDiffOn_centreTriangle (by linarith)
  have hr1 : DifferentiableOn ℝ r D :=
    hdev.2.2.2.2.2.1.2.2.2.1.differentiableOn (by norm_num)
  have hsQ : (s,s) ∈ centreTriangle u₁ (u₁+ℓ) := ⟨hs.1, le_rfl, hs.2⟩
  exact Model2.partialV_subset hQD hQ hsQ (hr1 _ (hQD hsQ))

/-- GT-CT-PERS-L#J-open: for nested centre triangles
`Δ(u₁,u₁+ℓ₁) ⊆ Δ(u₁,u₁+ℓ₂) ⊆ D`, the local centre-normalised gauge maps agree on
`[u₁, u₁+ℓ₁]`. -/
theorem gtCtPersL_jOpen_coneGauge_nested {Λ R u₁ ℓ₁ ℓ₂ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ₁ : 0 < ℓ₁) (hℓ : ℓ₁ ≤ ℓ₂) (hQD : centreTriangle u₁ (u₁+ℓ₂) ⊆ D) :
    EqOn (coneGauge r u₁ ℓ₁) (coneGauge r u₁ ℓ₂) (Icc u₁ (u₁+ℓ₁)) := by
  intro t ht
  have hQD₁ : centreTriangle u₁ (u₁+ℓ₁) ⊆ D :=
    fun p hp => hQD ⟨hp.1, hp.2.1, by linarith [hp.2.2]⟩
  have h₁ := gtCtPersL_jOpen_partialV_diagonal hdev hℓ₁ hQD₁
  have h₂ := gtCtPersL_jOpen_partialV_diagonal hdev (by linarith) hQD
  unfold coneGauge C3Gauge.loc4GaugeMap Gt05b.centreGauge
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  have hs₁ : s ∈ Icc u₁ (u₁+ℓ₁) := ⟨hs.1, hs.2.trans ht.2⟩
  have hs₂ : s ∈ Icc u₁ (u₁+ℓ₂) := ⟨hs.1, by linarith [hs₁.2]⟩
  simp only [h₁ s hs₁, h₂ s hs₂]

/-- GT-CT-PERS-L#J-open: the centre-normalised cone length
of the smaller triangle is the image of its endpoint under the gauge of the larger one. -/
theorem gtCtPersL_jOpen_cnConeLength_nested {Λ R u₁ ℓ₁ ℓ₂ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ₁ : 0 < ℓ₁) (hℓ : ℓ₁ ≤ ℓ₂) (hQD : centreTriangle u₁ (u₁+ℓ₂) ⊆ D) :
    u₁ + cnConeLength r u₁ ℓ₁ = coneGauge r u₁ ℓ₂ (u₁+ℓ₁) := by
  have h := gtCtPersL_jOpen_coneGauge_nested hdev hℓ₁ hℓ hQD (right_mem_Icc.mpr (by linarith))
  unfold cnConeLength
  rw [← h]
  ring

end CriticalCollapse.Pers251
