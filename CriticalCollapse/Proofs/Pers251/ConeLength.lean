module

public import CriticalCollapse.Proofs.Pers251.VcInputs

@[expose] public section

/-!
# GT-CT-PERS-L#J-open: size of the centre-normalised cone interval

Source: L.667 (step 0 item 3: the local centre-normalised gauge has
`G′ = 2a ∈ [2/K, 2K]`) and L.780 ("choose `η₀ ∈ (0,τ]` so small that, in the local
centre-normalised gauge with vertex `u₁ := τ − η₀`, the image of `η₀` is `≤ η̄(K₂)`"). The image
of `η₀` is the centre-normalised cone length `δ = Ψ(u₁+η₀) − u₁ = ∫_{u₁}^{u₁+η₀} 2∂_v r(s,s) ds`;
(K) gives `2η₀/K ≤ δ ≤ 2Kη₀`, so `δ ≤ η̄` as soon as `η₀ ≤ η̄/(2K)`: the choice of `η₀` is
possible once `η̄(K₂)` is uniform (GT-CT-PERS-L#K2-uniform).
-/

namespace CriticalCollapse.Pers251

open Set CtxGs187 Ctx202 CentreExt CextO2 BdBondi

/--: the centre-normalised cone length of `Δ(u₁,u₁+ℓ)` is the integral
of `2∂_v r(s,s)` over `[u₁, u₁+ℓ]`, with the within-triangle partial. -/
theorem gtCtPersL_jOpen_cnConeLength_eq (r : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ) :
    cnConeLength r u₁ ℓ =
      ∫ s in u₁..(u₁+ℓ), 2 * partialV (centreTriangle u₁ (u₁+ℓ)) r (s,s) := by
  unfold cnConeLength coneGauge C3Gauge.loc4GaugeMap Gt05b.centreGauge
  ring

/-- GT-CT-PERS-L#J-open: under (K) on the region, the
centre-normalised cone length of a centre triangle `Δ(u₁,u₁+ℓ)` in the region satisfies
`2ℓ/K ≤ δ ≤ 2Kℓ` (`Ψ′ = 2∂_v r(s,s) ∈ [2/K, 2K]`). -/
theorem gtCtPersL_jOpen_cnConeLength_bounds {Λ R a K u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    2 * K⁻¹ * ℓ ≤ cnConeLength r u₁ ℓ ∧ cnConeLength r u₁ ℓ ≤ 2 * K * ℓ := by
  have hQD : centreTriangle u₁ (u₁+ℓ) ⊆ D := fun p hp => (hsub hp).2.2.2
  have hcb : u₁ < u₁+ℓ := by linarith
  have hQ : UniqueDiffOn ℝ (centreTriangle u₁ (u₁+ℓ)) := uniqueDiffOn_centreTriangle hcb
  have hs := hdev.2.2.2.2.2.1
  have hr1 : DifferentiableOn ℝ r D := hs.2.2.2.1.differentiableOn (by norm_num)
  -- the integrand is continuous on the segment, hence integrable
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hrQ : ContDiffOn ℝ 1 r (centreTriangle u₁ (u₁+ℓ)) := hsQ.2.2.2.1.of_le (by norm_num)
  have hcont : ContinuousOn (fun s => 2 * partialV (centreTriangle u₁ (u₁+ℓ)) r (s,s))
      (Icc u₁ (u₁+ℓ)) := by
    have hc := (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hrQ) hsQ.2.1).continuousOn
    exact continuousOn_const.mul (hc.comp (continuous_id.prodMk continuous_id).continuousOn
      (fun s hs => ⟨hs.1, le_rfl, hs.2⟩))
  have hint : IntervalIntegrable (fun s => 2 * partialV (centreTriangle u₁ (u₁+ℓ)) r (s,s))
      MeasureTheory.volume u₁ (u₁+ℓ) :=
    hcont.intervalIntegrable_of_Icc hcb.le
  have hpt : ∀ s ∈ Icc u₁ (u₁+ℓ),
      2 * K⁻¹ ≤ 2 * partialV (centreTriangle u₁ (u₁+ℓ)) r (s,s) ∧
      2 * partialV (centreTriangle u₁ (u₁+ℓ)) r (s,s) ≤ 2 * K := by
    intro s hs
    have hsQ' : (s,s) ∈ centreTriangle u₁ (u₁+ℓ) := ⟨hs.1, le_rfl, hs.2⟩
    rw [Model2.partialV_subset hQD hQ hsQ' (hr1 _ (hQD hsQ'))]
    exact ⟨by linarith [hb.radiusVLower _ (hsub hsQ')], by linarith [hb.radiusVUpper _ (hsub hsQ')]⟩
  rw [gtCtPersL_jOpen_cnConeLength_eq]
  constructor
  · have h := intervalIntegral.integral_mono_on hcb.le intervalIntegrable_const hint
      (fun s hs => (hpt s hs).1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    calc 2 * K⁻¹ * ℓ = (u₁ + ℓ - u₁) * (2 * K⁻¹) := by ring
      _ ≤ _ := h
  · have h := intervalIntegral.integral_mono_on hcb.le hint intervalIntegrable_const
      (fun s hs => (hpt s hs).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    calc _ ≤ (u₁ + ℓ - u₁) * (2 * K) := h
      _ = 2 * K * ℓ := by ring

end CriticalCollapse.Pers251
