module

public import CriticalCollapse.Proofs.CtxGs187.Carriers
public import CriticalCollapse.Proofs.CextO2.LocalGauge

@[expose] public section

namespace CriticalCollapse.CtxGs187

open Set CentreExt CextO2 BdBondi
open scoped ENNReal

/-- CTX-GC, clause (a), first two parts: the cone formula and
the `c(K)` jet bounds of `Ψ`. In the §2.7 model-gauge setting (development, `0 < a ≤ 2R`,
(K) on the region) and for every centre triangle `Δ(u₁,u₁+ℓ)`, `0 < ℓ ≤ 1`, in the region:
`Ψ` is injective on `[u₁,u₁+ℓ]` with `Ψ(u₁) = u₁` and `H_c ∘ Ψ = H_m` there (so
`Ψ = H_c^{-1} ∘ H_m` on `[u₁,u₁+ℓ]`), and `Ψ' ∈ [c, c^{-1}]`, `|Ψ''| ≤ c^{-1}` with
`c = c(K) > 0` fixed by `(K,a,|Λ|)` (through `K₁`) before the fields and the triangle.
Derivatives are within `[u₁,u₁+ℓ]`. -/
theorem ctxGc_coneFormula_jets (K a L : ℝ) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω2 r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ),
      |Λ| = L → 0 < a → a ≤ 2*R →
      IsDevelopment 2 Λ R d D Ω2 r φ →
      LowerBounds K (lowerRegion a D) D Ω2 r φ →
      0 < ℓ → ℓ ≤ 1 → centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D →
      (InjOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) ∧ coneGauge r u₁ ℓ u₁ = u₁ ∧
        ∀ v ∈ Icc u₁ (u₁+ℓ),
          cnConeRadius r u₁ ℓ (coneGauge r u₁ ℓ v) = modelConeRadius r u₁ v) ∧
      (∀ v ∈ Icc u₁ (u₁+ℓ),
        c ≤ derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v ∧
        derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v ≤ c⁻¹ ∧
        |derivWithin (derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) (Icc u₁ (u₁+ℓ)) v| ≤
          c⁻¹) := by
  let G := |geometryBound K a L|
  have hG : 0 ≤ G := abs_nonneg _
  let X := 2*K + K/2 + 2*G
  have hX : 0 < X := by positivity
  refine ⟨X⁻¹, inv_pos.mpr hX, ?_⟩
  intro Λ R d D Ω2 r φ u₁ ℓ hL _ha _haR hdev hb hℓ _hℓ1 hsub
  rw [inv_inv]
  have hcb : u₁ < u₁ + ℓ := by linarith
  obtain ⟨_, hfc, hd1, hd2⟩ := ctxPersStep0_localGauge_jets hdev hb hcb hsub
  -- the inverse of the LOC4-GAUGE map on the interval
  have hQ : UniqueDiffOn ℝ (centreTriangle u₁ (u₁+ℓ)) := uniqueDiffOn_centreTriangle hcb
  have hQD : centreTriangle u₁ (u₁+ℓ) ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hQD hQ
  obtain ⟨hF, -, -, -⟩ := C3Gauge.loc4Gauge_diffeomorphism hcb hsQ hcQ
  have hinv : LeftInvOn (Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))
      (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) := hF.leftInvOn
  have hfc' : coneGauge r u₁ ℓ u₁ = u₁ := hfc
  have hu₁ : u₁ ∈ Icc u₁ (u₁+ℓ) := ⟨le_rfl, hcb.le⟩
  refine ⟨⟨hinv.injOn, hfc', ?_⟩, ?_⟩
  · intro v hv
    have h1 : Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) u₁ = u₁ := by
      have := hinv hu₁
      rwa [hfc'] at this
    simp only [cnConeRadius, cnField, modelConeRadius, h1, hinv hv]
  · intro v hv
    obtain ⟨-, hlo, hhi⟩ := hd1 v hv
    obtain ⟨-, h2⟩ := hd2 v hv
    have hGL : |geometryBound K a (|Λ|)| = G := by simp only [G, hL]
    rw [hGL] at h2
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans ?_ hlo
      rw [inv_le_comm₀ hX (by positivity)]
      have : (2/K)⁻¹ = K/2 := by rw [inv_div]
      rw [this]
      dsimp only [X]
      linarith
    · exact hhi.trans (by dsimp only [X]; linarith)
    · exact h2.trans (by dsimp only [X]; linarith)

end CriticalCollapse.CtxGs187
