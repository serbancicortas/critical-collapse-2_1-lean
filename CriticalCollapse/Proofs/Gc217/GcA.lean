module

public import CriticalCollapse.Proofs.Gc217.PsiThird

@[expose] public section

/-!
# CTX-GC(a), all three bullets

Source: L.680-688. Assembles the cone formula and the `c(K)` jet
bounds (re-derived here from the step-0 gauge jets `ctxPersStep0_localGauge_jets`,
without the `0 < a ≤ 2R` premises of the `CtxGs187.ctxGc_coneFormula_jets`) with
`ctxGc_psiSecond_holder` and `ctxGc_psiThird_holder`.
-/

namespace CriticalCollapse.Gc217

open Set ZClass CtxGs187 Ctx202 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull
open scoped ENNReal

/-- CTX-GC, clause (a): in the §2.7 model-gauge setting
(development, `Λ < 0`, (K) on the region `Δ(0,a)`), for every centre triangle `Δ(u₁,u₁+ℓ)`,
`0 < ℓ ≤ 1`, in the region, with `H_m = 2r(u₁,·)`, `H_c = 2r̄(u₁,·)`:
`Ψ` is injective on `[u₁,u₁+ℓ]`, `Ψ(u₁) = u₁`, `H_c ∘ Ψ = H_m` there (`Ψ = H_c⁻¹ ∘ H_m`);
`Ψ′ ∈ [c,c⁻¹]`, `|Ψ″| ≤ c⁻¹`; `[Ψ″]_β ≤ C(1 + [∂_v²r(u₁,·)]_β + [∂_v̄²r̄(u₁,·)]_β)`;
`|Ψ‴| + [Ψ‴]_β ≤ C(1 + |∂_v³r(u₁,·)| + [∂_v³r(u₁,·)]_β + |∂_v̄³r̄(u₁,·)| + [∂_v̄³r̄(u₁,·)]_β)`,
`β = α − 1/2`, within-interval derivatives on `[u₁,u₁+ℓ]` and `[u₁,Ψ(u₁+ℓ)]`.
`c > 0` and `C` depend only on `(K,a,|Λ|)` (and `α` for `C`), fixed before the fields. -/
theorem ctxGc_a (K a L α : ℝ) (hK : 0 < K) (hα : 1/2 < α) (hα1 : α < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (Λ R : ℝ) (d : ℝ → ℝ) (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ) (u₁ ℓ : ℝ),
      Λ < 0 → |Λ| = L → IsDevelopment 2 Λ R d D Ω r φ →
      LowerBounds K (lowerRegion a D) D Ω r φ →
      0 < ℓ → ℓ ≤ 1 → centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D →
      (InjOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) ∧ coneGauge r u₁ ℓ u₁ = u₁ ∧
        ∀ v ∈ Icc u₁ (u₁+ℓ),
          cnConeRadius r u₁ ℓ (coneGauge r u₁ ℓ v) = modelConeRadius r u₁ v) ∧
      (∀ v ∈ Icc u₁ (u₁+ℓ),
        c ≤ derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v ∧
        derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) v ≤ c⁻¹ ∧
        |derivWithin (derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) (Icc u₁ (u₁+ℓ)) v| ≤ c⁻¹) ∧
      holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
          (iteratedDerivWithin 2 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) ≤
        ENNReal.ofReal C * (1 +
          holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
            (iteratedDerivWithin 2 (fun v => r (u₁,v)) (Icc u₁ (u₁+ℓ))) +
          holderSemi1 (α-1/2) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
            (iteratedDerivWithin 2 (fun vb => cnField r u₁ ℓ r (u₁,vb))
              (Icc u₁ (u₁+cnConeLength r u₁ ℓ)))) ∧
      supNorm1 (Icc u₁ (u₁+ℓ)) (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) +
        holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
          (iteratedDerivWithin 3 (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ))) ≤
        ENNReal.ofReal C * (1 +
          supNorm1 (Icc u₁ (u₁+ℓ))
            (iteratedDerivWithin 3 (fun v => r (u₁,v)) (Icc u₁ (u₁+ℓ))) +
          holderSemi1 (α-1/2) (Icc u₁ (u₁+ℓ))
            (iteratedDerivWithin 3 (fun v => r (u₁,v)) (Icc u₁ (u₁+ℓ))) +
          supNorm1 (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
            (iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb))
              (Icc u₁ (u₁+cnConeLength r u₁ ℓ))) +
          holderSemi1 (α-1/2) (Icc u₁ (u₁+cnConeLength r u₁ ℓ))
            (iteratedDerivWithin 3 (fun vb => cnField r u₁ ℓ r (u₁,vb))
              (Icc u₁ (u₁+cnConeLength r u₁ ℓ)))) := by
  obtain ⟨C2, hC2, h2⟩ := ctxGc_psiSecond_holder K a L α hK hα hα1
  obtain ⟨C3, hC3, h3⟩ := ctxGc_psiThird_holder K a L α hK hα hα1
  let G := |geometryBound K a L|
  have hG : 0 ≤ G := abs_nonneg _
  let X := 2*K + K/2 + 2*G
  have hX : 0 < X := by positivity
  refine ⟨X⁻¹, C2 + C3, inv_pos.mpr hX, by linarith, ?_⟩
  intro Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub
  rw [inv_inv]
  have hcb : u₁ < u₁ + ℓ := by linarith
  obtain ⟨-, hfc, hd1, hd2⟩ := ctxPersStep0_localGauge_jets hdev hb hcb hsub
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
  have hC2le : ENNReal.ofReal C2 ≤ ENNReal.ofReal (C2 + C3) := ENNReal.ofReal_le_ofReal (by linarith)
  have hC3le : ENNReal.ofReal C3 ≤ ENNReal.ofReal (C2 + C3) := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨⟨hinv.injOn, hfc', ?_⟩, ?_, ?_, ?_⟩
  · intro v hv
    have h1 : Function.invFunOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) u₁ = u₁ := by
      have := hinv hu₁
      rwa [hfc'] at this
    simp only [cnConeRadius, cnField, modelConeRadius, h1, hinv hv]
  · intro v hv
    obtain ⟨-, hlo, hhi⟩ := hd1 v hv
    obtain ⟨-, h2'⟩ := hd2 v hv
    have hGL : |geometryBound K a (|Λ|)| = G := by simp only [G, hL]
    rw [hGL] at h2'
    refine ⟨?_, ?_, ?_⟩
    · refine le_trans ?_ hlo
      rw [inv_le_comm₀ hX (by positivity)]
      have : (2/K)⁻¹ = K/2 := by rw [inv_div]
      rw [this]
      dsimp only [X]
      linarith
    · exact hhi.trans (by dsimp only [X]; linarith)
    · exact h2'.trans (by dsimp only [X]; linarith)
  · exact (h2 Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub).trans (mul_le_mul_left hC2le _)
  · exact (h3 Λ R d D Ω r φ u₁ ℓ hΛ hL hdev hb hℓ hℓ1 hsub).trans (mul_le_mul_left hC3le _)

end CriticalCollapse.Gc217
