module

public import CriticalCollapse.Proofs.Ctx202.GaugeCarriers

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set CtxGs187 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b

/-- Graph node CTX-GC (698): the new normalized
carriers satisfy the exact landed step-0 kappa bound, with the source
constant and the barred radial weight/domain. -/
theorem ctxGc_normalizedKappa {Λ R a K u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (ha : 0 ≤ a) (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : LowerBounds K (lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    LowerOrderSizeBound Λ (kappaWitness K |geometryBound K a (|Λ|)| |Λ|)
      (rhoTDomain (cnNullDomain r u₁ ℓ))
      (pullbackRhoT (cnLapseSquared Ω r u₁ ℓ))
      (cnTriple Ω r φ u₁ ℓ).1 (cnTriple Ω r φ u₁ ℓ).2.2
      (avgI 0 (partialU (rhoTDomain (cnNullDomain r u₁ ℓ)) (cnTriple Ω r φ u₁ ℓ).1)) := by
  exact ctxPersStep0_normalizedKappaBound ha hdev hb (by linarith) hsub

/-- Graph node CTX-GC: the exact logarithmic
lapse chain identity, under the source diffeomorphism's injectivity and
positive first derivatives on the two coordinates. -/
theorem ctxGc_logLapse_chain {Ω r : ℝ × ℝ → ℝ} {u₁ ℓ : ℝ}
    (hinj : InjOn (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)))
    {p : ℝ × ℝ} (hp : p ∈ centreTriangle u₁ (u₁+ℓ))
    (hΩ : 0 < Ω p)
    (hu : 0 < derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) p.1)
    (hv : 0 < derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) p.2) :
    Real.log (Ω p) =
      Real.log (cnLapseSquared Ω r u₁ ℓ (coneGauge r u₁ ℓ p.1,coneGauge r u₁ ℓ p.2))+
      Real.log (derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) p.1)+
      Real.log (derivWithin (coneGauge r u₁ ℓ) (Icc u₁ (u₁+ℓ)) p.2) := by
  have h1 : p.1 ∈ Icc u₁ (u₁+ℓ) := ⟨hp.1,hp.2.1.trans hp.2.2⟩
  have h2 : p.2 ∈ Icc u₁ (u₁+ℓ) := ⟨hp.1.trans hp.2.1,hp.2.2⟩
  simp only [cnLapseSquared,cnInv_coneGauge hinj h1,cnInv_coneGauge hinj h2,Prod.mk.eta]
  rw [Real.log_div hΩ.ne' (mul_ne_zero hu.ne' hv.ne'),Real.log_mul hu.ne' hv.ne']
  ring

end CriticalCollapse.Ctx202
