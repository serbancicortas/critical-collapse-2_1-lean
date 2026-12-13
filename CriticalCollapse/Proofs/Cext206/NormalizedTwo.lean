module

public import CriticalCollapse.Proofs.Ctx202.GaugeClass
public import CriticalCollapse.Proofs.Cext206.NormalizedScalar
public import CriticalCollapse.Proofs.Cext206.MetricFinite
public import CriticalCollapse.Proofs.Cext206.TraceHolder

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO CextO2 CtxGs187 Ctx202 Loc4 Loc4b ReadyD179
open scoped ENNReal

/-- Graph node CTX-GC(d) / CTX-NEAR:
the actual model top₂ finiteness implies all normalized Z₂ finiteness
and the exact centre second-jet Holder finiteness. Normalization and
metric representation discharge these premises; the gauge has only
the C³ regularity supplied by the source development. -/
theorem ctxNear_normalizedTwo_finite {Λ R a K c ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 ≤ a) (hα : 1/2 < α ∧ α < 1)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : BdBondi.LowerBounds K (BdBondi.lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hsub : centreTriangle c (c+ℓ) ⊆ BdBondi.lowerRegion a D)
    (hfin : topTwo α (rhoTDomain (centreTriangle c (c+ℓ)))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤)
    (hδ1 : cnConeLength r c ℓ ≤ 1) :
    let δ := cnConeLength r c ℓ
    let X := cnTriple Ω r φ c ℓ
    let F := fun t => cnField r c ℓ φ (t,t)
    zTwo α (deltaJ c δ) X < ⊤ ∧
      ZClass.holderSemi1 (α-1/2) (Icc c (c+δ))
        (iteratedDerivWithin 2 F (Icc c (c+δ))) < ⊤ := by
  obtain ⟨hδ,_,hX,_⟩ := ctxNear_normalized_inputs hΛ ha hdev hb hℓ hℓ1 hsub
  have hQD : centreTriangle c (c+ℓ) ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := ctxNear_normalizedScalarTwo_finite hdev hℓ hQD ⟨hα.1.le,hα.2.le⟩ hfin
  obtain ⟨_,htri,_,_⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  rw [htri,C3Gauge.loc4Gauge_deltaJ] at hs
  have hz := (ctxNear_geometry_finite_of_scalar hδ hδ1 hα.1 hα.2 hX hs).2.2
  exact ⟨hz,ctxNear_centreTrace_holder_finite hδ hX hz.ne⟩

end CriticalCollapse.Cext206
