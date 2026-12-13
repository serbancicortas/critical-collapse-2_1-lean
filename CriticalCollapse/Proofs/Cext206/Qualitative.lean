module

public import CriticalCollapse.Proofs.Cext206.Reverse
public import CriticalCollapse.Proofs.Cext206.NormalizedTwo
public import CriticalCollapse.Proofs.Cext206.GaugeTop

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO CextO2 CtxGs187 Ctx202 Loc4 Loc4b ReadyD179
open scoped ENNReal

/-- Graph node CTX-GC(d), actual qualitative equivalence
: on a source triangle meeting the small normalized
width condition, model top₂ is finite exactly when normalized Z₂ is
finite and the actual third gauge jet is β-Hölder. In the forward
implication the latter is proved solely from model radius jets. -/
theorem ctxGc_actual_qualitative_equivalence {Λ R a K c ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (ha : 0 ≤ a) (hα : 1/2 < α ∧ α < 1)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hb : BdBondi.LowerBounds K (BdBondi.lowerRegion a D) D Ω r φ)
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hsub : centreTriangle c (c+ℓ) ⊆ BdBondi.lowerRegion a D)
    (hδ1 : cnConeLength r c ℓ ≤ 1) :
    (topTwo α (rhoTDomain (centreTriangle c (c+ℓ)))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤) ↔
    (zTwo α (rhoTDomain (cnNullDomain r c ℓ)) (cnTriple Ω r φ c ℓ) < ⊤ ∧
      ZClass.holderSemi1 (α-1/2) (Icc c (c+ℓ))
        (iteratedDerivWithin 3 (coneGauge r c ℓ) (Icc c (c+ℓ))) < ⊤) := by
  have hQD : centreTriangle c (c+ℓ) ⊆ D := fun p hp => (hsub hp).2.2.2
  constructor
  · intro hfin
    refine ⟨?_,ctxGc_actualGauge_third_holder_of_topTwo hdev hb hℓ hsub hα hfin⟩
    obtain ⟨_,htri,_,_⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
    rw [htri,C3Gauge.loc4Gauge_deltaJ]
    exact (ctxNear_normalizedTwo_finite hΛ ha hα hdev hb hℓ hℓ1 hsub hfin hδ1).1
  · rintro ⟨hz,hg⟩
    exact ctxGc_modelTopTwo_finite_of_normalized hdev hℓ hQD hα hg hz

end CriticalCollapse.Cext206
