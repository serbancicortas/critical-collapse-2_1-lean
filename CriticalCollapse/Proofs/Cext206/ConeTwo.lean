module

public import CriticalCollapse.Proofs.Cext206.NormalizedScalar
public import CriticalCollapse.Proofs.Cext206.ConeTrace
public import CriticalCollapse.Proofs.Ctx202.GaugeClass
public import CriticalCollapse.Proofs.Ctx202.GaugeNorms
public import CriticalCollapse.Proofs.Mt2Fix201.Trace

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO CextO2 CtxGs187 Ctx202 Loc4 Loc4b DoubleNull YClass
open _root_.CriticalCollapse.Inv
open scoped ENNReal

/-- Graph node CTX-GC(c,d): finite model
 top₂ gives Y membership of the actual normalized vertex-cone datum,
with INV-prime's explicit norm bound. This does not assume either
normalized Z₂ finiteness or a quantitative gauge-conversion estimate. -/
theorem ctxGc_normalizedCone_memY_of_topTwo {Λ R a c ℓ α : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α ∧ α < 1)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hℓ : 0 < ℓ)
    (hsub : centreTriangle c (c+ℓ) ⊆ BdBondi.lowerRegion a D)
    (hfin : topTwo α (rhoTDomain (centreTriangle c (c+ℓ)))
      (pullbackRhoT (fun p => Real.log (Ω p))) (pullbackRhoT r) (pullbackRhoT φ) < ⊤) :
    let δ := cnConeLength r c ℓ
    let ψ := (cnTriple Ω r φ c ℓ).2.2
    MemY α δ (cnConeData r φ c ℓ) ∧
      yNorm α δ (cnConeData r φ c ℓ) ≤
        4*(fieldCkNorm 2 (deltaJ c δ) ψ+
          fieldCombinedSemi 2 (α-1/2) α (deltaJ c δ) ψ) ∧
      coneYSize α δ (cnConeData r φ c ℓ) < ⊤ := by
  have hQD : centreTriangle c (c+ℓ) ⊆ D := fun p hp => (hsub hp).2.2.2
  obtain ⟨hδ,htri,_,hclass⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  have hs := ctxNear_normalizedScalarTwo_finite hdev hℓ hQD ⟨hα.1.le,hα.2.le⟩ hfin
  rw [htri,C3Gauge.loc4Gauge_deltaJ] at hs
  have ht := Mt2Fix201.trace_mem_bound hα.1 hδ hclass.2.2.1 hs.ne
  rw [ctxNear_coneTrace_eq hdev hℓ hQD] at ht
  exact ⟨ht.1,ht.2,(coneYSize_eq ht.1).trans_lt ENNReal.ofReal_lt_top⟩

end CriticalCollapse.Cext206
