module

public import CriticalCollapse.Proofs.Near256.OneMono
public import CriticalCollapse.Proofs.CtxGs187.Carriers
public import CriticalCollapse.Proofs.CextO3.Geometry

@[expose] public section
namespace CriticalCollapse.Near256
open Set CentreExt CextO CextO2 CextO3 CtxGs187 BdBondi ZClass

/-- Graph node CTX-NEAR: the node's global
level-one cap supplies the near-triangle cap used in normalized MT1. -/
theorem ctxNear_near_topOne_le {Λ R a α τ ε : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hε : 0 < ε) (hτ : 3*ε < τ) (hτa : τ < a) :
    modelTopOne α (nearTriangle ε τ) Ω r φ ≤ truncatedTopOne α τ Ω r φ := by
  have ht : 0 < τ := by linarith
  have hTD := truncatedTriangle_subset_lowerRegion hdev hfill hτa
  have hsub : centreTriangle 0 τ ⊆ D := fun _ hp => (hTD hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  apply topOne_mono (E := rhoTDomain (centreTriangle 0 τ))
    (fun p hp => ⟨by linarith [hp.1],hp.2.1,hp.2.2⟩)
    (uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle (show τ-3*ε < τ by linarith)))
    (uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle ht))
  · exact (contDiffOn_pullbackRhoT ((hs.2.2.1.log
      (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).mono hsub)).of_le (by norm_num)
  · exact (contDiffOn_pullbackRhoT (hs.2.2.2.1.mono hsub)).of_le (by norm_num)
  · exact (contDiffOn_pullbackRhoT (hs.2.2.2.2.1.mono hsub)).of_le (by norm_num)

/-- Graph node GT-CT-CEXT-O: truncated
top₂ finiteness supplies the near-triangle finiteness required by CTX-NEAR. -/
theorem ctxNear_near_topTwo_le {Λ R a α τ ε : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hfill : centreTriangle 0 a \ {(a,a)} ⊆ D)
    (hε : 0 < ε) (hτ : 3*ε < τ) (hτa : τ < a) :
    modelTopTwo α (nearTriangle ε τ) Ω r φ ≤ truncatedTopTwo α τ Ω r φ := by
  have ht : 0 < τ := by linarith
  have hTD := truncatedTriangle_subset_lowerRegion hdev hfill hτa
  have hsub : centreTriangle 0 τ ⊆ D := fun _ hp => (hTD hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  apply topTwo_mono (D := rhoTDomain (centreTriangle 0 τ))
    (fun p hp => ⟨by linarith [hp.1],hp.2.1,hp.2.2⟩)
    (uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle (show τ-3*ε < τ by linarith)))
    (uniqueDiffOn_rhoTDomain (uniqueDiffOn_centreTriangle ht))
  · exact contDiffOn_pullbackRhoT ((hs.2.2.1.log
      (fun p hp => (hs.2.2.2.2.2.1 p hp).ne')).mono hsub)
  · exact contDiffOn_pullbackRhoT (hs.2.2.2.1.mono hsub)
  · exact contDiffOn_pullbackRhoT (hs.2.2.2.2.1.mono hsub)

end CriticalCollapse.Near256
