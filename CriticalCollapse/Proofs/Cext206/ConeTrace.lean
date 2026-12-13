module

public import CriticalCollapse.Proofs.Cext206.Normalized

@[expose] public section
namespace CriticalCollapse.Cext206
open Set CentreExt CextO2 CtxGs187 Ctx202 Loc4 Loc4b DoubleNull
open _root_.CriticalCollapse.Inv

/-- Graph node CTX-NEAR, exact cone datum: the affine outgoing trace consumed by MT1/MT2 is exactly
the source normalized cone datum d composed with the inverse gauge.
The gauge inverse at the vertex is proved from the development. -/
theorem ctxNear_coneTrace_eq {Λ R c ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hdev : IsDevelopment 2 Λ R d D Ω r φ) (hℓ : 0 < ℓ)
    (hsub : centreTriangle c (c+ℓ) ⊆ D) :
    outgoingTraceData (cnTriple Ω r φ c ℓ).2.2 c = cnConeData r φ c ℓ := by
  have hcb : c < c+ℓ := by linarith
  have hQ := uniqueDiffOn_centreTriangle hcb
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hsub hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs
    (regularCentre_of_development hdev) hsub hQ
  obtain ⟨hdif,hfc,_,_⟩ := C3Gauge.loc4Gauge_diffeomorphism hcb hsQ hcQ
  have hfi := hdif.leftInvOn (show c ∈ Icc c (c+ℓ) from ⟨le_rfl,hcb.le⟩)
  rw [hfc] at hfi
  change Function.invFunOn (coneGauge r c ℓ) (Icc c (c+ℓ)) c = c at hfi
  have he : ∀ x : ℝ, rhoTInv (traceLine c x) = (c,c+x) := by
    intro x
    ext <;> dsimp [rhoTInv,traceLine] <;> ring
  rw [outgoingTraceData_eq]
  funext x
  simp only [cnTriple,pullbackRhoT,Function.comp_def,he,cnField,cnConeData]
  rw [hfi]

end CriticalCollapse.Cext206
