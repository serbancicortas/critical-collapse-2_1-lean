module

public import CriticalCollapse.Proofs.Ctx202.GaugeClass
public import CriticalCollapse.Proofs.Ctx202.GaugeNorms
public import CriticalCollapse.Proofs.Ctx202.OneNorms

@[expose] public section
namespace CriticalCollapse.Ctx202
open Set CtxGs187 CtxSmall3 CentreExt CextO2 BdBondi Loc4 Loc4b DoubleNull YClass
open _root_.CriticalCollapse.Inv

/-- Graph node CTX-GC(c): the actual model and
normalized vertex-cone data both belong to Y1, and both no-branch extended
Y1 norms are finite. The quantitative uniform norm comparison remains open. -/
theorem ctxGc_cone_data_levelOne_class {Λ R a α u₁ ℓ : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hα : 1/2 < α) (hα1 : α < 1)
    (hdev : IsDevelopment 2 Λ R d D Ω r φ)
    (hℓ : 0 < ℓ) (hsub : centreTriangle u₁ (u₁+ℓ) ⊆ lowerRegion a D) :
    MemY1 α ℓ (modelConeData φ u₁) ∧
    MemY1 α (cnConeLength r u₁ ℓ) (cnConeData r φ u₁ ℓ) ∧
    coneYOneSize α ℓ (modelConeData φ u₁) < ⊤ ∧
    coneYOneSize α (cnConeLength r u₁ ℓ) (cnConeData r φ u₁ ℓ) < ⊤ := by
  let Q := centreTriangle u₁ (u₁+ℓ)
  let Ψ := coneGauge r u₁ ℓ
  let I := Icc u₁ (u₁+ℓ)
  have hcb : u₁ < u₁+ℓ := by linarith
  have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_centreTriangle hcb
  have hQD : Q ⊆ D := fun p hp => (hsub hp).2.2.2
  have hs := hdev.2.2.2.2.2.1
  have hsQ := Model2.isDoubleNullSolution_mono hs hQD hQ
  have hcQ := C3Gauge.loc4Gauge_regularCentre_restrict hs (regularCentre_of_development hdev) hQD hQ
  obtain ⟨hΨ,hfix,_,_⟩ := C3Gauge.loc4Gauge_diffeomorphism hcb hsQ hcQ
  change IsIncrDiffeoOn 3 Ψ (Function.invFunOn Ψ I) I (Ψ '' I) at hΨ
  change Ψ u₁ = u₁ at hfix
  have h0 : u₁ ∈ I := ⟨le_rfl,hcb.le⟩
  have hinv0 : Function.invFunOn Ψ I u₁ = u₁ := by
    have hh := hΨ.leftInvOn h0
    rwa [hfix] at hh
  obtain ⟨hlen,_,_,hclass⟩ := ctxGc_normalizedClass hΛ hdev hℓ hsub
  have hcoord (x : ℝ) : rhoTInv (outgoingTracePoint u₁ (u₁+x)) = (u₁,u₁+x) := by
    ext <;> dsimp [rhoTInv,outgoingTracePoint] <;> ring
  have heM : modelConeData φ u₁ = outgoingTraceData (pullbackRhoT φ) u₁ := by
    funext x
    simp only [modelConeData,outgoingTraceData,outgoingTrace,pullbackRhoT,Function.comp_apply,hcoord]
  have heC : cnConeData r φ u₁ ℓ = outgoingTraceData (cnTriple Ω r φ u₁ ℓ).2.2 u₁ := by
    funext x
    simp only [cnConeData,outgoingTraceData,outgoingTrace,cnTriple,pullbackRhoT,Function.comp_apply,hcoord,cnField]
    change φ (u₁,Function.invFunOn Ψ I (u₁+x)) =
      φ (Function.invFunOn Ψ I u₁,Function.invFunOn Ψ I (u₁+x))
    rw [hinv0]
  have hφM := contDiffOn_pullbackRhoT hsQ.2.2.2.2.1
  rw [C3Gauge.loc4Gauge_deltaJ] at hφM
  have hM : MemY1 α ℓ (modelConeData φ u₁) := by
    rw [heM]
    exact trace_mem_one hα hα1 hℓ hφM
  have hC : MemY1 α (cnConeLength r u₁ ℓ) (cnConeData r φ u₁ ℓ) := by
    rw [heC]
    exact trace_mem_one hα hα1 hlen hclass.2.2.1
  exact ⟨hM,hC,(coneYOneSize_eq hℓ hM).trans_lt ENNReal.ofReal_lt_top,
    (coneYOneSize_eq hlen hC).trans_lt ENNReal.ofReal_lt_top⟩

end CriticalCollapse.Ctx202
