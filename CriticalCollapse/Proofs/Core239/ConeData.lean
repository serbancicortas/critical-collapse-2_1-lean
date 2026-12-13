module

public import CriticalCollapse.Proofs.Core239.Estimates

@[expose] public section
namespace CriticalCollapse.Core239
open Set Loc4 GtCt14 Gt13 Abel GtCore148

/-- Graph node GT-CT-CORE, A-FP (GT-CT-FP): the actual centre solution has the
prescribed cone data exactly when its trace is fixed by the Abel map.
The residual is assumed C¹ only in this algebraic helper; CORE-GEN
supplies that regularity by its proved Y composition and trace clauses. -/
theorem coneData_iff_fixedPoint {Λ δ : ℝ} {F φd : ℝ → ℝ}
    (hδ : 0 < δ) {X : Triple} (hSigma : X ∈ classUJ Λ F 0 δ)
    (hres : ContDiffOn ℝ 1 (fun v =>
      φd (centreConeRadius X v)-centreCorrection δ X v)
      (Icc 0 δ)) :
    (∀ v ∈ Icc 0 δ, X.2.2 (v/2,v/2) =
      φd (centreConeRadius X v)) ↔
    EqOn F (abelInverse δ (fun v => φd (centreConeRadius X v) - centreCorrection δ X v)) (Icc 0 δ) := by
  let g := fun v => φd (centreConeRadius X v)-
    centreCorrection δ X v
  have hinv := gt13_abelInversion hδ hres
  have hF := gtCtFp_centreTrace_regular hSigma
  constructor
  · intro hd
    apply hinv.2.2.2.2 F hF.continuousOn
    intro v hv
    have he := gtCtFp_coneTrace hδ hSigma v hv
    have hdata := hd v hv
    change centreField F (0,v) = g v
    dsimp [g]
    linarith only [he,hdata]
  · intro hfix v hv
    have he := gtCtFp_coneTrace hδ hSigma v hv
    have hp : (0,v) ∈ domainOfDependence (δ/2) :=
      ⟨le_rfl,hv.1,by linarith [hv.2]⟩
    have hAF := gt13_centreField_congr hfix hp
    have hi := hinv.2.2.2.1 hv
    change centreField (abelInverse δ (fun v => φd (centreConeRadius X v) - centreCorrection δ X v)) (0,v) = g v at hi
    have hg : centreField F (0,v) = g v := hAF.trans hi
    dsimp only [g] at hg
    linarith only [he,hg]


end CriticalCollapse.Core239
