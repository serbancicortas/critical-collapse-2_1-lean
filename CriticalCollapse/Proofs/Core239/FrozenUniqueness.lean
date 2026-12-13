module

public import CriticalCollapse.Proofs.Core239.ClassUJUniqueness
public import CriticalCollapse.Proofs.C3Gauge.Normalized

@[expose] public section
namespace CriticalCollapse.Core239
open Set CentreExt DoubleNull GtCore148 GtMisc Loc4 GtCt14 SmallSet2.Unique

/-- Graph node CTX-VC, unrestricted frozen-carrier uniqueness
(653): an arbitrary classical C² regular-centre
solution in the centre-normalized gauge with the same area-radius
cone data equals the constructed source solution. The competitor
has no trace Holder or lower-norm premise and need not agree on
an old triangle. All its derivatives are within the closed domain. -/
theorem ctxVc_frozenUniqueness {Λ t₀ δ : ℝ} {F ψ : ℝ → ℝ} {Y : Triple}
    {O r φ : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hY : Y ∈ classUJ Λ F t₀ δ)
    (hdY : ∀ v ∈ Icc t₀ (t₀ + δ),
      Y.2.2 ((v - t₀) / 2, (t₀ + v) / 2) = ψ (C3xCont212.coneRadius t₀ Y v))
    (hs : IsDoubleNullSolution 2 Λ (centreTriangle t₀ (t₀ + δ)) O r φ)
    (hc : HasRegularCentreOn Λ (centreTriangle t₀ (t₀ + δ)) centerLine O r)
    (hn : ∀ t ∈ Icc t₀ (t₀ + δ), partialV (centreTriangle t₀ (t₀ + δ)) r (t, t) = 1 / 2)
    (hO : ∀ t ∈ Icc t₀ (t₀ + δ), O (t, t) = 1)
    (hd : ∀ v ∈ Icc t₀ (t₀ + δ), φ (t₀, v) = ψ (r (t₀, v))) :
    EqOn r (toNullField Y.1) (centreTriangle t₀ (t₀ + δ)) ∧
      EqOn O (fun p => Real.exp (toNullField Y.2.1 p)) (centreTriangle t₀ (t₀ + δ)) ∧
      EqOn φ (toNullField Y.2.2) (centreTriangle t₀ (t₀ + δ)) := by
  let Z : Triple := (pullbackRhoT r, (fun q => Real.log (pullbackRhoT O q)), pullbackRhoT φ)
  have hZ : Z ∈ classUJ Λ (fun t => φ (t, t)) t₀ δ :=
    (C3Gauge.loc4Gauge_classUJ hΛ hδ hs hc hn hO).2
  have hpoint (v : ℝ) : rhoTInv ((v - t₀) / 2, (t₀ + v) / 2) = (t₀, v) := by
    ext <;> dsimp [rhoTInv] <;> ring
  have hdZ : ∀ v ∈ Icc t₀ (t₀ + δ),
      Z.2.2 ((v - t₀) / 2, (t₀ + v) / 2) = ψ (C3xCont212.coneRadius t₀ Z v) := by
    intro v hv
    change pullbackRhoT φ ((v - t₀) / 2, (t₀ + v) / 2) =
      ψ (pullbackRhoT r ((v - t₀) / 2, (t₀ + v) / 2))
    simpa only [pullbackRhoT, Function.comp_def, hpoint] using hd v hv
  have he := ctxVc_classUJ_unique hΛ hδ hZ hY hdZ hdY
  have hm (p : ℝ × ℝ) (hp : p ∈ centreTriangle t₀ (t₀ + δ)) :
      rhoTMap p ∈ deltaJ t₀ δ := gtCt14Uniqueness_nullMaps hp
  refine ⟨?_, ?_, ?_⟩ <;> intro p hp
  · simpa only [Z, pullbackRhoT, toNullField, Function.comp_def, rhoTInv_rhoTMap]
      using he.1 (hm p hp)
  · have hh := congrArg Real.exp (he.2.1 (hm p hp))
    have hpO : 0 < O p := hs.2.2.2.2.2.1 p hp
    simpa only [Z, pullbackRhoT, toNullField, Function.comp_def, rhoTInv_rhoTMap,
      Real.exp_log hpO] using hh
  · simpa only [Z, pullbackRhoT, toNullField, Function.comp_def, rhoTInv_rhoTMap]
      using he.2.2 (hm p hp)

end CriticalCollapse.Core239
