module

public import CriticalCollapse.Proofs.Upg277.RestartAffineBound
public import CriticalCollapse.Proofs.Upg277.TrackedCoverBound

@[expose] public section
namespace CriticalCollapse.Upg277
open Set CentreExt DoubleNull Loc4b YClass ZClass CextO2 CextO3
open scoped ENNReal

/-- Graph node C3-UPG(iv), restriction to the source capped far cover
(619–622): the full far tracked bound restricts
with coefficient one, including the actual within-domain top jets. -/
theorem c3Upg_farCap_sum_le {a τ eta l0 α : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hη : 0 < eta) (hητ : eta ≤ τ) (hτa : τ < a) (hstep : eta=l0/4)
    (hr : ContDiffOn ℝ 4 r (c3RestartFar a τ eta l0))
    (hp : ContDiffOn ℝ 3 φ (c3RestartFar a τ eta l0))
    (hw : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) (c3RestartFar a τ eta l0)) :
    let B := rhoTDomain (c3RestartFarCap a τ eta l0)
    let Q := rhoTDomain (c3RestartFar a τ eta l0)
    c3xWeightedDerivativeSize 3 α B (pullbackRhoT φ)+
      c3xHolderDerivativeSize 4 (α-1/2) B (pullbackRhoT r)+
      c3xHolderDerivativeSize 3 (α-1/2) B (pullbackRhoT (fun p => Real.log (Ω p))) ≤
    c3xWeightedDerivativeSize 3 α Q (pullbackRhoT φ)+
      c3xHolderDerivativeSize 4 (α-1/2) Q (pullbackRhoT r)+
      c3xHolderDerivativeSize 3 (α-1/2) Q (pullbackRhoT (fun p => Real.log (Ω p))) := by
  dsimp only
  have ht : τ < min a (τ-eta+2*l0) := by apply lt_min hτa; linarith
  have hn : τ < min a (τ+3*l0/4) := by apply lt_min hτa; linarith
  have hQ : UniqueDiffOn ℝ (c3RestartFar a τ eta l0) :=
    (uniqueDiffOn_Icc (by linarith : (0:ℝ) < τ-eta+eta/4)).prod
      (uniqueDiffOn_Icc (by linarith : τ-eta/2 < min a (τ-eta+2*l0)))
  have hB : UniqueDiffOn ℝ (c3RestartFarCap a τ eta l0) := by
    rw [c3RestartFarCap_eq_rectangle hη.le hstep]
    exact (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc (by linarith))
  have hsub : rhoTDomain (c3RestartFarCap a τ eta l0) ⊆
      rhoTDomain (c3RestartFar a τ eta l0) := fun _ h => h.1
  exact add_le_add (add_le_add
    (Cxt273.weightedSize_mono_congr hsub (uniqueDiffOn_rhoTDomain hB)
      (uniqueDiffOn_rhoTDomain hQ) (contDiffOn_pullbackRhoT hp) (fun _ _ => rfl))
    (Cxt273.holderSize_mono_congr hsub (uniqueDiffOn_rhoTDomain hB)
      (uniqueDiffOn_rhoTDomain hQ) (contDiffOn_pullbackRhoT hr) (fun _ _ => rfl)))
    (Cxt273.holderSize_mono_congr hsub (uniqueDiffOn_rhoTDomain hB)
      (uniqueDiffOn_rhoTDomain hQ) (contDiffOn_pullbackRhoT hw) (fun _ _ => rfl))

end CriticalCollapse.Upg277
