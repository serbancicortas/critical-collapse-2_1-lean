module

public import CriticalCollapse.Proofs.RiiEps.ModelBondi
public import CriticalCollapse.Proofs.RiiEps.EdgeErrors
public import CriticalCollapse.Proofs.Rrx294.ApproximateFields

@[expose] public section

namespace CriticalCollapse.RiiEps
open Set Gt36 Rrx294

/-- Graph node RIIE2-M (L.2655–2657 and L.2686): the approximate
fields on the transformed strip are the original approximate fields
with the outgoing Jacobian applied to the radius derivative.
The proof differentiates the prescribed radius traces using the
closed interval, including both endpoints. -/
theorem strip_approximate_rechart {L a uEnd VEnd V : ℝ}
    {D E : Set (ℝ × ℝ)} {O r r₀ : ℝ × ℝ → ℝ} {g₀ w : ℝ → ℝ} {J : ℝ}
    (hVE : VEnd < 0) (hV : V ∈ Icc VEnd 0)
    (hw : HasDerivWithinAt w J (Icc VEnd 0) V) (hJ : 0 < J)
    (hD : ∀ v ∈ Icc VEnd 0, (uEnd,w v) ∈ D)
    (hE : ∀ v ∈ Icc VEnd 0, (uEnd,v) ∈ E)
    (hr : DifferentiableOn ℝ r D) (hr₀ : DifferentiableOn ℝ r₀ E)
    (htrace : ∀ v ∈ Icc VEnd 0, r (uEnd,w v) = r₀ (uEnd,v))
    (hlapse : O (uEnd,w V) = g₀ V * partialV E r₀ (uEnd,V) / J)
    (hpos : 0 < partialV E r₀ (uEnd,V)) {u : ℝ} (hu : u < 0) :
    gammaApprox L a uEnd (bondiGamma D O r) (u,w V) =
      stripGammaA L a uEnd g₀ (u,V) ∧
    radiusVApprox L a uEnd (bondiGamma D O r) (partialV D r) (u,w V) =
      stripDvRA L a uEnd g₀ (fun v => partialV E r₀ (uEnd,v)) (u,V) / J := by
  have hrw := (hr _ (hD V hV)).hasFDerivWithinAt.comp_hasDerivWithinAt V
    ((hasDerivWithinAt_const V (Icc VEnd 0) uEnd).prodMk hw) hD
  have hrV := (hr₀ _ (hE V hV)).hasFDerivWithinAt.comp_hasDerivWithinAt V
    ((hasDerivWithinAt_const V (Icc VEnd 0) uEnd).prodMk
      (hasDerivAt_id V).hasDerivWithinAt) hE
  have hchain : J * partialV D r (uEnd,w V) = partialV E r₀ (uEnd,V) := by
    have hh := (uniqueDiffOn_Icc hVE V hV).eq_deriv _ hrw
      (hrV.congr htrace (htrace V hV))
    rw [show (0,J) = J • ((0,1) : ℝ × ℝ) by simp] at hh
    simpa only [partialV, ContinuousLinearMap.map_smul, smul_eq_mul] using hh
  have hrad : partialV D r (uEnd,w V) = partialV E r₀ (uEnd,V) / J := by
    apply (eq_div_iff hJ.ne').mpr
    simpa only [mul_comm] using hchain
  have hg : bondiGamma D O r (uEnd,w V) = g₀ V := by
    rw [bondiGamma, hlapse, hrad]
    field_simp
  have hga : gammaApprox L a uEnd (bondiGamma D O r) (u,w V) =
      stripGammaA L a uEnd g₀ (u,V) := by
    simp only [gammaApprox, invGammaApprox, stripGammaA, stripInvGammaWeight, hg]
  refine ⟨hga, ?_⟩
  have hU := Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) a
  rw [radiusVApprox, hrad, hg, hga, stripGammaA, stripDvRA]
  simp only [div_div_eq_mul_div]
  simp only [div_eq_mul_inv]
  calc
    _ = (|u| ^ a * (|u| ^ a)⁻¹) *
        (partialV E r₀ (uEnd,V) * J⁻¹ * stripInvGammaWeight L a uEnd g₀ (u,V) *
          (|uEnd| ^ a)⁻¹ * g₀ V) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hU.ne', one_mul]; ring

end CriticalCollapse.RiiEps
