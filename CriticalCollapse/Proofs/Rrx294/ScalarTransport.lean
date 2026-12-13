module

public import CriticalCollapse.Proofs.Rrx294.ApproximateFields
public import CriticalCollapse.Proofs.Rrx294.StripPointwise

@[expose] public section
namespace CriticalCollapse.Rrx294
open Set

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2726-2727): derivative of the positive
source square-root transport factor on the negative u interval. -/
theorem approximateSolutionStrip_sqrtFactor {T u : ℝ} (hT : 0 < T) (hu : u < 0) :
    HasDerivWithinAt (fun s : ℝ => Real.sqrt (T / |s|))
      (Real.sqrt (T / |u|) / (2 * |u|)) (Iio 0) u := by
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hratio : 0 < T / |u| := div_pos hT hU
  have h := ((hasDerivAt_const u T).div (hasDerivAt_abs_neg hu) hU.ne').sqrt hratio.ne'
  have hs := Real.sq_sqrt hratio.le
  have hsp : 0 < Real.sqrt (T / |u|) := Real.sqrt_pos.mpr hratio
  convert h.hasDerivWithinAt using 1
  change Real.sqrt (T / |u|) / (2 * |u|) =
    (0 * |u| - T * (-1)) / |u| ^ 2 / (2 * Real.sqrt (T / |u|))
  have hs' : Real.sqrt (T / |u|) ^ 2 * |u| = T := (eq_div_iff hU.ne').mp hs
  field_simp [hU.ne', hsp.ne']
  nlinarith only [hs']

/-- Graph node P:region-ii-epsilon-part-2-proposition#approximate-solution-strip
(arXiv v1 L.2726-2727): the outgoing derivative of the explicit approximate
scalar satisfies the source wave transport, computed within both source
intervals. This holds without any ambient ContDiff premise. -/
theorem approximateSolutionStrip_scalarTransport {uEnd VEnd u V : ℝ}
    (φ : ℝ × ℝ → ℝ) (SV : Set ℝ) (huEnd : uEnd < 0) (hu : u < 0) :
    HasDerivWithinAt
      (fun s => derivWithin (fun t => stripPhiA uEnd VEnd φ (s, t)) SV V)
      (derivWithin (fun t => stripPhiA uEnd VEnd φ (u, t)) SV V / (2 * |u|))
      (Iio 0) u := by
  have hfactor := approximateSolutionStrip_sqrtFactor (abs_pos.mpr huEnd.ne) hu
  have h := hfactor.mul_const (derivWithin (fun t => φ (uEnd, t)) SV V)
  have heq : ∀ s : ℝ,
      derivWithin (fun t => stripPhiA uEnd VEnd φ (s,t)) SV V =
        Real.sqrt (|uEnd| / |s|) * derivWithin (fun t => φ (uEnd,t)) SV V := by
    intro s
    simp only [stripPhiA, derivWithin_const_add, derivWithin_const_mul_field,
      derivWithin_sub_const]
  simp_rw [heq]
  convert h using 1
  ring

end CriticalCollapse.Rrx294
