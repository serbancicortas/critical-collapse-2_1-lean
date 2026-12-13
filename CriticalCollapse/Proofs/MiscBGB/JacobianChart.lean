module

public import CriticalCollapse.Proofs.MiscBGB.IntegralChart
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace CriticalCollapse.MiscBGB
open Set

/-- Paper L2686-L2688: the complete positive Jacobian conclusion of
tilde-V comparability supplies strict monotonicity and the inverse
interval/endpoint identities for the actual integral coordinate. -/
theorem stripOutgoingCoordinate_inverse_of_jacobian {uE c eps v k : ℝ}
    {gamma d : ℝ → ℝ} (hv : v ≤ 0) (hk : 0 < k)
    (hd : ∀ z ∈ Icc v 0,
      HasDerivWithinAt (stripOutgoingCoordinate uE c eps gamma) (d z) (Icc v 0) z ∧
      k ≤ d z) :
    let chi := stripOutgoingCoordinate uE c eps gamma
    let inverse := Function.invFunOn chi (Icc v 0)
    chi v ≤ 0 ∧ inverse 0 = 0 ∧ inverse (chi v) = v ∧
    (∀ w ∈ Icc (chi v) 0, inverse w ∈ Icc v 0 ∧ chi (inverse w) = w) := by
  dsimp only
  let chi := stripOutgoingCoordinate uE c eps gamma
  have hc : ContinuousOn chi (Icc v 0) := fun z hz => (hd z hz).1.continuousWithinAt
  have hm : StrictMonoOn chi (Icc v 0) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc v 0) hc
    · intro z hz
      exact (hd z (interior_subset hz)).1.mono interior_subset
    · intro z hz
      exact hk.trans_le (hd z (interior_subset hz)).2
  have h0 : chi 0 = 0 := stripOutgoingCoordinate_zero _ _ _ _
  have hcv : chi v ≤ 0 := by
    have hh := hm.monotoneOn (left_mem_Icc.mpr hv) (right_mem_Icc.mpr hv) hv
    rw [h0] at hh
    exact hh
  have himage : chi '' Icc v 0 = Icc (chi v) 0 := by
    have hh := hc.image_Icc_of_monotoneOn hv hm.monotoneOn
    rw [h0] at hh
    exact hh
  refine ⟨hcv, ?_, hm.injOn.leftInvOn_invFunOn (left_mem_Icc.mpr hv), ?_⟩
  · have hh := hm.injOn.leftInvOn_invFunOn (right_mem_Icc.mpr hv)
    change Function.invFunOn chi (Icc v 0) (chi 0) = 0 at hh
    rw [h0] at hh
    exact hh
  · intro w hw
    have hwim : w ∈ chi '' Icc v 0 := himage.symm ▸ hw
    exact ⟨Function.invFunOn_mem hwim, Function.invFunOn_eq hwim⟩

end CriticalCollapse.MiscBGB
