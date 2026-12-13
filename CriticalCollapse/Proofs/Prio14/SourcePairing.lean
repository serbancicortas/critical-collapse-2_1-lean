module

public import CriticalCollapse.Proofs.MiscBGB.JacobianChart
public import CriticalCollapse.Proofs.SmallB151.RegionIIGeom
public import CriticalCollapse.Proofs.Rrx294.ApproximateWithin
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
namespace CriticalCollapse.Prio14
open Set MiscBGB Rrx294

/-- Graph node S2-K20, actual source-point pairing (arXiv v1 L.2745-2748).
The literal integral chart and its two-sided first Jacobian bounds give
strict monotonicity, the complete outgoing interval inclusion and the
coordinate upper bound. All edges use within-interval derivatives. -/
theorem source_pairing_of_jacobian {n : ℕ} {vE uE c eps k K : ℝ}
    {gamma : ℝ → ℝ} (hv : vE < 0) (hk : 0 < k)
    (hJac : ∀ W ∈ Icc (coordV n vE) 0,
      HasDerivWithinAt (stripOutgoingCoordinate uE c eps gamma)
        ((2 * |uE| ^ (c ^ 2) / gamma W) ^ (eps * (2 - eps)))
        (Icc (coordV n vE) 0) W ∧
      k ≤ (2 * |uE| ^ (c ^ 2) / gamma W) ^ (eps * (2 - eps)) ∧
      (2 * |uE| ^ (c ^ 2) / gamma W) ^ (eps * (2 - eps)) ≤ K) :
    let chi := stripOutgoingCoordinate uE c eps gamma
    chi (coordV n vE) < 0 ∧
    (∀ W ∈ Icc (coordV n vE) 0, |chi W| ≤ K * |W|) ∧
    ∀ uIn uEnd u v : ℝ, u ∈ Icc uIn uEnd → v ∈ Icc vE 0 →
      (u, chi (coordV n v)) ∈ strip2 uIn uEnd (chi (coordV n vE)) := by
  intro chi
  have hV := SmallB151.coordV_neg (n := n) hv
  have hc : ContinuousOn chi (Icc (coordV n vE) 0) :=
    fun W hW => (hJac W hW).1.continuousWithinAt
  have hm : StrictMonoOn chi (Icc (coordV n vE) 0) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hc
    · intro W hW
      exact (hJac W (interior_subset hW)).1.mono interior_subset
    · intro W hW
      exact hk.trans_le (hJac W (interior_subset hW)).2.1
  have hzero : chi 0 = 0 := stripOutgoingCoordinate_zero _ _ _ _
  have hneg : chi (coordV n vE) < 0 := by
    have H := hm (left_mem_Icc.mpr hV.le) (right_mem_Icc.mpr hV.le) hV
    rwa [hzero] at H
  refine ⟨hneg, ?_, ?_⟩
  · intro W hW
    have H := (convex_Icc (coordV n vE) 0).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hJac t ht).1)
      (fun t ht => by
        rw [Real.norm_eq_abs,abs_of_pos (hk.trans_le (hJac t ht).2.1)]
        exact (hJac t ht).2.2)
      hW (right_mem_Icc.mpr hV.le)
    change ‖chi 0 - chi W‖ ≤ K * ‖(0 : ℝ) - W‖ at H
    simpa only [hzero,zero_sub,norm_neg,Real.norm_eq_abs] using H
  · intro uIn uEnd u v hu hvr
    have hW : coordV n v ∈ Icc (coordV n vE) 0 := by
      refine ⟨?_,by unfold coordV; exact neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg _) _)⟩
      have ha : |v| ≤ |vE| := by
        rw [abs_of_nonpos hvr.2,abs_of_neg hv]
        exact neg_le_neg hvr.1
      unfold coordV
      exact neg_le_neg (Real.rpow_le_rpow (abs_nonneg _) ha (by positivity))
    rw [strip2_eq_prod]
    refine ⟨hu,hm.monotoneOn (left_mem_Icc.mpr hV.le) hW hW.1,?_⟩
    have H := hm.monotoneOn hW (right_mem_Icc.mpr hV.le) hW.2
    rwa [hzero] at H

end CriticalCollapse.Prio14
