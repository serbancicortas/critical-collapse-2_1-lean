module

public import CriticalCollapse.Proofs.Upg277.CompositionTame
public import CriticalCollapse.Proofs.ZClass.Basic

@[expose] public section
namespace CriticalCollapse.Upg277
open Set ZClass

/-- Graph node C3-UPG(iv), source metric comparison
(470–472): the ambient product norm is bounded by
the source Euclidean rho-t distance. -/
theorem c3Upg_norm_sub_le_zDist (x y : ℝ × ℝ) : ‖x-y‖ ≤ zDist x y := by
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs] using
    max_le (abs_fst_sub_le_zDist x y) (abs_snd_sub_le_zDist x y)

/-- Graph node C3-UPG(iv), low Holder conversion
: a fixed diameter converts a Lipschitz increment
to exponent beta, with an explicit coefficient depending only on the
diameter and exponent. -/
theorem c3Upg_distance_le_holder {d D β : ℝ} (hd : 0 ≤ d) (hD : 0 ≤ D)
    (hdD : d ≤ D) (hβ : β ≤ 1) : d ≤ D^(1-β)*d^β := by
  by_cases hd0 : d=0
  · rw [hd0]
    positivity
  have hdpos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
  calc d = d^(1-β)*d^β := by rw [← Real.rpow_add hdpos]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hd hdD (by linarith)) (Real.rpow_nonneg hd _)

/-- Graph node C3-UPG(iv), low chart Lipschitz estimate
: the first tensor cap on a convex domain controls
the full chart increment, without choosing a compact derivative cap. -/
theorem c3Upg_map_lipschitz_of_first_tensor
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {ψ : E → F} {B : ℝ}
    (hS : UniqueDiffOn ℝ S) (hc : Convex ℝ S) (hψ : ContDiffOn ℝ 1 ψ S)
    (hb : ∀ z ∈ S, ‖iteratedFDerivWithin ℝ 1 ψ S z‖ ≤ B)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) : ‖ψ x-ψ y‖ ≤ B*‖x-y‖ := by
  apply hc.norm_image_sub_le_of_norm_fderivWithin_le (hψ.differentiableOn (by norm_num)) ?_ hy hx
  intro z hz
  simpa only [norm_iteratedFDerivWithin_one ψ (hS z hz)] using hb z hz

end CriticalCollapse.Upg277
