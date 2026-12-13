module

public import CriticalCollapse.Proofs.Upg277.ForwardSource

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set CextO

/-- Graph nodes H4-AREA and H4-GLUE (H4-CHECK L44–49, L271):
compact interior smoothness supplies the missing finite bound between
the centre and the matching curve. Thus a Region II singular bound near
zero extends to the whole negative cone, with an epsilon-dependent
constant chosen before the coordinate. -/
theorem h4Area_compactInterior_bound {n : ℕ} {a c : ℝ} {g4 : ℝ → ℝ}
    (_hac : a ≤ c) (hc : c < 0)
    (hRIISM : ContinuousOn g4 (Ico a 0))
    (hH4RII : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ico c 0,
      |g4 x| ≤ C*(1+|x|^(forwardHolderExponent n-1))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Ico a 0,
      |g4 x| ≤ C*(1+|x|^(forwardHolderExponent n-1)) := by
  obtain ⟨C,hC,hbound⟩ := hH4RII
  have hsub : Icc a c ⊆ Ico a 0 := fun _ hx => ⟨hx.1,hx.2.trans_lt hc⟩
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hRIISM.mono hsub)
  let K := max B 0+C
  have hK : 0 ≤ K := add_nonneg (le_max_right _ _) hC
  have hCK : C ≤ K := le_add_of_nonneg_left (le_max_right B 0)
  refine ⟨K,hK,?_⟩
  intro x hx
  by_cases hxc : c ≤ x
  · exact (hbound x ⟨hxc,hx.2⟩).trans (mul_le_mul_of_nonneg_right hCK (by positivity))
  · have hxbound : |g4 x| ≤ K := by
      have hh := hB x ⟨hx.1,(not_le.mp hxc).le⟩
      rw [Real.norm_eq_abs] at hh
      exact hh.trans ((le_max_left B 0).trans (le_add_of_nonneg_right hC))
    exact hxbound.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (show 1 ≤ 1+|x|^(forwardHolderExponent n-1) from
          le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)) hK)

end CriticalCollapse.H4Glue

namespace CriticalCollapse.H4Glue
open Set Filter Topology

/-- Graph node H4-AREA#interior-smooth (H4-CHECK L44–49, L271):
the fourth jet taken in the full closed cone is continuous on its smooth
negative portion. The within-domain derivatives agree locally at the
centre endpoint as well as at interior points. -/
theorem h4Area_fourth_continuous_interior {a b : ℝ} {φ : ℝ → ℝ}
    (_ha : a < 0) (hb : 0 ≤ b)
    (hRIISM : ContDiffOn ℝ (⊤ : ℕ∞) φ (Ico a 0)) :
    ContinuousOn (iteratedDerivWithin 4 φ (Icc a b)) (Ico a 0) := by
  have heq : EqOn (iteratedDerivWithin 4 φ (Icc a b))
      (iteratedDerivWithin 4 φ (Ico a 0)) (Ico a 0) := by
    intro x hx
    have hset : Icc a b =ᶠ[𝓝 x] Ico a 0 := by
      filter_upwards [Iio_mem_nhds hx.2] with y hy
      apply propext
      exact ⟨fun h => ⟨h.1,hy⟩,fun h => ⟨h.1,hy.le.trans hb⟩⟩
    exact congrArg (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => ℝ) ℝ => A (fun _ => 1))
      (iteratedFDerivWithin_congr_set (𝕜 := ℝ) (f := φ) hset 4)
  have hc := hRIISM.continuousOn_iteratedDerivWithin (m := 4) (by simp)
    (uniqueDiffOn_Ico a 0)
  exact hc.congr (fun x hx => heq hx)

end CriticalCollapse.H4Glue
