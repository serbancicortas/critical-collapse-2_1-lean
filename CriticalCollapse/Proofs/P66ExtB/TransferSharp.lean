module

public import CriticalCollapse.Proofs.P66ExtB.Corner

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-TRANS (P66-CLOSE §3.2 T-r): multiplication by the
actual first Jacobian preserves the sharp kappa_J comparison constants.
No higher-derivative comparison constant is substituted for kappa_J. -/
theorem transferredRadius_sharpBounds {S T : Set ℝ} {R V : ℝ → ℝ}
    {L C K P : ℝ} (hK : 0 < K) (hL : 0 ≤ L) (hP : 0 ≤ P)
    (hS : UniqueDiffOn ℝ S) (hR : ContDiffOn ℝ 1 R T)
    (hV : ContDiffOn ℝ 1 V S) (hMap : MapsTo V S T)
    (hJ : ∀ w ∈ S, K⁻¹ ≤ derivWithin V S w ∧ derivWithin V S w ≤ K)
    (hSlope : ∀ v ∈ T, L*P ≤ derivWithin R T v ∧ derivWithin R T v ≤ C*P) :
    ∀ w ∈ S, L/K*P ≤ derivWithin (fun w => R (V w)) S w ∧
      derivWithin (fun w => R (V w)) S w ≤ K*C*P := by
  intro w hw
  have hder := (hR.differentiableOn (by norm_num) (V w) (hMap hw)).hasDerivWithinAt.comp
    w (hV.differentiableOn (by norm_num) w hw).hasDerivWithinAt hMap
  simp only [Function.comp_def] at hder
  rw [hder.derivWithin (hS w hw)]
  obtain ⟨hJl,hJu⟩ := hJ w hw
  obtain ⟨hRl,hRu⟩ := hSlope (V w) (hMap hw)
  have hJ0 : 0 ≤ derivWithin V S w := (inv_pos.mpr hK).le.trans hJl
  have hR0 : 0 ≤ derivWithin R T (V w) := (mul_nonneg hL hP).trans hRl
  constructor
  · calc
      L/K*P = (L*P)*K⁻¹ := by ring
      _ ≤ derivWithin R T (V w)*derivWithin V S w :=
        mul_le_mul hRl hJl (inv_pos.mpr hK).le hR0
  · calc
      _ ≤ (C*P)*K := mul_le_mul hRu hJu hJ0 (hR0.trans hRu)
      _ = K*C*P := by ring

end CriticalCollapse.P66ExtB
