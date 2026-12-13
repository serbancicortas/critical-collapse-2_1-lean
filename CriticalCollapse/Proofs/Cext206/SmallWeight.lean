module

public import CriticalCollapse.Proofs.YClass.Basic

@[expose] public section
namespace CriticalCollapse.Cext206
open Set

/-- Graph node CTX-GC(c): the vertex
weighted alpha quotient of a Lipschitz function has the exact small
width factor δ^(1−β), β=α−1/2, used by the near-step absorption. -/
theorem ctxGc_weighted_lipschitz_small {α δ B x y : ℝ} {f : ℝ → ℝ}
    (hα : α ≤ 1) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hx : x ∈ Ioc 0 δ) (hy : y ∈ Icc 0 δ)
    (hlip : |f x-f y| ≤ B*|x-y|) :
    x^(1/2:ℝ)*|f x-f y| ≤ δ^(3/2-α)*B*|x-y|^α := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self,abs_zero,mul_zero]
    positivity
  have hd : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  have hlen : |x-y| ≤ δ := abs_le.mpr ⟨by linarith [hx.1,hx.2,hy.1,hy.2],by linarith [hx.1,hx.2,hy.1,hy.2]⟩
  have hhalf : x^(1/2:ℝ) ≤ δ^(1/2:ℝ) := Real.rpow_le_rpow hx.1.le hx.2 (by norm_num)
  have hp : |x-y|^(1-α) ≤ δ^(1-α) := Real.rpow_le_rpow hd.le hlen (by linarith)
  have hsplit : |x-y| = |x-y|^(1-α)*|x-y|^α := by
    rw [← Real.rpow_add hd]
    simp
  calc _ ≤ x^(1/2:ℝ)*(B*|x-y|) := mul_le_mul_of_nonneg_left hlip (Real.rpow_nonneg hx.1.le _)
       _ = x^(1/2:ℝ)*(B*(|x-y|^(1-α)*|x-y|^α)) := by rw [← hsplit]
       _ ≤ δ^(1/2:ℝ)*(B*(δ^(1-α)*|x-y|^α)) := by gcongr
       _ = δ^(3/2-α)*B*|x-y|^α := by
         rw [show δ^(1/2:ℝ)*(B*(δ^(1-α)*|x-y|^α)) =
           (δ^(1/2:ℝ)*δ^(1-α))*B*|x-y|^α by ring,← Real.rpow_add hδ]
         rw [show (1/2:ℝ)+(1-α)=3/2-α by ring]

end CriticalCollapse.Cext206
