module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.Bnc293

/-- Graph node BNC09-Rp-LOC#approx-cone-data:
the corner threshold may be shrunk, before epsilon and the approximant index,
to meet the explicit slope-width condition. It depends only on eta2 and KC. -/
theorem bnc09RpLoc_shrink_width {η2 KC : ℝ} (hη2 : 0 < η2) (hKC : 0 ≤ KC) :
    ∃ η2' : ℝ, 0 < η2' ∧ η2' ≤ η2 ∧ η2'/2 ≤ 1/(8*(KC+1)) := by
  refine ⟨min η2 (1/(4*(KC+1))),lt_min hη2 (by positivity),min_le_left _ _,?_⟩
  have he := min_le_right η2 (1/(4*(KC+1)))
  have hp : 0 < KC+1 := by linarith
  have hhalf : (1/(4*(KC+1)))/2 = 1/(8*(KC+1)) := by
    field_simp
    ring
  rw [← hhalf]
  exact div_le_div_of_nonneg_right he (by norm_num)

end CriticalCollapse.Bnc293
