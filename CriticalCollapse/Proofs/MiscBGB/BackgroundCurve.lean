module

public import CriticalCollapse.Proofs.MiscBGB.BackgroundNumerators
public import CriticalCollapse.Section4.UCurve

@[expose] public section

namespace CriticalCollapse.MiscBGB

/-- S2-K20 matching-curve source adapter (arXiv v1 L.1476–1482,
BDFAM-CLOSE L152–155): the landed exact u_C comparability supplies
one inverse-square-root coefficient before V, for the actual frozen
matching curve. No arbitrary curve-weight assumption remains. -/
theorem background_matching_curve {n : ℕ} (hn : 4 ≤ n) {c Lambda : ℝ}
    (hcn : c ^ 2 = 1 - 1 / (2 * (n : ℝ))) (hLambda : Lambda < 0) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ V : ℝ,
      |uCurve c Lambda (-|V| ^ (2 * n))| ^ (-1 / 2 : ℝ) ≤
        L * |V| ^ (-(n : ℝ) / (c ^ 2 + 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnne := hn0.ne'
  have hcn' : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := by
    rw [hcn]; field_simp <;> ring
  obtain ⟨K, hK, hCurve⟩ := Energy2.abs_uC_rpow_eq n (by omega : 1 ≤ n) c hcn' Lambda hLambda
  have ha := (strip_exponent_margins hn).1
  rw [← hcn] at ha
  have ht : 0 < 2 - c ^ 2 * (c ^ 2 + 1) := by
    rw [Energy2.two_sub_alpha_eq n (by omega : 1 ≤ n) c hcn']
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_pos (by linarith) (by positivity)
  have he : -1 / (2 * (2 - c ^ 2 * (c ^ 2 + 1))) = -(n : ℝ) / (c ^ 2 + 2) := by
    rw [hcn]
    field_simp
    ring
  let L := K ^ (-(n : ℝ) / (c ^ 2 + 2))
  refine ⟨max 1 L, le_max_left _ _, ?_⟩
  intro V
  have hcv : |uCurve c Lambda (-|V| ^ (2 * n))| ^ (2 - c ^ 2 * (c ^ 2 + 1)) = K * |V| := by
    exact hCurve V
  have hh := matching_inverse_sqrt hK ht hcv
  rw [he] at hh
  rw [hh]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end CriticalCollapse.MiscBGB
