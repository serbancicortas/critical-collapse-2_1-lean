module

public import CriticalCollapse.Proofs.MiscBGB.MonomialBounds

@[expose] public section
namespace CriticalCollapse.MiscBGB

/-- IIF-GAM source exponent verification (II-F-CLOSE section 5,
remark i): the actual theta=eta/(40n) and width exponent satisfy every
loss-conversion margin, uniformly for integer n>=4 and 0<eta<=1. -/
theorem iifGam_source_loss_margins {n : ℕ} (hn : 4 ≤ n) {eta : ℝ}
    (he : 0 < eta) (he1 : eta ≤ 1) :
    let a : ℝ := 1-1/(2*(n:ℝ))
    let theta := eta/(40*(n:ℝ))
    let beta := (a+2)/(2*(n:ℝ))
    0 < theta ∧ 4*theta ≤ 1 ∧ 4*theta ≤ eta ∧ 4*theta ≤ beta*(eta/2) := by
  intro a theta beta
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hnR : (0:ℝ) < n := by linarith
  have ha : 7/8 ≤ a := (strip_exponent_margins hn).1
  have heq : 4*theta = (eta/10)/(n:ℝ) := by
    dsimp [theta]
    field_simp <;> ring
  have hcore : eta/10 ≤ (a+2)*eta/4 := by
    have hh := mul_le_mul_of_nonneg_right ha he.le
    nlinarith only [hh,he]
  have hwide := div_le_div_of_nonneg_right hcore hnR.le
  have hright : ((a+2)*eta/4)/(n:ℝ) = beta*(eta/2) := by
    dsimp [beta]
    field_simp <;> ring
  have hu : 4*theta ≤ eta := by
    rw [heq]
    apply (div_le_iff₀ hnR).2
    have hh := mul_le_mul_of_nonneg_left hn4 he.le
    nlinarith only [hh,he]
  refine ⟨by dsimp [theta]; positivity,hu.trans he1,hu,?_⟩
  rw [heq,← hright]
  exact hwide

end CriticalCollapse.MiscBGB
