module

public import CriticalCollapse.Proofs.P66ExtB.FullBackgroundInputs

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node B0-EXTPOS (BRANCH-ZERO L.431-435, corrected threshold in
DEPGRAPH NOTE): the absolute H7 error gives the complete lower bound and
strict positivity on the entire exterior cone. The threshold is exactly
min(1/2,(kappa/(4 CE))^(1/(2-alpha))). -/
theorem b0Extpos_of_h7 {CE κ q α : ℝ} (hCE : 0 < CE) (hκ : 0 < κ)
    (hα : 0 < 2-α) (a W : ℝ) (ha : a < 0)
    (r : ℝ × ℝ → ℝ)
    (hSmall : |a| ≤ min (1/2 : ℝ) ((κ/(4*CE))^(1/(2-α))))
    (hH7 : ∀ p ∈ Ico a 0 ×ˢ Icc 0 W,
      |partialV (Ico a 0 ×ˢ Icc 0 W) r p-κ/2*|p.1|^(q+2)| ≤
        CE*|p.1|^(q+2)*|p.1|^(2-α)) :
    ∀ p ∈ Ico a 0 ×ˢ Icc 0 W,
      κ/4*|p.1|^(q+2) ≤ partialV (Ico a 0 ×ˢ Icc 0 W) r p ∧
      0 < κ/4*|p.1|^(q+2) := by
  have hbase : 0 < κ/(4*CE) := div_pos hκ (by positivity)
  have hpow : |a|^(2-α) ≤ κ/(4*CE) := by
    calc
      _ ≤ (((κ/(4*CE))^(1/(2-α))) : ℝ)^(2-α) :=
        Real.rpow_le_rpow (abs_nonneg a) (hSmall.trans (min_le_right _ _)) hα.le
      _ = κ/(4*CE) := by
        rw [← Real.rpow_mul hbase.le]
        rw [one_div_mul_cancel hα.ne',Real.rpow_one]
  intro p hp
  have hu : p.1 < 0 := hp.1.2
  have hua : |p.1| ≤ |a| := by
    rw [abs_of_neg hu,abs_of_neg ha]
    linarith [hp.1.1]
  have hpu : |p.1|^(2-α) ≤ κ/(4*CE) :=
    (Real.rpow_le_rpow (abs_nonneg _) hua hα.le).trans hpow
  have hs : CE*|p.1|^(2-α) ≤ κ/4 := by
    have ht := (le_div_iff₀ (show 0 < 4*CE by positivity)).mp hpu
    nlinarith
  exact radialSlope_lower_of_error hκ hu hs (hH7 p hp)

end CriticalCollapse.P66ExtB
