module

public import CriticalCollapse.Proofs.NcAsym.Core

@[expose] public section
namespace CriticalCollapse.Remainder

open Set Filter
open scoped Topology

/-- EXT-BOOT, EXTE-CLOSE §3.2: select a perturbation threshold using
only the fixed loss exponent. The source equation characterizes the
terminal coordinate, so the estimate is uniform for each admissible
choice of terminal cone. -/
theorem exterior_boot_terminal_small (η : ℝ) (hη : 0 < η) :
    ∃ ε₀ > 0, ε₀ ≤ 1 ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ b : ℝ, b < 0 →
      |b|^(-2*ε) = 4 → |b|^η ≤ ε := by
  obtain ⟨d,hd,hsub⟩ := Metric.mem_nhdsWithin_iff.mp (Elem.bn01_rpow_le_eps hη)
  refine ⟨min d 1,lt_min hd zero_lt_one,min_le_right _ _,?_⟩
  intro ε hε b hb hChoice
  rw [NCAsym.uEps_eq_of_choice hε.1 hb hChoice]
  apply hsub
  refine ⟨?_,hε.1⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hε.1]
  exact hε.2.trans_le (min_le_left _ _)

/-- EXT-BOOT, EXTE-CLOSE §§3.3–3.6: the inequalities on the
analytic exponents follow from the landed source parameters and the
reviewed smallness bound on the fixed loss exponent. -/
theorem exterior_boot_source_exponents (n : ℕ) (hn : 4 ≤ n) {η : ℝ}
    (hsmall : η ≤ (2-Elem.b0alpha n)/4) :
    let q := Elem.b0c n^2
    let α := Elem.b0alpha n
    η ≤ q ∧ q ≤ 1 ∧ η < 2-α ∧ 1 < q+α := by
  intro q α
  obtain ⟨hq₀,hq₁⟩ := (Elem.b0Par_c_sq_mem n hn).1
  obtain ⟨_,hα₀,hα₁⟩ := Elem.b0Par_two_sub_alpha n hn
  have hα : α = q+q^2 := by
    change Elem.b0alpha n = Elem.b0c n^2+(Elem.b0c n^2)^2
    rw [(Elem.b0Par_alpha n hn).1]
    ring
  change (7:ℝ)/8 ≤ q at hq₀
  change q < 1 at hq₁
  change 0 < 2-α at hα₀
  change 2-α < 1 at hα₁
  change η ≤ (2-α)/4 at hsmall
  exact ⟨by linarith only [hsmall,hα₁,hq₀],hq₁.le,by linarith only [hsmall,hα₀],
    by nlinarith only [hα,hq₀,sq_nonneg q]⟩

end CriticalCollapse.Remainder
