module

public import Mathlib

@[expose] public section

/-!
# BP-chi 1-D pasting

A function that is `C^k` on `[a, ρ]` and on `[ρ, b]` (within-set derivatives) with matching
one-sided derivatives of every order `j ≤ k` at `ρ` is `C^k` on `[a, b]`, closed ends included.
-/

namespace CriticalCollapse.Paste1D

open Set Filter Topology

/-- Core of the BP-chi 1-D pasting corollary in the nondegenerate case `a < ρ < b`,
by induction on `k` via `contDiffOn_succ_iff_derivWithin`. -/
theorem paste1D_core {a ρ b : ℝ} (ha : a < ρ) (hb : ρ < b) (k : ℕ) : ∀ {χ : ℝ → ℝ},
    ContDiffOn ℝ k χ (Icc a ρ) → ContDiffOn ℝ k χ (Icc ρ b) →
    (∀ j ≤ k, iteratedDerivWithin j χ (Icc a ρ) ρ = iteratedDerivWithin j χ (Icc ρ b) ρ) →
    ContDiffOn ℝ k χ (Icc a b) := by
  have hU : Icc a ρ ∪ Icc ρ b = Icc a b := Icc_union_Icc_eq_Icc ha.le hb.le
  induction k with
  | zero =>
    intro χ h1 h2 _
    rw [← hU]
    simp only [CharP.cast_eq_zero, contDiffOn_zero] at h1 h2 ⊢
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  | succ k ih =>
    intro χ h1 h2 hm
    have u1 : UniqueDiffOn ℝ (Icc a ρ) := uniqueDiffOn_Icc ha
    have u2 : UniqueDiffOn ℝ (Icc ρ b) := uniqueDiffOn_Icc hb
    have uab : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc (ha.trans hb)
    push_cast at h1 h2 ⊢
    rw [contDiffOn_succ_iff_derivWithin u1] at h1
    rw [contDiffOn_succ_iff_derivWithin u2] at h2
    have hm1 := hm 1 (by omega)
    simp only [iteratedDerivWithin_one] at hm1
    have hd : ∀ x ∈ Icc a b, HasDerivWithinAt χ (derivWithin χ (Icc a b) x) (Icc a b) x := by
      intro x hx
      apply DifferentiableWithinAt.hasDerivWithinAt
      rcases lt_trichotomy x ρ with hx' | rfl | hx'
      · have hxm : x ∈ Icc a ρ := ⟨hx.1, hx'.le⟩
        refine (h1.1 x hxm).mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin.2 ⟨Iio ρ, isOpen_Iio, hx', fun y hy => ⟨hy.2.1, le_of_lt hy.1⟩⟩
      · have e1 := (h1.1 x ⟨ha.le, le_rfl⟩).hasDerivWithinAt
        have e2 := (h2.1 x ⟨le_rfl, hb.le⟩).hasDerivWithinAt
        rw [hm1] at e1
        have := e1.union e2
        rw [hU] at this
        exact this.differentiableWithinAt
      · have hxm : x ∈ Icc ρ b := ⟨hx'.le, hx.2⟩
        refine (h2.1 x hxm).mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin.2 ⟨Ioi ρ, isOpen_Ioi, hx', fun y hy => ⟨le_of_lt hy.1, hy.2.2⟩⟩
    have eq1 : EqOn (derivWithin χ (Icc a b)) (derivWithin χ (Icc a ρ)) (Icc a ρ) := fun x hx =>
      ((hd x ⟨hx.1, hx.2.trans hb.le⟩).mono (Icc_subset_Icc le_rfl hb.le)).derivWithin (u1 x hx) |>.symm
    have eq2 : EqOn (derivWithin χ (Icc a b)) (derivWithin χ (Icc ρ b)) (Icc ρ b) := fun x hx =>
      ((hd x ⟨ha.le.trans hx.1, hx.2⟩).mono (Icc_subset_Icc ha.le le_rfl)).derivWithin (u2 x hx) |>.symm
    rw [contDiffOn_succ_iff_derivWithin uab]
    refine ⟨fun x hx => (hd x hx).differentiableWithinAt, by simp, ?_⟩
    refine ih (h1.2.2.congr eq1) (h2.2.2.congr eq2) ?_
    intro j hj
    rw [iteratedDerivWithin_congr eq1 ⟨ha.le, le_rfl⟩, iteratedDerivWithin_congr eq2 ⟨le_rfl, hb.le⟩,
      ← iteratedDerivWithin_succ', ← iteratedDerivWithin_succ']
    exact hm (j + 1) (by omega)

/-- Graph node BP-chi, 1-D pasting corollary (consumer BP-chi): if `χ : ℝ → ℝ` is
`C^k` on `[a, ρ]` and on `[ρ, b]` (within-set derivatives, one-sided at `ρ`) and its
one-sided derivatives of every order `j ≤ k` agree at `ρ`, then `χ` is `C^k` on the closed
interval `[a, b]`, closed ends included. Degenerate cases `ρ ≤ a` or `b ≤ ρ` need no matching. -/
theorem bpChi_paste1D {a ρ b : ℝ} (k : ℕ) {χ : ℝ → ℝ}
    (h₁ : ContDiffOn ℝ k χ (Icc a ρ)) (h₂ : ContDiffOn ℝ k χ (Icc ρ b))
    (hm : ∀ j ≤ k, iteratedDerivWithin j χ (Icc a ρ) ρ = iteratedDerivWithin j χ (Icc ρ b) ρ) :
    ContDiffOn ℝ k χ (Icc a b) := by
  by_cases ha : a < ρ
  · by_cases hb : ρ < b
    · exact paste1D_core ha hb k h₁ h₂ hm
    · exact h₁.mono (Icc_subset_Icc le_rfl (not_lt.1 hb))
  · exact h₂.mono (Icc_subset_Icc (not_lt.1 ha) le_rfl)

end CriticalCollapse.Paste1D
