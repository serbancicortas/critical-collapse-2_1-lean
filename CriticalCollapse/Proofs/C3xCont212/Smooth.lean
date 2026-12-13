module

public import CriticalCollapse.Proofs.Smr207.Main
public import CriticalCollapse.Proofs.ReadyD179.Consts

@[expose] public section
namespace CriticalCollapse.C3xCont212
open Set Loc4 GtCt14 ReadyD179
open scoped ContDiff

/-- Graph node LOC4-SMOOTH: at the fixed
order-two threshold, the unique centre solution has the full classical orders
on the closed triangle. This is GG-SMR at the concrete source radius. -/
theorem loc4Smooth {m : ℕ} (hm : 2 ≤ m) {Λ t₀ δ : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ)
    (hwidth : δ ≤ min 1 (min (delta14 (bigM2 Λ (kappa2 t₀ δ F)))
      ((2 * bigM2 Λ (kappa2 t₀ δ F)) ^ (-(1 / 2 : ℝ)))))
    (hF : ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ))) :
    ∃ Sg : Triple, Sg ∈ classUJ Λ F t₀ δ ∧
      (∀ X ∈ classUJ Λ F t₀ δ, EqOn X.1 Sg.1 (deltaJ t₀ δ) ∧
        EqOn X.2.1 Sg.2.1 (deltaJ t₀ δ) ∧ EqOn X.2.2 Sg.2.2 (deltaJ t₀ δ)) ∧
      ContDiffOn ℝ (m + 1 : ℕ) Sg.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ m Sg.2.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ m Sg.2.2 (deltaJ t₀ δ) := by
  exact Smr207.ggSmr_sigma hm hΛ hδ le_rfl le_rfl hwidth hF

/-- Graph node LOC4-SMOOTH, infinite-order clause:
the same order-independent threshold gives smoothness on the whole closed triangle. -/
theorem loc4Smooth_infty {Λ t₀ δ : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ)
    (hwidth : δ ≤ min 1 (min (delta14 (bigM2 Λ (kappa2 t₀ δ F)))
      ((2 * bigM2 Λ (kappa2 t₀ δ F)) ^ (-(1 / 2 : ℝ)))))
    (hF : ContDiffOn ℝ ∞ F (Icc t₀ (t₀ + δ))) :
    ∃ Sg : Triple, Sg ∈ classUJ Λ F t₀ δ ∧
      (∀ X ∈ classUJ Λ F t₀ δ, EqOn X.1 Sg.1 (deltaJ t₀ δ) ∧
        EqOn X.2.1 Sg.2.1 (deltaJ t₀ δ) ∧ EqOn X.2.2 Sg.2.2 (deltaJ t₀ δ)) ∧
      ContDiffOn ℝ ∞ Sg.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ ∞ Sg.2.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ ∞ Sg.2.2 (deltaJ t₀ δ) := by
  exact Smr207.ggSmr_sigma_smooth hΛ hδ le_rfl le_rfl hwidth hF

end CriticalCollapse.C3xCont212
