module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.AttainedExistence
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.DevelopmentMatching
import CriticalCollapse.Proofs.FrontierSEG2.Main
import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry

@[expose] public section
namespace CriticalCollapse.Cond
open Set B0 B0x287 Elem Geom NCData Rrx294 FirstStripCorrected
open scoped Classical
set_option autoImplicit false

/-- Increasing a positive uniform constant preserves all twelve chart bounds. -/
theorem firstStrip_frozenHigher_mono {c Λ a ε B C : ℝ} {T : Set (ℝ × ℝ)}
    {r L W Ψ : ℝ × ℝ → ℝ} (hB : 0 < B) (hBC : B ≤ C)
    (higher : FirstStripFrozenHigherBounds c Λ a ε B T r L W Ψ) :
    FirstStripFrozenHigherBounds c Λ a ε C T r L W Ψ := by
  intro p hp guard
  have up {x w : ℝ} (hx : 0 ≤ x) (h : x ≤ B*w) : x ≤ C*w :=
    h.trans (mul_le_mul_of_nonneg_right hBC (nonneg_of_mul_nonneg_right (hx.trans h) hB))
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩ := higher p hp guard
  exact ⟨up (add_nonneg (abs_nonneg _) (abs_nonneg _)) h₁,up (abs_nonneg _) h₂,
    up (abs_nonneg _) h₃,up (abs_nonneg _) h₄,up (abs_nonneg _) h₅,up (abs_nonneg _) h₆,
    up (abs_nonneg _) h₇,up (abs_nonneg _) h₈,up (abs_nonneg _) h₉,up (abs_nonneg _) h₁₀,
    up (abs_nonneg _) h₁₁,up (abs_nonneg _) h₁₂⟩

end CriticalCollapse.Cond
