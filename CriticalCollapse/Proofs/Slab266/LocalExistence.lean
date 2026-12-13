module

public import CriticalCollapse.Proofs.Ap263.HolderScope

@[expose] public section
namespace CriticalCollapse.Slab266
open Set

/-- Graph node GT-LE (corrected construction
): every positive finite cone with C3 datum, or
C2,alpha datum for a supplied alpha greater than one half, admits a classical
C2 development in the frozen model. All regularity is within the data interval.
The datum-dependent corner and strip widths are chosen by GT-LE-OPEN. -/
theorem gtLe {Λ rIn : ℝ} {φd : ℝ → ℝ}
    (hΛ : Λ < 0) (hr : 0 < rIn)
    (hφ : ContDiffOn ℝ 3 φd (Icc 0 rIn) ∨
      ∃ α : ℝ, 1/2 < α ∧ YClass.MemC2Holder α rIn φd) :
    ∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
      IsDevelopment 2 Λ rIn φd D Ω r φ := by
  rcases hφ with hφ | ⟨α,hα,hφ⟩
  · exact Ap263.gtLeOpen_c3_exists hΛ hr hφ
  · exact Ap263.gtLeOpen_holder_exists hΛ hα hr hφ

end CriticalCollapse.Slab266
