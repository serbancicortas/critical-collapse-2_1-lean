module

public import CriticalCollapse.Proofs.CtxHol.System
public import CriticalCollapse.Proofs.CtxHol.BaseBridge

@[expose] public section

namespace CriticalCollapse.CtxHol

open Set

/-- Graph node CTX-HOL: the pure top
classical derivatives have their transport-direction within derivatives, using
asymmetric Schwarz and only C^(n+1) for the field and C^n for its forcing. -/
theorem ctxHol_wave_top_transverse {u₀ u₁ v₀ v₁ : ℝ} (hu : u₀ < u₁) (hv : v₀ < v₁)
    (n : ℕ) {f H : ℝ × ℝ → ℝ}
    (hQ : UniqueDiffOn ℝ (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hf : ContDiffOn ℝ (n+1 : ℕ) f (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hf2 : ContDiffOn ℝ 2 f (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (hH : ContDiffOn ℝ n H (Icc u₀ u₁ ×ˢ Icc v₀ v₁))
    (heq : EqOn (partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁) (partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f)) H
      (Icc u₀ u₁ ×ˢ Icc v₀ v₁)) :
    let Q := Icc u₀ u₁ ×ˢ Icc v₀ v₁
    (∀ p ∈ Q, HasDerivWithinAt (fun v => ((partialU Q)^[n+1] f) (p.1,v))
      (((partialU Q)^[n] H) p) (Icc v₀ v₁) p.2) ∧
    (∀ p ∈ Q, HasDerivWithinAt (fun u => ((partialV Q)^[n+1] f) (u,p.2))
      (((partialV Q)^[n] H) p) (Icc u₀ u₁) p.1) := by
  dsimp only
  have hbaseU : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      HasDerivWithinAt (fun v => partialU (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f (p.1,v)) (H p) (Icc v₀ v₁) p.2 := by
    intro p hp
    have hh := Calc.hasDerivWithinAt_slice_partialV hp.1
      ((Calc.contDiffOn_partialU hQ (n := 1) hf2).differentiableOn one_ne_zero p hp)
    rw [Calc.partialV_partialU_comm hQ (ctxHol_rectangle_closure_interior hu hv) hf2 hp,heq hp] at hh
    exact hh
  have hbaseV : ∀ p ∈ Icc u₀ u₁ ×ˢ Icc v₀ v₁,
      HasDerivWithinAt (fun u => partialV (Icc u₀ u₁ ×ˢ Icc v₀ v₁) f (u,p.2)) (H p) (Icc u₀ u₁) p.1 := by
    intro p hp
    have hh := Calc.hasDerivWithinAt_slice_partialU hp.2
      ((Calc.contDiffOn_partialV hQ (n := 1) hf2).differentiableOn one_ne_zero p hp)
    rw [heq hp] at hh
    exact hh
  exact ⟨GGGou2.pureU_mixed_derivative ordConnected_Icc ordConnected_Icc
      ⟨u₀,⟨le_rfl,hu.le⟩,u₁,⟨hu.le,le_rfl⟩,hu.ne⟩ hQ n hf hH hbaseU,
    GGGou2.pureV_mixed_derivative ordConnected_Icc ordConnected_Icc
      ⟨v₀,⟨le_rfl,hv.le⟩,v₁,⟨hv.le,le_rfl⟩,hv.ne⟩ hQ n hf hH hbaseV⟩

end CriticalCollapse.CtxHol
