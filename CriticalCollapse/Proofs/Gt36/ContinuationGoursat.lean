module

public import CriticalCollapse.Proofs.GGGou2.Full

@[expose] public section

namespace CriticalCollapse.Gt36

open Set GGGou2

/-- Graph node GT-CONT-GOU: on every nondegenerate characteristic rectangle, in any quadrant,
for every real cosmological constant, the positive-radius integral solution
with the stated edge orders has classical C^k lapse and scalar and C^(k+1)
radius on the whole rectangle. The stronger predecessor GG-GOU needs only
strict positive radius; the contract's uniform lower bound implies it. -/
theorem gtContGou {Λ u₀ u₁ v₀ v₁ r₀ : ℝ} {X : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hu : u₀ ≠ u₁) (hv : v₀ ≠ v₁) (hr₀ : 0 < r₀)
    (hsol : IsIntegralWaveSolution Λ u₀ u₁ v₀ v₁ X)
    (hr : ∀ p ∈ uIcc u₀ u₁ ×ˢ uIcc v₀ v₁, r₀ ≤ (X p).1)
    (k : ℕ) (hk : 2 ≤ k)
    (hXB : ContDiffOn ℝ k (fun u => X (u, v₀)) (uIcc u₀ u₁))
    (hXL : ContDiffOn ℝ k (fun v => X (u₀, v)) (uIcc v₀ v₁))
    (hrB : ContDiffOn ℝ (k + 1 : ℕ) (fun u => (X (u, v₀)).1) (uIcc u₀ u₁))
    (hrL : ContDiffOn ℝ (k + 1 : ℕ) (fun v => (X (u₀, v)).1) (uIcc v₀ v₁)) :
    let Q := uIcc u₀ u₁ ×ˢ uIcc v₀ v₁
    ContDiffOn ℝ k (fun p => (X p).2.1) Q ∧
    ContDiffOn ℝ k (fun p => Real.exp (X p).2.1) Q ∧
    ContDiffOn ℝ k (fun p => (X p).2.2) Q ∧
    ContDiffOn ℝ (k + 1 : ℕ) (fun p => (X p).1) Q := by
  have h := ggGou_full hu hv hsol (fun p hp => hr₀.trans_le (hr p hp))
    k hk hXB hXL hrB hrL
  exact ⟨h.1.snd.fst, h.2.2.1, h.1.snd.snd, h.2.1⟩

end CriticalCollapse.Gt36
