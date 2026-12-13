module

public import CriticalCollapse.Proofs.P51x289.Mix

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P51E3-MIX: the three
commuted sources have the source regularity, and every normal jet has
its classical u-slice derivative, including the three top orders.
All derivatives and regularity statements are within the product domain. -/
theorem p51e3Mix {I J : Set ℝ} {k : ℕ} {Λ : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected) (hIn : I.Nontrivial) (hJn : J.Nontrivial)
    (hsol : IsDoubleNullSolution k Λ (I ×ˢ J) Ω2 r φ)
    (hr : ∀ p ∈ I ×ˢ J, 0 < r p) :
    ContDiffOn ℝ (k-1 : ℕ) (Ode4.bn08PhiSource (I ×ˢ J) r φ) (I ×ˢ J) ∧
    ContDiffOn ℝ (k-1 : ℕ) (Ode4.bn08LogSource Λ (I ×ˢ J) Ω2 φ) (I ×ˢ J) ∧
    ContDiffOn ℝ k (Ode4.bn08RadiusSource Λ Ω2 r) (I ×ˢ J) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ p ∈ I ×ˢ J,
      HasDerivWithinAt (fun u => ((partialV (I ×ˢ J))^[j] φ) (u,p.2))
        (((partialV (I ×ˢ J))^[j-1] (Ode4.bn08PhiSource (I ×ˢ J) r φ)) p) I p.1 ∧
      HasDerivWithinAt (fun u => ((partialV (I ×ˢ J))^[j]
        (fun q => Real.log (Ω2 q))) (u,p.2))
        (((partialV (I ×ˢ J))^[j-1] (Ode4.bn08LogSource Λ (I ×ˢ J) Ω2 φ)) p) I p.1) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ k+1 → ∀ p ∈ I ×ˢ J,
      HasDerivWithinAt (fun u => ((partialV (I ×ˢ J))^[i] r) (u,p.2))
        (((partialV (I ×ˢ J))^[i-1] (Ode4.bn08RadiusSource Λ Ω2 r)) p) I p.1) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ k →
      ContinuousOn ((partialV (I ×ˢ J))^[j-1] (Ode4.bn08PhiSource (I ×ˢ J) r φ)) (I ×ˢ J) ∧
      ContinuousOn ((partialV (I ×ˢ J))^[j-1] (Ode4.bn08LogSource Λ (I ×ˢ J) Ω2 φ)) (I ×ˢ J)) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ k+1 →
      ContinuousOn ((partialV (I ×ˢ J))^[i-1] (Ode4.bn08RadiusSource Λ Ω2 r)) (I ×ˢ J)) := by
  obtain ⟨hφ,hl,hr',_⟩ := Bnc04b.auxiliarySources hsol hr
  exact ⟨hφ,hl,hr',P51x289.p51e3Mix hI hJ hIn hJn hsol hr⟩

end CriticalCollapse.ExtOwnerC
