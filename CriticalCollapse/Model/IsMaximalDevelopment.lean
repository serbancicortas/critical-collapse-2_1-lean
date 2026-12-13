module

public import CriticalCollapse.Model.IsDevelopment

@[expose] public section

namespace CriticalCollapse

/-- `(D, Ω², r, φ)` is a maximal `C^k` development of the data `φd` on the finite initial cone:
it is a development, and every development extending it (on a larger set and agreeing with it
on `D`) has the same domain. -/
def IsMaximalDevelopment (k : ℕ) (Λ rIn : ℝ) (φd : ℝ → ℝ) (D : Set (ℝ × ℝ))
    (Ω2 r φ : ℝ × ℝ → ℝ) : Prop :=
  IsDevelopment k Λ rIn φd D Ω2 r φ ∧
  ∀ (D' : Set (ℝ × ℝ)) (Ω2' r' φ' : ℝ × ℝ → ℝ),
    IsDevelopment k Λ rIn φd D' Ω2' r' φ' → D ⊆ D' →
      Set.EqOn Ω2 Ω2' D → Set.EqOn r r' D → Set.EqOn φ φ' D → D' = D

end CriticalCollapse
