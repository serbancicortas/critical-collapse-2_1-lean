module

public import CriticalCollapse.Model.IsMaximalDevelopment

@[expose] public section

namespace CriticalCollapse.Skel

open Set

set_option autoImplicit false

def BN_13 : Prop :=
  ∀ (Λ rIn εFam : ℝ) (family : ℝ → ℝ → ℝ),
    (∀ ε ∈ Ioo 0 εFam,
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDevelopment 3 Λ rIn (family (-ε)) (domainOfDependence rIn) Ω r φ) →
    ∀ lam ∈ Ioo (-εFam) 0,
      (∃ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (family lam) D Ω r φ) ∧
      ∀ (D : Set (ℝ × ℝ)) (Ω r φ : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (family lam) D Ω r φ →
        D = domainOfDependence rIn

end CriticalCollapse.Skel
