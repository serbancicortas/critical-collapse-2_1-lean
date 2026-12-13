module

public import CriticalCollapse.Proofs.CovRootB.PositiveRegularity
public import CriticalCollapse.Proofs.YClass.Defs

@[expose] public section

namespace CriticalCollapse.Skel

open Set Filter Topology

set_option autoImplicit false

/-- Both branches join at the same zero datum on the common radial interval. -/
def COV_ROOT_family_regularity : Prop :=
  ∀ {eps rIn rhoStar : ℝ} (negativeDatum : ℝ → ℝ → ℝ) (phiZero : ℝ → ℝ),
    0 < eps → 0 < rhoStar → rhoStar < rIn →
    let phiMinus : ℝ → ℝ → ℝ := fun lam ρ =>
      if lam < 0 then negativeDatum (-lam) ρ else phiZero ρ
    ((∀ lam ∈ Ioc (-eps) 0, ContDiffOn ℝ 3 (phiMinus lam) (Icc 0 rIn)) ∧
      (∃ M : ℝ, ∀ lam ∈ Ioc (-eps) 0, YClass.ckNorm 3 rIn (phiMinus lam) ≤ M) ∧
      ∀ lam₀ ∈ Ioc (-eps) 0,
        Tendsto (fun lam => YClass.ckNorm 2 rIn (phiMinus lam - phiMinus lam₀))
          (𝓝[Ioc (-eps) 0] lam₀) (𝓝 0)) →
    DataFamilyRegularity eps rIn (CovRootB.family negativeDatum phiZero rhoStar)

end CriticalCollapse.Skel
