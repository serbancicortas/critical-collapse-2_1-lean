module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section

namespace CriticalCollapse

open Set Filter Topology MeasureTheory

/-- The regularity class of the characteristic data family in Theorem 1.1:
`φ ∈ L^∞_λ((-ε, ε); C³_r([0, r_in])) ∩ C⁰_λ((-ε, ε); C²_r([0, r_in]))`,
where `φ lam r` is the scalar field at area radius `r` of the member with parameter `lam`,
and every member of the family is `C³` on `[0, r_in]`. -/
def DataFamilyRegularity (ε rIn : ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ lam ∈ Ioo (-ε) ε, ContDiffOn ℝ 3 (φ lam) (Icc 0 rIn)) ∧
  (∃ M : ℝ, ∀ᵐ lam ∂(volume.restrict (Ioo (-ε) ε)), ∀ k ≤ 3, ∀ r ∈ Icc 0 rIn,
      |iteratedDerivWithin k (φ lam) (Icc 0 rIn) r| ≤ M) ∧
  (∀ k ≤ 2, ∀ lam₀ ∈ Ioo (-ε) ε,
      TendstoUniformlyOn (fun lam => iteratedDerivWithin k (φ lam) (Icc 0 rIn))
        (iteratedDerivWithin k (φ lam₀) (Icc 0 rIn)) (𝓝[Ioo (-ε) ε] lam₀) (Icc 0 rIn))

end CriticalCollapse
