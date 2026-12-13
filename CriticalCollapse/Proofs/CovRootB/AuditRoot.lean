module

public import CriticalCollapse.Proofs.CovRootB.Root
public import CriticalCollapse.Proofs.CovRootB.Epsilon
public import CriticalCollapse.Data.FamilyRegularity
public import CriticalCollapse.Model.IsMaximalDevelopment
public import CriticalCollapse.Model.IsLocallyNaked
public import CriticalCollapse.Model.HasSpacelikeOnlySingularity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set

/-- Graph node COV-ROOT (COVERING L.335–346). Every named immediate
predecessor is retained with its complete source conclusion. In particular,
COV-EPS identifies both induced data branches and the unrestricted BP family,
rather than supplying threshold positivity alone. The six target clauses are
stated directly, in source order, with one family and epsilon after the radius.
The source coordinate maps belong to the same restricted background. -/
theorem covRoot_fullSource_of_inputs (Λ : ℝ) (_hΛ : Λ < 0) (n : ℕ) (_hn : 4 ≤ n)
    (uIn : ℝ) (radialSlice eps : ℝ → ℝ) (phi : ℝ → ℝ → ℝ → ℝ)
    (hCOV_R0 : 0 < radialSlice uIn)
    (hCOV_IVT : ∀ rIn ∈ Ioo 0 (radialSlice uIn),
      ∃ u ∈ Ioo uIn 0, radialSlice u = rIn)
    (rhoStar : ℝ → ℝ) (scalar : ℝ → ℝ → ℝ × ℝ → ℝ)
    (backgroundScalar : ℝ × ℝ → ℝ) (xi : ℝ → ℝ → ℝ → ℝ)
    (inverseF : ℝ → ℝ → ℝ)
    (hCOV_EPS : ∀ u ∈ Ioo uIn 0,
      0 < eps u ∧
      (∀ lam ∈ Ioo (-eps u) 0, ∀ rho ∈ Icc 0 (radialSlice u),
        phi u lam rho = scalar u (-lam) (u, xi u (-lam) rho)) ∧
      (∀ rho ∈ Icc 0 (radialSlice u),
        phi u 0 rho = backgroundScalar (u, inverseF u (2 * rho))) ∧
      ∀ lam : ℝ, 0 ≤ lam → ∀ rho ∈ Icc 0 (radialSlice u),
        phi u lam rho = BpTheta2.family (phi u 0) (rhoStar u) lam rho)
    (hCOV_ROOT_familyRegularity : ∀ u ∈ Ioo uIn 0,
      DataFamilyRegularity (eps u) (radialSlice u) (phi u))
    (hCOV_ROOT_existMaximal : ∀ u ∈ Ioo uIn 0, ∀ lam ∈ Ioo (-eps u) (eps u),
      ∃ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (radialSlice u) (phi u lam) D O r psi)
    (hCOV_ROOT_locallyNaked : ∀ u ∈ Ioo uIn 0,
      ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (radialSlice u) (phi u 0) D O r psi →
          IsLocallyNaked (radialSlice u) D r)
    (hCOV_ROOT_nonCollapse : ∀ u ∈ Ioo uIn 0, ∀ lam ∈ Ioo (-eps u) 0,
      ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (radialSlice u) (phi u lam) D O r psi →
          ¬ FormsSingularity (radialSlice u) D)
    (hCOV_ROOT_trappedSpacelike : ∀ u ∈ Ioo uIn 0, ∀ lam ∈ Ioo 0 (eps u),
      ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (radialSlice u) (phi u lam) D O r psi →
          HasTrappedCircle D r ∧ HasSpacelikeOnlySingularity (radialSlice u) D r)
    (hCOV_ROOT_centreProfile : ∀ u ∈ Ioo uIn 0,
      ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ (radialSlice u) (phi u 0) D O r psi →
          ∃ b ∈ centerEndpoint D, ∀ s : ℝ, (s, s) ∈ D →
            psi (s, s) = -Real.sqrt ((2 * n - 1) / (2 * n)) *
              Real.log (∫ σ in s..b.1, Real.sqrt (O (σ, σ)))) :
    ∃ r₀ > 0, ∀ rIn ∈ Ioo 0 r₀, ∃ ε > 0, ∃ φ : ℝ → ℝ → ℝ,
      DataFamilyRegularity ε rIn φ ∧
      (∀ lam ∈ Ioo (-ε) ε, ∃ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω2 r ψ) ∧
      (∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ 0) D Ω2 r ψ → IsLocallyNaked rIn D r) ∧
      (∀ lam ∈ Ioo (-ε) 0, ∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω2 r ψ → ¬ FormsSingularity rIn D) ∧
      (∀ lam ∈ Ioo 0 ε, ∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ lam) D Ω2 r ψ →
            HasTrappedCircle D r ∧ HasSpacelikeOnlySingularity rIn D r) ∧
      (∀ (D : Set (ℝ × ℝ)) (Ω2 r ψ : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (φ 0) D Ω2 r ψ →
            ∃ b ∈ centerEndpoint D, ∀ s : ℝ, (s, s) ∈ D →
              ψ (s, s) = -Real.sqrt ((2 * n - 1) / (2 * n)) *
                Real.log (∫ σ in s..b.1, Real.sqrt (Ω2 (σ, σ)))) := by
  exact covRoot_of_inputs Λ _hΛ n _hn uIn radialSlice eps phi
    hCOV_R0 hCOV_IVT (fun u hu => (hCOV_EPS u hu).1)
    hCOV_ROOT_familyRegularity hCOV_ROOT_existMaximal hCOV_ROOT_locallyNaked
    hCOV_ROOT_nonCollapse hCOV_ROOT_trappedSpacelike hCOV_ROOT_centreProfile

end CriticalCollapse.CovRootB
