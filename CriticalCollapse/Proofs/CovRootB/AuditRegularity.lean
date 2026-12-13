module

public import CriticalCollapse.Proofs.CovRootB.DevelopmentInputs

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set Filter Topology

/-- Graph node COV-ROOT#family-regularity (COVERING L.339;
BRANCH-NEGATIVE L.22–27). The full BN-REG conclusion has all three
clauses, including continuity at every negative parameter and left continuity
at zero, stated separately. The zero member supplies its own C3 regularity;
the positive half follows from the landed profile, on this same interval.
No B0-DATA or threshold-positivity fragment is a predecessor premise. -/
theorem covRoot_familyRegularity_fullSource_of_inputs
    {eps rIn rhoStar : ℝ} (negativeDatum : ℝ → ℝ → ℝ) (phiZero : ℝ → ℝ)
    (heps : 0 < eps) (hrho : 0 < rhoStar) (hcut : rhoStar < rIn)
    (hBN_REG :
      (∀ lam ∈ Ioc (-eps) 0,
        ContDiffOn ℝ 3 (family negativeDatum phiZero rhoStar lam) (Icc 0 rIn)) ∧
      (∃ M : ℝ, ∀ lam ∈ Ioc (-eps) 0, ∀ k ≤ 3, ∀ x ∈ Icc 0 rIn,
        |iteratedDerivWithin k (family negativeDatum phiZero rhoStar lam)
          (Icc 0 rIn) x| ≤ M) ∧
      (∀ lam₀ ∈ Ioo (-eps) 0, ∀ k ≤ 2,
        TendstoUniformlyOn
          (fun lam => iteratedDerivWithin k (family negativeDatum phiZero rhoStar lam)
            (Icc 0 rIn))
          (iteratedDerivWithin k (family negativeDatum phiZero rhoStar lam₀) (Icc 0 rIn))
          (𝓝[Ioc (-eps) 0] lam₀) (Icc 0 rIn)) ∧
      (∀ k ≤ 2,
        TendstoUniformlyOn
          (fun lam => iteratedDerivWithin k (family negativeDatum phiZero rhoStar lam)
            (Icc 0 rIn))
          (iteratedDerivWithin k (family negativeDatum phiZero rhoStar 0) (Icc 0 rIn))
          (𝓝[Ioc (-eps) 0] 0) (Icc 0 rIn))) :
    DataFamilyRegularity eps rIn (family negativeDatum phiZero rhoStar) := by
  apply covRoot_familyRegularity_fromBN_of_inputs negativeDatum phiZero heps hrho hcut
  refine ⟨hBN_REG.1, hBN_REG.2.1, ?_⟩
  intro k hk lam₀ hlam₀
  rcases eq_or_lt_of_le hlam₀.2 with hz | hn
  · subst lam₀
    exact hBN_REG.2.2.2 k hk
  · exact hBN_REG.2.2.1 lam₀ ⟨hlam₀.1, hn⟩ k hk

end CriticalCollapse.CovRootB
