module

public import CriticalCollapse.Proofs.CovRootB.Branches
public import CriticalCollapse.Proofs.CovRootB.Epsilon

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set

/-- Graph node COV-ROOT#exist-maximal (COVERING L.340–341).
BN-13 is taken with both its existence and all-maximal clauses. BP-EXIST-lam
is taken for every real parameter, with existence of a development and of
a maximal development, and agreement of every maximal development with it.
Both branches refer to the same source piecewise family. -/
theorem covRoot_existMaximal_fullSource_of_inputs
    {Λ rIn eps rhoStar : ℝ} (negativeDatum : ℝ → ℝ → ℝ) (phiZero : ℝ → ℝ)
    (hBN13 : ∀ lam ∈ Ioo (-eps) 0,
      (∃ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn
          (family negativeDatum phiZero rhoStar lam) D O r psi) ∧
      ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn
          (family negativeDatum phiZero rhoStar lam) D O r psi →
        D = domainOfDependence rIn)
    (hBP_EXIST_lam : ∀ lam : ℝ,
      (∃ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsDevelopment 3 Λ rIn (BpTheta2.family phiZero rhoStar lam) D O r psi) ∧
      ∃ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (BpTheta2.family phiZero rhoStar lam) D O r psi ∧
        ∀ (D' : Set (ℝ × ℝ)) (O' r' psi' : ℝ × ℝ → ℝ),
          IsMaximalDevelopment 3 Λ rIn (BpTheta2.family phiZero rhoStar lam) D' O' r' psi' →
          D' = D ∧ EqOn O' O D ∧ EqOn r' r D ∧ EqOn psi' psi D) :
    ∀ lam ∈ Ioo (-eps) eps,
      ∃ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn
          (family negativeDatum phiZero rhoStar lam) D O r psi := by
  intro lam hlam
  by_cases hneg : lam < 0
  · exact (hBN13 lam ⟨hlam.1, hneg⟩).1
  · obtain ⟨D, O, r, psi, hm, _⟩ := (hBP_EXIST_lam lam).2
    refine ⟨D, O, r, psi, ?_⟩
    have heq : family negativeDatum phiZero rhoStar lam =
        BpTheta2.family phiZero rhoStar lam := by
      funext x
      exact ite_eq_right hneg
    rw [heq]
    exact hm

/-- Graph node COV-ROOT#non-collapse (COVERING L.343).
The complete BN-13 source conclusion is the sole analytic input; its
existence clause is retained even though only its all-maximal clause is used. -/
theorem covRoot_nonCollapse_fullSource_of_inputs
    {Λ rIn eps : ℝ} {phi : ℝ → ℝ → ℝ}
    (hBN13 : ∀ lam ∈ Ioo (-eps) 0,
      (∃ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phi lam) D O r psi) ∧
      ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 3 Λ rIn (phi lam) D O r psi →
        D = domainOfDependence rIn) :
    ∀ lam ∈ Ioo (-eps) 0, ∀ (D : Set (ℝ × ℝ)) (O r psi : ℝ × ℝ → ℝ),
      IsMaximalDevelopment 3 Λ rIn (phi lam) D O r psi → ¬ FormsSingularity rIn D := by
  exact covRoot_nonCollapse_of_inputs hBN13

end CriticalCollapse.CovRootB
