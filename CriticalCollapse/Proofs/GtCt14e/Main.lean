module

public import CriticalCollapse.Proofs.GtCt14d.Main
public import CriticalCollapse.Proofs.GtCt14e.Difference

/-!
# GT-CT-14: root export with the conclusion stated directly

Repair of: the locally invented bundle `GtCt14Conclusion` is unfolded into the
explicit source clauses (same conjuncts, same order); this file adds no hypothesis.
-/

@[expose] public section
namespace CriticalCollapse.GtCt14e
open Set Abel Loc4 Loc4b S0R CentreExt SmallSet2.Unique CriticalCollapse.GtCt14

/-- Graph node GT-CT-14 (statement L.321–326, proof L.328–380): final root export
with the conclusion stated directly. For every free radius M at least 4(1+|Λ|), a positive
threshold is selected before the interval and data. The solution map has every stated
geometric clause, uniqueness among all classical solutions, and Lipschitz dependence in the
exact sum of top-order seminorms. There are no invariance, source-comparison, nonemptiness
or contraction premises. -/
theorem gtCt14 (Λ : ℝ) (hΛ : Λ < 0) (M : ℝ) (hM : 4 * (1 + |Λ|) ≤ M) :
    0 < delta14 M ∧ 0 < lipschitz14Constant M ∧
    ∀ t₀ δ : ℝ, 0 < δ → δ ≤ delta14 M →
      ∃ solutionMap : (ℝ → ℝ) → Triple,
        (∀ F : ℝ → ℝ, ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)) →
          4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M →
          (solutionMap F ∈ gtCt14Ball Λ t₀ δ F M ∧
            (EqOn (solutionMap F).1 (gtCt14Map Λ t₀ δ F (solutionMap F)).1 (deltaJ t₀ δ) ∧
              EqOn (solutionMap F).2.1 (gtCt14Map Λ t₀ δ F (solutionMap F)).2.1 (deltaJ t₀ δ) ∧
              EqOn (solutionMap F).2.2 (gtCt14Map Λ t₀ δ F (solutionMap F)).2.2 (deltaJ t₀ δ)) ∧
            solutionMap F ∈ classUJ Λ F t₀ δ ∧
            (∀ Y ∈ classUJ Λ F t₀ δ, EqOn Y.1 (solutionMap F).1 (deltaJ t₀ δ) ∧
              EqOn Y.2.1 (solutionMap F).2.1 (deltaJ t₀ δ) ∧
              EqOn Y.2.2 (solutionMap F).2.2 (deltaJ t₀ δ)) ∧
            ((∀ p ∈ centreTriangle t₀ (t₀ + δ),
                GT03.constraintU (centreTriangle t₀ (t₀ + δ))
                  (fun q => Real.exp (toNullField (solutionMap F).2.1 q))
                  (toNullField (solutionMap F).1) (toNullField (solutionMap F).2.2) p = 0 ∧
                GT03.constraintV (centreTriangle t₀ (t₀ + δ))
                  (fun q => Real.exp (toNullField (solutionMap F).2.1 q))
                  (toNullField (solutionMap F).1) (toNullField (solutionMap F).2.2) p = 0) ∧
              (∀ t ∈ Icc t₀ (t₀ + δ), hawkingMass Λ (centreTriangle t₀ (t₀ + δ))
                (fun q => Real.exp (toNullField (solutionMap F).2.1 q))
                (toNullField (solutionMap F).1) (t, t) = 0) ∧
              (∀ p ∈ centreTriangle t₀ (t₀ + δ), p.1 < p.2 →
                0 < toNullField (solutionMap F).1 p)) ∧
            (∀ p ∈ deltaJ t₀ δ, p.1 / 2 ≤ (solutionMap F).1 p))) ∧
        (∀ F G : ℝ → ℝ, ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)) →
          ContDiffOn ℝ 2 G (Icc t₀ (t₀ + δ)) →
          4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M →
          4 * (1 + |Λ| + fC2Norm t₀ δ G ^ 2) ≤ M →
          topTripleDistance (deltaJ t₀ δ) (solutionMap F) (solutionMap G) ≤
            lipschitz14Constant M * fC2Norm t₀ δ (fun t => F t - G t)) :=
  CriticalCollapse.GtCt14.gtCt14 Λ hΛ M hM

end CriticalCollapse.GtCt14e
