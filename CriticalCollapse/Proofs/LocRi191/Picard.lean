module

public import CriticalCollapse.Proofs.LocexEx182.Main

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set Filter Topology Abel Loc4 Loc4b CentreExt SmallSet2.Unique CriticalCollapse.GtCt14
open LocBnc149 CriticalCollapse.Locex173

/-- Graph node P:local-existence-at-center-proposition#picard-iteration
(arXiv v1 L.904; LOCEX-CLOSE L149–166, L337–355): the source Duhamel map has a unique
centre-data fixed point, all Picard iterates converge in the classical jet norms,
and the solution depends Lipschitz continuously on the datum. The selected local
interval and a priori ball are those of the landed LOCEX-EX theorem. -/
theorem localExistenceAtCenter_picardIteration {Λ t₀ δ Mbar : ℝ} {F : ℝ → ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ Mbar)
    (hδsel : δ ≤ min 1 (delta14 Mbar)) :
    ∃ solutionMap : (ℝ → ℝ) → Triple,
      (∀ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Icc t₀ (t₀ + δ)) →
        4 * (1 + |Λ| + fC2Norm t₀ δ f ^ 2) ≤ Mbar →
        ((∀ X ∈ gtCt14Ball Λ t₀ δ f Mbar, gtCt14Map Λ t₀ δ f X ∈ gtCt14Ball Λ t₀ δ f Mbar) ∧
          (∀ X ∈ gtCt14Ball Λ t₀ δ f Mbar, ∀ Y ∈ gtCt14Ball Λ t₀ δ f Mbar,
            topTripleDistance (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ f X) (gtCt14Map Λ t₀ δ f Y) ≤
              (1 / 2) * topTripleDistance (deltaJ t₀ δ) X Y) ∧
          (∀ X ∈ gtCt14Ball Λ t₀ δ f Mbar, ∀ Y ∈ gtCt14Ball Λ t₀ δ f Mbar, ∀ ε : ℝ,
            TripleDist (deltaJ t₀ δ) X Y ε →
            TripleDist (deltaJ t₀ δ) (gtCt14Map Λ t₀ δ f X) (gtCt14Map Λ t₀ δ f Y) (ε / 2)) ∧
          startTriple Λ t₀ δ f ∈ gtCt14Ball Λ t₀ δ f Mbar ∧
          solutionMap f ∈ gtCt14Ball Λ t₀ δ f Mbar ∧
          (EqOn (solutionMap f).1 (gtCt14Map Λ t₀ δ f (solutionMap f)).1 (deltaJ t₀ δ) ∧
            EqOn (solutionMap f).2.1 (gtCt14Map Λ t₀ δ f (solutionMap f)).2.1 (deltaJ t₀ δ) ∧
            EqOn (solutionMap f).2.2 (gtCt14Map Λ t₀ δ f (solutionMap f)).2.2 (deltaJ t₀ δ)) ∧
          (∀ Y ∈ gtCt14Ball Λ t₀ δ f Mbar,
            (EqOn Y.1 (gtCt14Map Λ t₀ δ f Y).1 (deltaJ t₀ δ) ∧
              EqOn Y.2.1 (gtCt14Map Λ t₀ δ f Y).2.1 (deltaJ t₀ δ) ∧
              EqOn Y.2.2 (gtCt14Map Λ t₀ δ f Y).2.2 (deltaJ t₀ δ)) →
            EqOn Y.1 (solutionMap f).1 (deltaJ t₀ δ) ∧
              EqOn Y.2.1 (solutionMap f).2.1 (deltaJ t₀ δ) ∧
              EqOn Y.2.2 (solutionMap f).2.2 (deltaJ t₀ δ)) ∧
          (∀ X₀ ∈ gtCt14Ball Λ t₀ δ f Mbar,
            TripleJetLimit (deltaJ t₀ δ) (fun n => (gtCt14Map Λ t₀ δ f)^[n] X₀)
              (solutionMap f))) ∧
        (solutionMap f ∈ classUJ Λ f t₀ δ ∧
          (∀ Y ∈ classUJ Λ f t₀ δ,
            EqOn Y.1 (solutionMap f).1 (deltaJ t₀ δ) ∧
            EqOn Y.2.1 (solutionMap f).2.1 (deltaJ t₀ δ) ∧
            EqOn Y.2.2 (solutionMap f).2.2 (deltaJ t₀ δ)) ∧
          (∀ p ∈ centreTriangle t₀ (t₀ + δ),
              GT03.constraintU (centreTriangle t₀ (t₀ + δ))
                (fun q => Real.exp (toNullField (solutionMap f).2.1 q))
                (toNullField (solutionMap f).1) (toNullField (solutionMap f).2.2) p = 0 ∧
              GT03.constraintV (centreTriangle t₀ (t₀ + δ))
                (fun q => Real.exp (toNullField (solutionMap f).2.1 q))
                (toNullField (solutionMap f).1) (toNullField (solutionMap f).2.2) p = 0) ∧
          (∀ t ∈ Icc t₀ (t₀ + δ),
              hawkingMass Λ (centreTriangle t₀ (t₀ + δ))
                (fun q => Real.exp (toNullField (solutionMap f).2.1 q))
                (toNullField (solutionMap f).1) (t, t) = 0) ∧
          (∀ p ∈ centreTriangle t₀ (t₀ + δ), p.1 < p.2 →
              0 < toNullField (solutionMap f).1 p) ∧
          (∀ p ∈ deltaJ t₀ δ, p.1 / 2 ≤ (solutionMap f).1 p))) ∧
      0 < lipschitz14Constant Mbar ∧
      (∀ f g : ℝ → ℝ, ContDiffOn ℝ 2 f (Icc t₀ (t₀ + δ)) →
        ContDiffOn ℝ 2 g (Icc t₀ (t₀ + δ)) →
        4 * (1 + |Λ| + fC2Norm t₀ δ f ^ 2) ≤ Mbar →
        4 * (1 + |Λ| + fC2Norm t₀ δ g ^ 2) ≤ Mbar →
        topTripleDistance (deltaJ t₀ δ) (solutionMap f) (solutionMap g) ≤
          lipschitz14Constant Mbar * fC2Norm t₀ δ (fun t => f t - g t)) := by
  exact LocexEx182.locexEx hΛ hδ hF hM hδsel

end CriticalCollapse.LocRi191
