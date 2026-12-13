module

public import CriticalCollapse.Proofs.GtCt14d.Lipschitz
public import CriticalCollapse.Proofs.GtCt14d.NormBridge

/-!
# GT-CT-14: final centre-data existence, uniqueness, constraints and Lipschitz export

 and proof L.328–380; free-radius amendment.
Every derivative and regularity statement is taken within its prescribed closed domain.
The threshold is chosen from the free radius before choosing the interval and the datum.
-/

@[expose] public section
namespace CriticalCollapse.GtCt14
open Set Abel Loc4 Loc4b S0R CentreExt SmallSet2.Unique

/-- The conclusion of GT-CT-14, together with its
proved ball and fixed-point properties (L.336–364). `classUJ` records the three equations,
centre data, and positivity off Γ. The constraints and mass clauses use the landed null
coordinate carriers, with Ω² = exp ω; the radius is classical C³ through ball membership. -/
def GtCt14Conclusion (Λ t₀ δ : ℝ) (F : ℝ → ℝ) (M : ℝ) (X : Triple) : Prop :=
  X ∈ gtCt14Ball Λ t₀ δ F M ∧
  (EqOn X.1 (gtCt14Map Λ t₀ δ F X).1 (deltaJ t₀ δ) ∧
    EqOn X.2.1 (gtCt14Map Λ t₀ δ F X).2.1 (deltaJ t₀ δ) ∧
    EqOn X.2.2 (gtCt14Map Λ t₀ δ F X).2.2 (deltaJ t₀ δ)) ∧
  X ∈ classUJ Λ F t₀ δ ∧
  (∀ Y ∈ classUJ Λ F t₀ δ, EqOn Y.1 X.1 (deltaJ t₀ δ) ∧
    EqOn Y.2.1 X.2.1 (deltaJ t₀ δ) ∧ EqOn Y.2.2 X.2.2 (deltaJ t₀ δ)) ∧
  ((∀ p ∈ centreTriangle t₀ (t₀ + δ),
      GT03.constraintU (centreTriangle t₀ (t₀ + δ)) (fun q => Real.exp (toNullField X.2.1 q))
        (toNullField X.1) (toNullField X.2.2) p = 0 ∧
      GT03.constraintV (centreTriangle t₀ (t₀ + δ)) (fun q => Real.exp (toNullField X.2.1 q))
        (toNullField X.1) (toNullField X.2.2) p = 0) ∧
    (∀ t ∈ Icc t₀ (t₀ + δ), hawkingMass Λ (centreTriangle t₀ (t₀ + δ))
      (fun q => Real.exp (toNullField X.2.1 q)) (toNullField X.1) (t, t) = 0) ∧
    (∀ p ∈ centreTriangle t₀ (t₀ + δ), p.1 < p.2 → 0 < toNullField X.1 p)) ∧
  (∀ p ∈ deltaJ t₀ δ, p.1 / 2 ≤ X.1 p)

/-- Graph node GT-CT-14 (statement L.324–325, proof L.343–365): all existence,
regularity, uniqueness, constraint, mass, RC and radius clauses, without proof-step premises. -/
theorem gtCt14_exists {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hδ14 : δ ≤ delta14 M) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) :
    ∃ X, GtCt14Conclusion Λ t₀ δ F M X := by
  obtain ⟨X, hX, hR, hfix⟩ := gtCt14_exists_fixedPoint hδ hδ14 hF hM
  obtain ⟨hclass, huniq, hconstraints, hradius⟩ :=
    gtCt14_of_fixedPoint hΛ hδ hF hX.1.1 hX.1.2.1 hX.1.2.2 hR hfix
  have h4 : 4 ≤ M := by nlinarith [abs_nonneg Λ, sq_nonneg (fC2Norm t₀ δ F)]
  have hδM := (delta14_properties h4 hδ14).2.1
  have hmd2 := (ball_small_parameters hδ hδM hM).2.2.2
  exact ⟨X, hX, hfix, hclass, huniq, hconstraints,
    hradius M (fun p hp => hX.2.2.1 p hp true true true) hmd2⟩

/-- The Lipschitz constant in the precise step-5 sum norm,,368.
It depends only on the free radius, as required by. -/
def lipschitz14Constant (M : ℝ) : ℝ := 6 * (2 * M + 1)

/-- Graph node GT-CT-14 (statement L.321–326, proof L.328–380): final root export.
For every free radius M at least 4(1+|Λ|), a positive threshold is selected before the
interval and data. The solution map has every stated geometric clause, uniqueness among
all classical solutions, and Lipschitz dependence in the exact sum of top-order seminorms.
There are no invariance, source-comparison, nonemptiness or contraction premises. -/
theorem gtCt14 (Λ : ℝ) (hΛ : Λ < 0) (M : ℝ) (hM : 4 * (1 + |Λ|) ≤ M) :
    0 < delta14 M ∧ 0 < lipschitz14Constant M ∧
    ∀ t₀ δ : ℝ, 0 < δ → δ ≤ delta14 M →
      ∃ solutionMap : (ℝ → ℝ) → Triple,
        (∀ F : ℝ → ℝ, ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)) →
          4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M → GtCt14Conclusion Λ t₀ δ F M (solutionMap F)) ∧
        (∀ F G : ℝ → ℝ, ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)) →
          ContDiffOn ℝ 2 G (Icc t₀ (t₀ + δ)) →
          4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M →
          4 * (1 + |Λ| + fC2Norm t₀ δ G ^ 2) ≤ M →
          topTripleDistance (deltaJ t₀ δ) (solutionMap F) (solutionMap G) ≤
            lipschitz14Constant M * fC2Norm t₀ δ (fun t => F t - G t)) := by
  classical
  have h4 : 4 ≤ M := by linarith [abs_nonneg Λ]
  have hm : 0 ≤ M := by linarith
  refine ⟨(delta14_properties h4 le_rfl).1, ?_, ?_⟩
  · dsimp [lipschitz14Constant]
    positivity
  · intro t₀ δ hδ hδ14
    have hx : ∀ F : ℝ → ℝ, ∃ X : Triple,
        (ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)) ∧
          4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M) → GtCt14Conclusion Λ t₀ δ F M X := by
      intro F
      by_cases hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)) ∧
          4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ M
      · obtain ⟨X, hX⟩ := gtCt14_exists hΛ hδ hδ14 hF.1 hF.2
        exact ⟨X, fun _ => hX⟩
      · exact ⟨(fun _ => 0, fun _ => 0, fun _ => 0), fun h => False.elim (hF h)⟩
    choose solutionMap hsolutionMap using hx
    refine ⟨solutionMap, fun F hF hMF => hsolutionMap F ⟨hF, hMF⟩, ?_⟩
    intro F G hF hG hMF hMG
    have x := hsolutionMap F ⟨hF, hMF⟩
    have y := hsolutionMap G ⟨hG, hMG⟩
    have hd := gtCt14_fixedPoint_lipschitz hδ hδ14 hF hG hMF hMG x.1 y.1 x.2.1 y.2.1
    have hdf : 0 ≤ fC2Norm t₀ δ (fun t => F t - G t) := fC2Norm_nonneg _ _ _
    have hn := topTripleDistance_le (uniqueDiffOn_deltaJ t₀ hδ)
      (by positivity : 0 ≤ 2 * (2 * M + 1) * fC2Norm t₀ δ (fun t => F t - G t))
      x.1.1 y.1.1 hd
    dsimp [lipschitz14Constant]
    nlinarith

end CriticalCollapse.GtCt14
