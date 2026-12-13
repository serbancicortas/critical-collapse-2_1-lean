module

public import CriticalCollapse.Proofs.GtCt14b.Ball
public import CriticalCollapse.Proofs.GtCt14e.Main

/-!
Common clauses from the source for LOC4-RAD and LOC4-BALL.
The ball carrier and its ordered within-domain jets are reused from GT-CENTRE-THEOREM.
-/

@[expose] public section

namespace CriticalCollapse.LocBnc149

open Set Abel Loc4 Loc4b CentreExt SmallSet2.Unique CriticalCollapse.GtCt14

/-- Graph node LOC4-RAD (proof reuse L.164–171): the datum-dependent
radius lower bound implies the free-radius lower bound required by GT-CT-14. -/
theorem loc4Rad_radiusLowerBound {Λ N Mbar : ℝ}
    (hM : 4 * (1 + |Λ| + N ^ 2) ≤ Mbar) :
    4 * (1 + |Λ|) ≤ Mbar := by
  nlinarith [sq_nonneg N]

/-- Graph node LOC4-RAD (proof reuse L.164–171): with the datum-dependent
lower bound on `Mbar`, the complete GT-CT-14 conclusion holds at that free radius. The result is
the imported root theorem's clauses stated directly, with no locally invented result bundle. -/
theorem loc4Rad {Λ t₀ δ Mbar : ℝ} (hΛ : Λ < 0) (_hδ : 0 < δ) {F : ℝ → ℝ}
    (_hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + GtCt14.fC2Norm t₀ δ F ^ 2) ≤ Mbar) :
    0 < GtCt14.delta14 Mbar ∧ 0 < GtCt14.lipschitz14Constant Mbar ∧
    ∀ a ε : ℝ, 0 < ε → ε ≤ GtCt14.delta14 Mbar →
      ∃ solutionMap : (ℝ → ℝ) → Triple,
        (∀ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Icc a (a + ε)) →
          4 * (1 + |Λ| + GtCt14.fC2Norm a ε f ^ 2) ≤ Mbar →
          (solutionMap f ∈ gtCt14Ball Λ a ε f Mbar ∧
            (EqOn (solutionMap f).1 (gtCt14Map Λ a ε f (solutionMap f)).1 (deltaJ a ε) ∧
              EqOn (solutionMap f).2.1 (gtCt14Map Λ a ε f (solutionMap f)).2.1 (deltaJ a ε) ∧
              EqOn (solutionMap f).2.2 (gtCt14Map Λ a ε f (solutionMap f)).2.2 (deltaJ a ε)) ∧
            solutionMap f ∈ classUJ Λ f a ε ∧
            (∀ Y ∈ classUJ Λ f a ε,
              EqOn Y.1 (solutionMap f).1 (deltaJ a ε) ∧
              EqOn Y.2.1 (solutionMap f).2.1 (deltaJ a ε) ∧
              EqOn Y.2.2 (solutionMap f).2.2 (deltaJ a ε)) ∧
            ((∀ p ∈ centreTriangle a (a + ε),
                GT03.constraintU (centreTriangle a (a + ε))
                  (fun q => Real.exp (toNullField (solutionMap f).2.1 q))
                  (toNullField (solutionMap f).1) (toNullField (solutionMap f).2.2) p = 0 ∧
                GT03.constraintV (centreTriangle a (a + ε))
                  (fun q => Real.exp (toNullField (solutionMap f).2.1 q))
                  (toNullField (solutionMap f).1) (toNullField (solutionMap f).2.2) p = 0) ∧
              (∀ t ∈ Icc a (a + ε),
                hawkingMass Λ (centreTriangle a (a + ε))
                  (fun q => Real.exp (toNullField (solutionMap f).2.1 q))
                  (toNullField (solutionMap f).1) (t, t) = 0) ∧
              (∀ p ∈ centreTriangle a (a + ε), p.1 < p.2 →
                0 < toNullField (solutionMap f).1 p)) ∧
            (∀ p ∈ deltaJ a ε, p.1 / 2 ≤ (solutionMap f).1 p))) ∧
        (∀ f g : ℝ → ℝ, ContDiffOn ℝ 2 f (Icc a (a + ε)) →
          ContDiffOn ℝ 2 g (Icc a (a + ε)) →
          4 * (1 + |Λ| + GtCt14.fC2Norm a ε f ^ 2) ≤ Mbar →
          4 * (1 + |Λ| + GtCt14.fC2Norm a ε g ^ 2) ≤ Mbar →
          topTripleDistance (deltaJ a ε) (solutionMap f) (solutionMap g) ≤
            GtCt14.lipschitz14Constant Mbar *
              GtCt14.fC2Norm a ε (fun t => f t - g t)) := by
  exact GtCt14e.gtCt14 Λ hΛ Mbar
    (loc4Rad_radiusLowerBound (N := GtCt14.fC2Norm t₀ δ F) hM)

/-- Graph node LOC4-RAD: the explicit GT-CT-14 threshold can be chosen
non-increasing in its free-radius argument. -/
theorem loc4Rad_thresholdAntitone {M₁ M₂ : ℝ} (hM₁ : 4 ≤ M₁) (hM : M₁ ≤ M₂) :
    GtCt14.delta14 M₂ ≤ GtCt14.delta14 M₁ := by
  have hM₂ : 0 ≤ M₂ := by linarith
  have hM₁₀ : 0 ≤ M₁ := by linarith
  have hM₁pos : 0 < M₁ := by linarith
  have hM₂pos : 0 < M₂ := by linarith
  have hr : GtCt14.radiusJetConstant M₁ ≤ GtCt14.radiusJetConstant M₂ := by
    unfold GtCt14.radiusJetConstant
    gcongr
  have hw : GtCt14.lapseJetConstant M₁ ≤ GtCt14.lapseJetConstant M₂ := by
    unfold GtCt14.lapseJetConstant
    gcongr
  have hs : GtCt14.scalarJetConstant M₁ ≤ GtCt14.scalarJetConstant M₂ := by
    unfold GtCt14.scalarJetConstant
    gcongr
  have hc : GtCt14.sourceConstant M₁ ≤ GtCt14.sourceConstant M₂ := by
    unfold GtCt14.sourceConstant
    linarith
  have h1 : 1 / (4 * M₂) ≤ 1 / (4 * M₁) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : 1 / (40 * M₂ ^ 3) ≤ 1 / (40 * M₁ ^ 3) := by
    have hpow : M₁ ^ 3 ≤ M₂ ^ 3 := by gcongr
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h3 : 1 / (4 * GtCt14.sourceConstant M₂) ≤
      1 / (4 * GtCt14.sourceConstant M₁) := by
    have hp1 := (GtCt14.sourceConstant_bounds hM₁₀).1
    have hp2 := (GtCt14.sourceConstant_bounds hM₂).1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  unfold GtCt14.delta14
  exact min_le_min h1 (min_le_min h2 h3)

/-- Graph node LOC4-BALL: membership in the GT-CT-14 ball gives its
source-defined centre jets and ordered top-derivative bounds verbatim. -/
theorem loc4Ball_sourceBallClauses {Λ t₀ δ M : ℝ} {F : ℝ → ℝ} {X : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F M) :
    BallGamma Λ t₀ δ F X ∧ BallBounds t₀ δ F M X := by
  exact ⟨hX.2.1, hX.2.2⟩

end CriticalCollapse.LocBnc149
