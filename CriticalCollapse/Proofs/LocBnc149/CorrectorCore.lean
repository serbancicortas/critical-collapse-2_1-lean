module

public import CriticalCollapse.Proofs.LocBnc149.BallCore

/-!
The C² estimate for the source corrector `A[G]` in BNC09-00#corrector.
This uses the FL-A average operator and the source max jet seminorm.
-/

@[expose] public section

namespace CriticalCollapse.LocBnc149

open Set Loc4 GtCt14

/-- The source vanishing-jet class `𝒱` on a closed triangle `D` (with the
corrector use at L.126–130): the radius component vanishes through order two on the centre edge,
the lapse component through order one, and the scalar component in value and radial derivative.
All derivatives are within `D`. -/
def bnc0900ClassV (D : Set (ℝ × ℝ)) : Set Triple :=
  {Z | (∀ t, (0, t) ∈ D →
        Z.1 (0, t) = 0 ∧ partialU D Z.1 (0, t) = 0 ∧ partialV D Z.1 (0, t) = 0 ∧
          partialU D (partialU D Z.1) (0, t) = 0 ∧
          partialU D (partialV D Z.1) (0, t) = 0 ∧
          partialV D (partialU D Z.1) (0, t) = 0 ∧
          partialV D (partialV D Z.1) (0, t) = 0) ∧
      (∀ t, (0, t) ∈ D →
        Z.2.1 (0, t) = 0 ∧ partialU D Z.2.1 (0, t) = 0 ∧ partialV D Z.2.1 (0, t) = 0) ∧
      (∀ t, (0, t) ∈ D → Z.2.2 (0, t) = 0 ∧ partialU D Z.2.2 (0, t) = 0)}

/-- BNC09-00#corrector: for a C² datum `G`, the averaged
corrector `A[G]` has C² jet distance at most the source C² norm of `G`. -/
theorem bnc09Corrector_averageC2Bound {t₀ δ : ℝ} (hδ : 0 < δ) {G : ℝ → ℝ}
    (hG : ContDiffOn ℝ 2 G (Icc t₀ (t₀ + δ))) :
    JetDist 2 (deltaJ t₀ δ) (centreA G) (fun _ => 0) (fC2Norm t₀ δ G) := by
  apply GtCt14.jetBound_two
  · intro p hp
    have h := GtCt14.centreA_word_le hδ hG [] (by simp) hp
    simpa [Flat.flatWordDerivative] using h
  · exact fun p hp d => GtCt14.centreA_pd_le hδ hG d hp
  · exact fun p hp d₁ d₂ => GtCt14.centreA_pd2_le hδ hG d₁ d₂ hp

end CriticalCollapse.LocBnc149
