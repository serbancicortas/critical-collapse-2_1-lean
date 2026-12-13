module

public import CriticalCollapse.Proofs.LocBnc149.BallCore
public import CriticalCollapse.Proofs.GtCt14e.Main
public import CriticalCollapse.Proofs.GtCt14d.Contraction

@[expose] public section

namespace CriticalCollapse.LocexW168

open Set Loc4 Loc4b CriticalCollapse.GtCt14 GtCt14e LocBnc149

/-- Graph node LOCEX-EX (proof L.337-L.355):
at an admissible data-dependent radius, the reviewed free-radius GT-CT-14 theorem
provides a solution map on the requested interval. This export records the ball,
fixed-point, and comparison-class inputs for the datum; the full LOCEX-EX Picard
iteration conclusion is stronger and remains to be assembled. -/
theorem locExEX_selectedRadiusInputs {Λ t₀ δ Mbar : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ Mbar)
    (hδ14 : δ ≤ delta14 Mbar) :
    ∃ solutionMap : (ℝ → ℝ) → Triple,
      (solutionMap F ∈ gtCt14Ball Λ t₀ δ F Mbar ∧
        (EqOn (solutionMap F).1 (gtCt14Map Λ t₀ δ F (solutionMap F)).1
            (deltaJ t₀ δ) ∧
          EqOn (solutionMap F).2.1 (gtCt14Map Λ t₀ δ F (solutionMap F)).2.1
            (deltaJ t₀ δ) ∧
          EqOn (solutionMap F).2.2 (gtCt14Map Λ t₀ δ F (solutionMap F)).2.2
            (deltaJ t₀ δ))) ∧
      solutionMap F ∈ classUJ Λ F t₀ δ := by
  have hroot := loc4Rad hΛ hδ hF hM
  rcases hroot with ⟨_, _, hmaps⟩
  obtain ⟨solutionMap, hmap⟩ := hmaps t₀ δ hδ hδ14
  have hFbound : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ Mbar := hM
  have hFout := hmap.1 F hF hFbound
  rcases hFout with ⟨hball, hfix, hclass, _hunique, _hconstraints, _hpositive⟩
  exact ⟨solutionMap, ⟨⟨hball, hfix⟩, hclass⟩⟩

/-- Graph node LOCEX-EX (proof L.337-L.355):
at the selected admissible radius, the GT-CT-14 Picard map halves the full
`C³ × C² × C²` jet distance on its invariant ball. -/
theorem locExEX_selectedRadiusContraction {Λ t₀ δ Mbar ε : ℝ} {F : ℝ → ℝ}
    (_hΛ : Λ < 0) (hδ : 0 < δ)
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ Mbar)
    (hδ14 : δ ≤ delta14 Mbar) {X Y : Triple}
    (hX : X ∈ gtCt14Ball Λ t₀ δ F Mbar)
    (hY : Y ∈ gtCt14Ball Λ t₀ δ F Mbar)
    (hjet : TripleDist (deltaJ t₀ δ) X Y ε) :
    TripleDist (deltaJ t₀ δ)
      (gtCt14Map Λ t₀ δ F X) (gtCt14Map Λ t₀ δ F Y) (ε / 2) := by
  have hM4 : 4 ≤ Mbar := by
    have hΛabs : 0 ≤ |Λ| := abs_nonneg Λ
    have hFn : 0 ≤ fC2Norm t₀ δ F := fC2Norm_nonneg t₀ δ F
    have hFn2 : 0 ≤ fC2Norm t₀ δ F ^ 2 := sq_nonneg (fC2Norm t₀ δ F)
    nlinarith
  obtain ⟨_, hδM, _, hδC⟩ := delta14_properties hM4 hδ14
  exact gtCt14Map_contraction hδ hδM hδC hF hM hX hY hjet

/-- LOCEX-CLOSE C3 (review C3): the explicit
base triple `startTriple` is in the selected-radius ball before the fixed-point
argument, for the exact `C²` data regularity of LOCEX-EX. -/
theorem locExEX_selectedRadiusStart {Λ t₀ δ Mbar : ℝ} {F : ℝ → ℝ}
    (hδ : 0 < δ) (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)))
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ Mbar)
    (hδ14 : δ ≤ delta14 Mbar) :
    startTriple Λ t₀ δ F ∈ gtCt14Ball Λ t₀ δ F Mbar := by
  have hM4 : 4 ≤ Mbar := by
    have hΛabs : 0 ≤ |Λ| := abs_nonneg Λ
    have hFn2 : 0 ≤ fC2Norm t₀ δ F ^ 2 := sq_nonneg (fC2Norm t₀ δ F)
    nlinarith
  obtain ⟨_, hδM, _, _⟩ := delta14_properties hM4 hδ14
  have hδ1 : δ ≤ 1 := by nlinarith [hδM]
  exact startTriple_mem hδ hδ1 hF hM

end CriticalCollapse.LocexW168
