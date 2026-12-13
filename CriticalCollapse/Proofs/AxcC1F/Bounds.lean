module

public import CriticalCollapse.Proofs.AxcU3.Theorem

@[expose] public section

namespace CriticalCollapse.AxcC1F

open AxcEU AxcLip AxcK3Verified Set

/-- The arbitrary comparison upper bound PiHat, chosen to be exactly the
maximum of E0 and the two scalar P sup norms, CTMAIN-ORDER B.5 L.344-L.347.
The supremum is the existing full-quadrant fieldSup from AxcK3. -/
noncomputable def comparisonPi {η Λ : ℝ} (E₀ : ℝ)
    (X Y : AxcGeo2.C1Class η Λ) : ℝ :=
  max E₀ (max (fieldSup η (AxcGeo2.scalarP η X.φ))
    (fieldSup η (AxcGeo2.scalarP η Y.φ)))

/-- The maximum of the four mixed-source sup norms, CTMAIN-ORDER B.5
L.345-L.347. The evolution equations identify these with the four mixed
radius/metric derivatives; no second scalar derivative bound is used. -/
noncomputable def comparisonG {η Λ : ℝ} (X Y : AxcGeo2.C1Class η Λ) : ℝ :=
  max (max (fieldSup η (AxcGeo2.radiusSource Λ X.r X.ω))
    (fieldSup η (AxcGeo2.radiusSource Λ Y.r Y.ω)))
    (max (fieldSup η (AxcGeo2.omegaSource η Λ X.ω X.φ))
      (fieldSup η (AxcGeo2.omegaSource η Λ Y.ω Y.φ)))

/-- The explicit comparison cutoff with exactly the dependence stated in
CTMAIN-ORDER B.5 L.347-L.358: a,b,E0,|Lambda| and the two source upper
bounds. The edge interval remains a separate domain cap. -/
noncomputable def comparisonCutoff {η Λ : ℝ} (a b E₀ : ℝ)
    (X Y : AxcGeo2.C1Class η Λ) : ℝ :=
  AxcEU2.analyticCutoff a b E₀ |Λ| (comparisonPi E₀ X Y) (comparisonG X Y)

/-- Graph node GT-AXC#c1-solution (CTMAIN-ORDER B.5 L.344-L.358):
compact-domain continuity proves the full-quadrant supremum bound needed
for comparison, including the corner. -/
theorem abs_le_fieldSup_of_continuous {η : ℝ} {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (quadrant η)) {z : ℝ × ℝ} (hz : z ∈ quadrant η) :
    |f z| ≤ fieldSup η f := by
  exact le_csSup ((isCompact_Icc.prod isCompact_Icc).bddAbove_image hf.abs) ⟨z, hz, rfl⟩

/-- Graph node GT-AXC#c1-solution (CTMAIN-ORDER B.5 L.344):
the canonical PiHat is an admissible upper bound on E0. -/
theorem le_comparisonPi {η Λ E₀ : ℝ} (X Y : AxcGeo2.C1Class η Λ) :
    E₀ ≤ comparisonPi E₀ X Y := le_max_left _ _

/-- Graph node GT-AXC#c1-solution (CTMAIN-ORDER B.5 L.344-L.350):
C1 regularity itself supplies both source-bound records at the exact
comparison sup norms, without an additional boundedness hypothesis. -/
theorem comparison_sourceBounds {η Λ E₀ : ℝ} (X Y : AxcGeo2.C1Class η Λ) :
    SourceBounds η Λ X.r X.ω X.φ (comparisonPi E₀ X Y) (comparisonG X Y) ∧
      SourceBounds η Λ Y.r Y.ω Y.φ (comparisonPi E₀ X Y) (comparisonG X Y) := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro z hz
      exact (abs_le_fieldSup_of_continuous X.continuous_p hz).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · intro z hz
      exact (abs_le_fieldSup_of_continuous X.continuous_radiusSource hz).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · intro z hz
      exact (abs_le_fieldSup_of_continuous X.continuous_omegaSource hz).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  · refine ⟨?_, ?_, ?_⟩
    · intro z hz
      exact (abs_le_fieldSup_of_continuous Y.continuous_p hz).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · intro z hz
      exact (abs_le_fieldSup_of_continuous Y.continuous_radiusSource hz).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · intro z hz
      exact (abs_le_fieldSup_of_continuous Y.continuous_omegaSource hz).trans
        ((le_max_right _ _).trans (le_max_right _ _))

/-- Graph node GT-AXC#c1-solution (CTMAIN-ORDER B.5 L.344-L.363):
any two C1-class solutions with the same edge data agree near the corner.
The positive comparison size is computed from their first-order source
sup norms. Neither solution needs to be regular. Every smaller quadrant,
including its boundary and corner, is covered. -/
theorem gtAxcC1Solution_uniqueness {e : Edges} {ηbar ηe a b E₀ Λ : ℝ}
    (he : HasEdgeData e ηe a b E₀) (X Y : AxcGeo2.C1Class ηbar Λ)
    (hηbare : ηbar ≤ ηe)
    (hXE : HasIFEdges ηbar e X.r X.ω X.φ) (hYE : HasIFEdges ηbar e Y.r Y.ω Y.φ)
    (hφE : ∀ y ∈ Icc 0 ηbar, X.φ (0, y) = Y.φ (0, y)) :
    0 < comparisonCutoff a b E₀ X Y ∧
      ∀ η : ℝ, η ≤ min ηbar (comparisonCutoff a b E₀ X Y) →
        EqOn X.r Y.r (quadrant η) ∧ EqOn X.ω Y.ω (quadrant η) ∧
          EqOn X.φ Y.φ (quadrant η) := by
  have hb := comparison_sourceBounds (E₀ := E₀) X Y
  have hp := le_comparisonPi (E₀ := E₀) X Y
  have hpos := (AxcU3.gtAxcUniqueness_scoped (η := ηbar) he X.lambda_neg X.eta_pos
    hηbare hp (AxcGeo2.gtAxcIfForm X).1 (AxcGeo2.gtAxcIfForm Y).1 hXE hYE hb.1 hb.2).1
  refine ⟨hpos, ?_⟩
  intro η hsize
  exact AxcU3.gtAxcUniqueness_c1_allSizes_scoped he X Y hηbare hp hXE hYE hb.1 hb.2 hφE hsize

end CriticalCollapse.AxcC1F
