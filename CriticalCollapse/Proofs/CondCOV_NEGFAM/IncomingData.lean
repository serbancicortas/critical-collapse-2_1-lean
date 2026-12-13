module

public import CriticalCollapse.Proofs.B0ChainA.H1SourceSelected
public import CriticalCollapse.Proofs.Rii283.XiData
public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Proofs.NonColl.LandedBackgroundJetCompatibility

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 B0ChainA Elem FrontierBP

set_option autoImplicit false

/-- The smooth interior of the standing background supplies the curve data
required by full-width existence, with its coefficient fixed before choosing
the incoming cone or the background fields. -/
theorem COV_NEGFAM_curve_data_domains (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > (0 : ℝ), ∃ A > (0 : ℝ),
      ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > (0 : ℝ), ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsB0Solution n Λ uIn V₀ Ω r φ →
        HasCurveCData (b0c n) Λ uIn (CriticalCollapse.regionI (b0c n) Λ uIn) A
          (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) ∧
        HasCurveCData (b0c n) Λ uIn (b0D uIn) A
          (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) := by
  have hc := (b0Par_c_sq_mem n hn).1
  obtain ⟨UD, hUD, A, hA, hData⟩ := Riid288.mainPropositionRegionII_dataOnCurveC_of_solution
    Λ hΛ (b0c n) (by linarith [hc.1]) hc.2
  obtain ⟨UP, hUP, _, hGeometry⟩ := b0_source_cutoff n Λ hΛ
  refine ⟨min UP UD, lt_min hUP hUD, A, hA, ?_⟩
  intro uIn huIn V₀ hV₀ Ω r φ hBg
  have huD : uIn ∈ Ico (-UD) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans huIn.1, huIn.2⟩
  have huP : |uIn| ≤ UP := by
    rw [abs_of_neg huIn.2]
    exact (neg_le.mp huIn.1).trans (min_le_left _ _)
  obtain ⟨hPaper, hCentre⟩ :=
    NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ huIn.2 hV₀ hBg
  have hSubset : B0.regionI n Λ uIn ⊆ b0D uIn := fun _ hp =>
    ⟨hp.1, hp.2.2.1, hp.2.2.2.trans_lt (b0vC_neg n hΛ hp.2.1)⟩
  have hUnique := (glue_physical_domains hΛ huIn.2 (hGeometry uIn huP)).1.unique
  have hInterior := Model2.isDoubleNullSolution_mono (hPaper 2 le_rfl) hSubset hUnique
  have hCenterInterior := RiiOwnerB.centerData_restrict (hPaper 2 le_rfl) hUnique hSubset hCentre
  rw [B0in286.b0RegionI_eq_regionI hn Λ uIn] at hInterior hCenterInterior
  have hRegional := hData uIn huD (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) hInterior hCenterInterior
  have hRI := B0in286.b0RegionI_eq_regionI hn Λ uIn
  rw [hRI] at hSubset hUnique
  have hCurve : CriticalCollapse.curveC (b0c n) Λ uIn ⊆ CriticalCollapse.regionI (b0c n) Λ uIn := by
    intro p hp
    have hh := Riid288.mem_curveC_iff_vCurve.mp hp
    rw [← hRI]
    have he : p.2 = Elem.b0vC n Λ p.1 := hh.2.trans (hyp51_frozen_curve hn Λ p.1).symm
    refine ⟨hh.1.1,hh.1.2,?_,he.le⟩
    rw [he]
    exact (glue_curve_gap hΛ huIn.2 (hGeometry uIn huP) p.1 hh.1).le
  exact ⟨hRegional, Rii283.Xi.hasCurveCData_extension (hPaper 2 le_rfl) hUnique hSubset hCurve hRegional⟩

/-- The smooth interior of the standing background supplies the curve data
required by full-width existence, with its coefficient fixed before choosing
the incoming cone or the background fields. -/
theorem COV_NEGFAM_curve_data (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > (0 : ℝ), ∃ A > (0 : ℝ),
      ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > (0 : ℝ), ∀ Ω r φ : ℝ × ℝ → ℝ,
        IsB0Solution n Λ uIn V₀ Ω r φ →
        HasCurveCData (b0c n) Λ uIn (CriticalCollapse.regionI (b0c n) Λ uIn) A
          (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) := by
  obtain ⟨U,hU,A,hA,h⟩ := COV_NEGFAM_curve_data_domains n hn Λ hΛ
  exact ⟨U,hU,A,hA, fun u hu V hV Ω r φ hBg => (h u hu V hV Ω r φ hBg).1⟩

end CriticalCollapse.Cond
