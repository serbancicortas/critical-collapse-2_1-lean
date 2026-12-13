module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripSmoothCorrectedChart

@[expose] public section

namespace CriticalCollapse.NonColl

open Set EpsChainB RrChainB

/-- Graph node SEAM-C3-S1 (RR64B-CLOSE §2.4).
A closed smooth interval of the corrected chart comes from an explicit
closed negative physical interval. The physical-to-corrected map has
the positive product Jacobian and its first two within-domain
derivatives are bounded on that interval. -/
theorem seamC3S1_physicalChartJacobian
    {a b l h β : ℝ} {H : ℝ → ℝ}
    (hβ : 0 < β) (hb : b < 0) (hlh : l < h)
    (hI : Icc l h ⊆ Icc a b) (hH : ContDiffOn ℝ 1 H (Icc a b))
    (hSmooth : ContDiffOn ℝ 3 H (Icc l h)) :
    let P := negativePowerChart β
    let J := Icc (negativePowerChart β⁻¹ l) (negativePowerChart β⁻¹ h)
    let g := renormalizedV H b ∘ P
    let j := derivWithin g J
    let j₁ := derivWithin j J
    let j₂ := derivWithin j₁ J
    UniqueDiffOn ℝ J ∧ ContDiffOn ℝ 3 g J ∧ J ⊆ Iio 0 ∧
    MapsTo P J (Icc l h) ∧
    (∀ v < 0, P v ∈ Icc l h → v ∈ J) ∧
    (∀ v ∈ J, j v = (β*(-v)^(β-1))*Real.exp (H (P v))) ∧
    ∃ C ≥ 0, ∀ v ∈ J, |j v| ≤ C ∧ |j₁ v| ≤ C ∧ |j₂ v| ≤ C := by
  intro P J g j j₁ j₂
  have hhi := (hI (show h ∈ Icc l h from ⟨hlh.le,le_rfl⟩)).2.trans_lt hb
  have hlo := hlh.trans hhi
  have hp := negativePowerChart_diffeomorphism hβ 3
  have hJne : negativePowerChart β⁻¹ l < negativePowerChart β⁻¹ h :=
    hp.symm.strictMonoOn hlo hhi hlh
  have hJU : UniqueDiffOn ℝ J := uniqueDiffOn_Icc hJne
  have hJneg : J ⊆ Iio (0 : ℝ) :=
    fun _ hv => hv.2.trans_lt (hp.mapsTo_inv hhi)
  have hPmap : MapsTo P J (Icc l h) := by
    intro v hv
    have hl := hp.strictMonoOn.monotoneOn (hp.mapsTo_inv hlo) (hJneg hv) hv.1
    have hh := hp.strictMonoOn.monotoneOn (hJneg hv) (hp.mapsTo_inv hhi) hv.2
    exact ⟨(hp.rightInvOn hlo) ▸ hl,(hp.rightInvOn hhi) ▸ hh⟩
  have hin (v : ℝ) (hv : v < 0) (hPv : P v ∈ Icc l h) : v ∈ J := by
    have ha := hp.symm.strictMonoOn.monotoneOn hlo (hp.mapsTo hv) hPv.1
    have hb := hp.symm.strictMonoOn.monotoneOn (hp.mapsTo hv) hhi hPv.2
    exact ⟨(hp.leftInvOn hv) ▸ ha,(hp.leftInvOn hv) ▸ hb⟩
  have hNt : (Icc l h).Nontrivial := ⟨l,⟨le_rfl,hlh.le⟩,h,⟨hlh.le,le_rfl⟩,hlh.ne⟩
  obtain ⟨hχ,_⟩ := firstStrip_correctedChart_sideDiffeo hH.continuousOn hI
    ordConnected_Icc hNt hSmooth
  have hg : ContDiffOn ℝ 3 g J :=
    (hχ.contDiffOn.of_le (by norm_num)).comp
      (hp.contDiffOn.mono hJneg) hPmap
  have hj : ContDiffOn ℝ 2 j J := hg.derivWithin hJU (by norm_num)
  have hj₁ : ContDiffOn ℝ 1 j₁ J := hj.derivWithin hJU (by norm_num)
  have hj₂ : ContDiffOn ℝ 0 j₂ J := hj₁.derivWithin hJU (by norm_num)
  refine ⟨hJU,hg,hJneg,hPmap,hin,?_,?_⟩
  · intro v hv
    have hOuter := rrF1ChDef_hasDerivWithinAt hH.continuousOn (hI (hPmap hv))
    have hInner := (negativePowerChart_hasDerivAt (p := β) (hJneg hv)).hasDerivWithinAt (s := J)
    exact ((hOuter.comp v hInner (hPmap.mono_right hI)).derivWithin (hJU v hv)).trans (mul_comm _ _)
  have hCpt : IsCompact J := isCompact_Icc
  obtain ⟨C₀,hC₀⟩ := hCpt.bddAbove_image hj.continuousOn.abs
  obtain ⟨C₁,hC₁⟩ := hCpt.bddAbove_image hj₁.continuousOn.abs
  obtain ⟨C₂,hC₂⟩ := hCpt.bddAbove_image hj₂.continuousOn.abs
  let C := max 0 (max C₀ (max C₁ C₂))
  refine ⟨C,le_max_left _ _,fun v hv => ⟨?_,?_,?_⟩⟩
  · exact (hC₀ ⟨v,hv,rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC₁ ⟨v,hv,rfl⟩).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (hC₂ ⟨v,hv,rfl⟩).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

end CriticalCollapse.NonColl
