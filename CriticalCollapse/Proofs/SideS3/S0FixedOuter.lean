module

public import CriticalCollapse.Proofs.SideS3.S0Majorant

/-! # Second radial differentiation below a fixed outer cutoff
Source: L.264–268.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK
  CriticalCollapse.SideS CriticalCollapse.SideS2

/-- Graph node GT-CT-S0 (L.264): the landed extended radial formula has the
same actual radial derivative as the original formula when 0 < σ < ρ. -/
lemma hasDerivAt_sideWR1_source {t₀ δ ρ σ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) (hσ : 0 < σ) (hσρ : σ < ρ)
    (htlo : t₀+ρ < t) (hthi : t < t₀+δ-ρ) :
    HasDerivAt (fun r => sideWR1 g r σ t)
      (sideWT (partialV (sideTriangle t₀ δ) g) ρ σ t-sideWR1 g ρ σ t/ρ) ρ := by
  have he : (fun r => sideWR1 g r σ t) =ᶠ[𝓝 ρ] (fun r => sideWR g r σ t) := by
    filter_upwards [Ioi_mem_nhds hσρ] with r hr
    exact sideWR1_eq hσ (show σ ≤ r from hr.le) g
  simpa only [sideWR1_eq hσ hσρ.le g] using
    (gtCtS0_innerHomogeneous hg hσ hσρ.le htlo hthi).congr_of_eventuallyEq he

/-- Graph node GT-CT-S0 (L.264–268): one more radial derivative can be moved
under the σ integral on `[0,a]` for every cutoff a < ρ. The derivative integrand is
integrable at zero under exactly the source C¹ data hypothesis. -/
theorem gtCtS0_fixedOuterSecond {t₀ δ ρ a t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) (ha : 0 ≤ a) (haρ : a < ρ)
    (htlo : t₀+ρ < t) (hthi : t < t₀+δ-ρ) :
    IntervalIntegrable (fun σ => σ*sideWT (partialV (sideTriangle t₀ δ) g) ρ σ t-
      σ*sideWR1 g ρ σ t/ρ) volume 0 a ∧
    HasDerivAt (fun r => ∫ σ in (0:ℝ)..a, σ*sideWR1 g r σ t)
      (∫ σ in (0:ℝ)..a, σ*sideWT (partialV (sideTriangle t₀ δ) g) ρ σ t-
        σ*sideWR1 g ρ σ t/ρ) ρ := by
  have hρ : 0 < ρ := lt_of_le_of_lt ha haρ
  have hδ : 0 < δ := by linarith
  let Δ := sideTriangle t₀ δ
  let gt := partialV Δ g
  have hgt : ContinuousOn gt Δ :=
    (hg.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const
  let L := (ρ+a)/2
  let U := min (2*ρ) (min (t-t₀) (t₀+δ-t))
  have hL : L < ρ := by dsimp [L]; linarith
  have hU : ρ < U := by dsimp [U]; exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hr_facts : ∀ r ∈ Ioo L U, (r,t) ∈ Δ ∧ r ∈ Icc (ρ/2) (2*ρ) ∧ a < r ∧ t₀+r < t ∧ t < t₀+δ-r := by
    intro r hr
    have hrl : L < r := hr.1
    have hru : r < 2*ρ ∧ r < t-t₀ ∧ r < t₀+δ-t := by simpa only [U,lt_min_iff] using hr.2
    have har : a < r := by dsimp [L] at hrl; linarith
    exact ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,
      ⟨by dsimp [L] at hrl; linarith, hru.1.le⟩,har,by linarith [hru.2.1],by linarith [hru.2.2]⟩
  let K : ℝ × ℝ → ℝ := fun q => g (sideProject t₀ δ q)
  let Kt : ℝ × ℝ → ℝ := fun q => gt (sideProject t₀ δ q)
  have hK : Continuous K := hg.continuousOn.comp_continuous (continuous_sideProject t₀ δ)
    (fun q => sideProject_mem hδ.le q)
  have hKt : Continuous Kt := hgt.comp_continuous (continuous_sideProject t₀ δ)
    (fun q => sideProject_mem hδ.le q)
  have hKM : ∀ q, |K q| ≤ sideC0Norm t₀ δ g := fun q => abs_le_sideC0Norm hg.continuousOn (sideProject_mem hδ.le q)
  have he : EqOn K g Δ := fun q hq => by simp only [K,sideProject_eq_self hq]
  have het : EqOn Kt gt Δ := fun q hq => by simp only [Kt,sideProject_eq_self hq]
  have hρmem : ρ ∈ Ioo L U := ⟨hL,hU⟩
  have hp := (hr_facts ρ hρmem).1
  have hmeas (r : ℝ) (hr : r ∈ Ioo L U) :
      AEStronglyMeasurable (fun σ => σ*sideWR1 g r σ t) (volume.restrict (Ioc 0 a)) := by
    have hf := hr_facts r hr
    apply (measurable_inner_positive hK (by linarith [hf.2.1.1]) t a).2.congr
    apply (ae_restrict_iff' measurableSet_Ioc).2
    exact Eventually.of_forall fun σ hσ => by
      simp only [sideWR1_congr he hf.1 ⟨hσ.1.le,by linarith [hσ.2,hf.2.2.1]⟩]
  have hWtm : AEStronglyMeasurable (fun σ => σ*sideWT gt ρ σ t) (volume.restrict (Ioc 0 a)) := by
    have hm := (aestronglyMeasurable_sideWT (ρ := ρ) (t := t) hKt).mono_measure
      (Measure.restrict_mono (show Ioc 0 a ⊆ Ioc 0 ρ from Ioc_subset_Ioc_right haρ.le) le_rfl)
    apply hm.congr
    apply (ae_restrict_iff' measurableSet_Ioc).2
    exact Eventually.of_forall fun σ hσ => by simp only [sideWT_congr het hp ⟨hσ.1.le,hσ.2.trans haρ.le⟩]
  have hi : IntervalIntegrable (fun σ => σ*sideWR1 g ρ σ t) volume 0 a := by
    apply (hasDerivAt_fixedOuter hK hKM hρ ha haρ.le t).1.congr
    intro σ hσ
    rw [uIoc_of_le ha] at hσ
    simp only [sideWR1_congr he hp ⟨hσ.1.le,hσ.2.trans haρ.le⟩]
  apply intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r σ => σ*sideWR1 g r σ t)
    (F' := fun r σ => σ*sideWT gt r σ t-σ*sideWR1 g r σ t/r)
    (bound := s0SecondMajorant ρ (sideC0Norm t₀ δ g) (sideC0Norm t₀ δ gt))
    (s := Ioo L U) (Ioo_mem_nhds hL hU)
  · filter_upwards [Ioo_mem_nhds hL hU] with r hr
    rw [uIoc_of_le ha]
    exact hmeas r hr
  · exact hi
  · rw [uIoc_of_le ha]
    simpa only [div_eq_mul_inv,Pi.sub_apply] using! hWtm.sub ((hmeas ρ hρmem).mul_const (ρ⁻¹))
  · rw [uIoc_of_le ha]
    exact Eventually.of_forall fun σ hσ r hr => by
      have hf := hr_facts r hr
      have hσr : σ < r := lt_of_le_of_lt hσ.2 hf.2.2.1
      have hbound := gtCtS0_secondRadialMajorant hg hρ hf.2.1
        (show σ ∈ Ioc 0 ρ from ⟨hσ.1,hσ.2.trans haρ.le⟩) hσr.le hf.2.2.2.1 hf.2.2.2.2
      have heq := (gtCtS0_hasDerivAt_innerRadial hg hσ.1 hσr.le hf.2.2.2.1 hf.2.2.2.2).unique
        (gtCtS0_innerHomogeneous hg hσ.1 hσr.le hf.2.2.2.1 hf.2.2.2.2)
      dsimp only [gt,Δ]
      rw [sideWR1_eq hσ.1 hσr.le g,mul_div_assoc,← mul_sub,← heq,Real.norm_eq_abs]
      exact hbound
  · exact intervalIntegrable_s0SecondMajorant _ _ _ _ _
  · rw [uIoc_of_le ha]
    exact Eventually.of_forall fun σ hσ r hr => by
      have hf := hr_facts r hr
      have hd := (hasDerivAt_sideWR1_source hg hσ.1 (lt_of_le_of_lt hσ.2 hf.2.2.1)
        hf.2.2.2.1 hf.2.2.2.2).const_mul σ
      convert hd using 1
      ring

end CriticalCollapse.SideS3
