module

public import CriticalCollapse.Proofs.SideS2.OuterRegularity
public import CriticalCollapse.Proofs.SideS2.RadialMajorant

/-! # Radial outer differentiation for GT-CT-S3a
Source: L.239–244.
-/

@[expose] public section
namespace CriticalCollapse.SideS2

open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK CriticalCollapse.SideS

/-- The radial outer derivative formula at source L.240–242. -/
noncomputable def sideSR (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..p.1, σ * sideWR1 g p.1 σ p.2

/-- Graph node GT-CT-S3a (L.244): measurability of both weighted inner formulas
on any finite positive `σ` interval. -/
lemma measurable_inner_positive {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    {ρ : ℝ} (hρ : 0 < ρ) (t a : ℝ) :
    AEStronglyMeasurable (fun σ => σ * sideW1 g ρ σ t) (volume.restrict (Ioc 0 a)) ∧
    AEStronglyMeasurable (fun σ => σ * sideWR1 g ρ σ t) (volume.restrict (Ioc 0 a)) := by
  have hmap (σ : ℝ) : ContinuousAt (fun σ : ℝ => (ρ, σ, t)) σ := by fun_prop
  have hW : ContinuousOn (fun σ => σ * sideW1 g ρ σ t) (Ioi 0) := by
    intro σ hσ
    exact (continuousAt_id.mul ((continuousAt_sideW1 (t := t) hg hρ hσ).1.comp (f := fun σ : ℝ => (ρ, σ, t)) (hmap σ))).continuousWithinAt
  have hWR : ContinuousOn (fun σ => σ * sideWR1 g ρ σ t) (Ioi 0) := by
    intro σ hσ
    exact (continuousAt_id.mul ((continuousAt_sideW1 (t := t) hg hρ hσ).2.comp (f := fun σ : ℝ => (ρ, σ, t)) (hmap σ))).continuousWithinAt
  exact ⟨(hW.aestronglyMeasurable measurableSet_Ioi).mono_measure
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl),
    (hWR.aestronglyMeasurable measurableSet_Ioi).mono_measure
      (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)⟩

/-- Graph node GT-CT-S3a (L.239): integrability of the original outer integrand,
written using the extended kernel. -/
lemma intervalIntegrable_sideW1 {g : ℝ × ℝ → ℝ} {M ρ : ℝ}
    (hg : Continuous g) (hgM : ∀ p, |g p| ≤ M) (hρ : 0 < ρ) (t : ℝ) :
    IntervalIntegrable (fun σ => σ * sideW1 g ρ σ t) volume 0 ρ := by
  refine (intervalIntegrable_const (c := 2 * ρ * M)).mono_fun' ?_ ?_
  · rw [uIoc_of_le hρ.le]
    exact (measurable_inner_positive hg hρ t ρ).1
  · rw [uIoc_of_le hρ.le]
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun σ hσ => ?_)
    simp only [Real.norm_eq_abs, sideW1_eq hρ hσ.1 g]
    exact abs_mul_sideW_le hgM hσ.1 hσ.2

/-- Graph node GT-CT-S3a (L.244): the fixed-endpoint part of radial outer differentiation,
with the uniform integrable `σ^(-1/2)` majorant. -/
lemma hasDerivAt_fixedOuter {g : ℝ × ℝ → ℝ} {M R a : ℝ}
    (hg : Continuous g) (hgM : ∀ p, |g p| ≤ M) (hR : 0 < R)
    (ha : 0 ≤ a) (haR : a ≤ R) (t : ℝ) :
    IntervalIntegrable (fun σ => σ * sideWR1 g R σ t) volume 0 a ∧
    HasDerivAt (fun r => ∫ σ in (0 : ℝ)..a, σ * sideW1 g r σ t)
      (∫ σ in (0 : ℝ)..a, σ * sideWR1 g R σ t) R := by
  have hi : IntervalIntegrable (fun σ => σ * sideW1 g R σ t) volume 0 a :=
    (intervalIntegrable_sideW1 hg hgM hR t).mono_set (by
      rw [uIcc_of_le ha, uIcc_of_le hR.le]
      exact Icc_subset_Icc le_rfl haR)
  refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun r σ => σ * sideW1 g r σ t)
    (F' := fun r σ => σ * sideWR1 g r σ t)
    (bound := radialMajorant R M) (s := Ioo (R / 2) (2 * R))
    (Ioo_mem_nhds (by linarith) (by linarith)) ?_ hi ?_ ?_
    (intervalIntegrable_radialMajorant R M 0 a) ?_
  · filter_upwards [Ioi_mem_nhds hR] with r hr
    rw [uIoc_of_le ha]
    exact (measurable_inner_positive hg hr t a).1
  · rw [uIoc_of_le ha]
    exact (measurable_inner_positive hg hR t a).2
  · rw [uIoc_of_le ha]
    exact Eventually.of_forall fun σ hσ r hr => by
      simpa only [Real.norm_eq_abs, sideWR1] using abs_mul_radialFormula_le
        (t := t) hgM hR ⟨hr.1.le, hr.2.le⟩ ⟨hσ.1, by linarith [hσ.2]⟩
  · rw [uIoc_of_le ha]
    exact Eventually.of_forall fun σ hσ r hr =>
      (hasDerivAt_sideW1 hg (by linarith [hr.1]) hσ.1 t).const_mul σ

/-- Graph node GT-CT-S3a (L.239–240): the moving tail contributes no endpoint
term because `W(ρ,ρ,t) = 0`. -/
lemma hasDerivAt_outerTail {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    {R : ℝ} (hR : 0 < R) (t : ℝ) :
    HasDerivAt (fun r => ∫ σ in R / 2..r, σ * sideW1 g r σ t)
      (∫ σ in R / 2..R, σ * sideWR1 g R σ t) R := by
  let c : ℝ → ℝ := fun σ => max (R / 4) σ
  have hc : Continuous c := continuous_const.max continuous_id
  have hcpos : ∀ σ, 0 < c σ := fun σ => lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hcself : ∀ σ, R / 4 ≤ σ → c σ = σ := fun σ hσ => max_eq_right hσ
  let F : ℝ → ℝ → ℝ := fun x σ => c σ * sideW1 g (exp x) (c σ) t
  let F' : ℝ → ℝ → ℝ := fun x σ => exp x * (c σ * sideWR1 g (exp x) (c σ) t)
  have hmap : Continuous (fun p : ℝ × ℝ => (p.1, log (c p.2), t)) :=
    continuous_fst.prodMk (((hc.comp continuous_snd).log (fun p => (hcpos p.2).ne')).prodMk continuous_const)
  have hW : Continuous (fun p : ℝ × ℝ => sideW1 g (exp p.1) (c p.2) t) := by
    simpa only [Function.comp_def, exp_log (hcpos _)] using (continuous_sideW1_exp hg).1.comp hmap
  have hWR : Continuous (fun p : ℝ × ℝ => sideWR1 g (exp p.1) (c p.2) t) := by
    simpa only [Function.comp_def, exp_log (hcpos _)] using (continuous_sideW1_exp hg).2.comp hmap
  have hF : Continuous (Function.uncurry F) := (hc.comp continuous_snd).mul hW
  have hF' : Continuous (Function.uncurry F') :=
    (continuous_exp.comp continuous_fst).mul ((hc.comp continuous_snd).mul hWR)
  have hd : ∀ x σ, HasDerivAt (fun x => F x σ) (F' x σ) x := by
    intro x σ
    exact ((((hasDerivAt_sideW1 hg (exp_pos x) (hcpos σ) t).comp x (hasDerivAt_exp x)).const_mul
      (c σ))).congr_deriv (by dsimp [F']; ring)
  have h := hasDerivAt_movingIntegral hF hF' hd
    (hasDerivAt_const (log R) (R / 2)) (hasDerivAt_exp (log R))
  simp only [F, F', exp_log hR, mul_zero, sub_zero] at h
  have hlog := h.comp R (hasDerivAt_log hR.ne')
  have he : (fun r => ∫ σ in R / 2..r, σ * sideW1 g r σ t) =ᶠ[𝓝 R]
      ((fun x => ∫ σ in R / 2..exp x, c σ * sideW1 g (exp x) (c σ) t) ∘ log) := by
    filter_upwards [Ioi_mem_nhds (show R / 2 < R by linarith)] with r hr
    change R / 2 < r at hr
    have hr0 : 0 < r := by linarith
    simp only [Function.comp_apply, exp_log hr0]
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [uIcc_of_le hr.le] at hσ
    simp only [hcself σ (by linarith [hσ.1])]
  have hcR : c R = R := hcself R (by linarith)
  have hdiag : sideW1 g R R t = 0 := by simp [sideW1]
  have hmain := hlog.congr_of_eventuallyEq he
  convert hmain using 1
  simp only [hcR, hdiag, mul_zero]
  have hInt : (∫ σ in R / 2..R, R * (c σ * sideWR1 g R (c σ) t)) =
      R * (∫ σ in R / 2..R, σ * sideWR1 g R σ t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [uIcc_of_le (by linarith)] at hσ
    simp only [hcself σ (by linarith [hσ.1])]
  rw [hInt]
  field_simp; ring

/-- Graph node GT-CT-S3a (L.239–240): `S` equals its extended-kernel expression
and splits at any positive fixed radius below the output radius. -/
lemma sideS_split {g : ℝ × ℝ → ℝ} {M ρ a t : ℝ}
    (hg : Continuous g) (hgM : ∀ p, |g p| ≤ M) (ha : 0 ≤ a) (haρ : a ≤ ρ) :
    sideS g (ρ, t) = (∫ σ in (0 : ℝ)..a, σ * sideW1 g ρ σ t) +
      ∫ σ in a..ρ, σ * sideW1 g ρ σ t := by
  rcases (ha.trans haρ).eq_or_lt with hρ | hρ
  · have ha0 : a = 0 := by linarith
    subst ρ; subst a; simp [sideS]
  have hi := intervalIntegrable_sideW1 hg hgM hρ t
  have hia : IntervalIntegrable (fun σ => σ * sideW1 g ρ σ t) volume 0 a := hi.mono_set (by
    rw [uIcc_of_le ha, uIcc_of_le hρ.le]
    exact Icc_subset_Icc le_rfl haρ)
  have hib : IntervalIntegrable (fun σ => σ * sideW1 g ρ σ t) volume a ρ := hi.mono_set (by
    rw [uIcc_of_le haρ, uIcc_of_le hρ.le]
    exact Icc_subset_Icc ha le_rfl)
  rw [intervalIntegral.integral_add_adjacent_intervals hia hib]
  apply intervalIntegral.integral_congr
  intro σ hσ
  rw [uIcc_of_le hρ.le] at hσ
  rcases hσ.1.eq_or_lt with hs | hs
  · subst σ; simp
  · simp only [sideW1_eq hρ hs g]

/-- Graph node GT-CT-S3a (L.239–244): the radial derivative of the outer
Duhamel integral exists for continuous bounded data. -/
theorem hasDerivAt_sideS_radial_global {g : ℝ × ℝ → ℝ} {M R : ℝ}
    (hg : Continuous g) (hgM : ∀ p, |g p| ≤ M) (hR : 0 < R) (t : ℝ) :
    HasDerivAt (fun r => sideS g (r, t)) (sideSR g (R, t)) R := by
  have hfixed := hasDerivAt_fixedOuter hg hgM hR (a := R / 2) (by linarith) (by linarith) t
  have htail := hasDerivAt_outerTail hg hR t
  have he : (fun r => sideS g (r, t)) =ᶠ[𝓝 R]
      (fun r => (∫ σ in (0 : ℝ)..R / 2, σ * sideW1 g r σ t) +
        ∫ σ in R / 2..r, σ * sideW1 g r σ t) := by
    filter_upwards [Ioi_mem_nhds (show R / 2 < R by linarith)] with r hr
    exact sideS_split hg hgM (by linarith) hr.le
  have h := (hfixed.2.add htail).congr_of_eventuallyEq he
  have hc : ContinuousOn (fun σ => σ * sideWR1 g R σ t) (Icc (R / 2) R) := by
    intro σ hσ
    have hσ0 : 0 < σ := by linarith [hσ.1]
    exact (continuousAt_id.mul ((continuousAt_sideW1 (t := t) hg hR hσ0).2.comp (f := fun σ : ℝ => (R, σ, t)) (by fun_prop))).continuousWithinAt
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) (by linarith : R / 2 ≤ R)
  have hsum := intervalIntegral.integral_add_adjacent_intervals hfixed.1 hi
  simpa only [Pi.add_def, hsum, sideSR] using h

end CriticalCollapse.SideS2
