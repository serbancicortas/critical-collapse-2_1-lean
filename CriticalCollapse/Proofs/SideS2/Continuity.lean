module

public import CriticalCollapse.Proofs.SideS2.OuterDerivative
public import CriticalCollapse.Proofs.SideS2.TimeRegularity

/-! # Continuity of the first derivative fields in GT-CT-S3a
Source: L.244.
-/

@[expose] public section
namespace CriticalCollapse.SideS2

open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK CriticalCollapse.SideS

/-- Graph node GT-CT-S3a (L.244): logarithmic coordinates give continuous
positive-radial slices and continuous positive-`σ` parameter slices. -/
lemma positive_kernel_slices {K : ℝ × ℝ × ℝ → ℝ}
    (hK : Continuous (fun q : ℝ × ℝ × ℝ => K (exp q.1, exp q.2.1, q.2.2))) :
    (∀ ρ, 0 < ρ → ∀ t, ContinuousOn (fun σ => σ * K (ρ, σ, t)) (Ioi 0)) ∧
    (∀ σ, 0 < σ → Continuous (fun q : ℝ × ℝ => σ * K (exp q.1, σ, q.2))) := by
  constructor
  · intro ρ hρ t
    have hm : ContinuousOn (fun σ : ℝ => (log ρ, log σ, t)) (Ioi 0) :=
      continuousOn_const.prodMk ((continuousOn_id.log (fun σ hσ => hσ.ne')).prodMk continuousOn_const)
    have h := hK.comp_continuousOn hm
    have h' : ContinuousOn (fun σ => K (ρ, σ, t)) (Ioi 0) := by
      apply h.congr
      intro σ hσ
      simp only [Function.comp_apply, exp_log hρ, exp_log hσ]
    exact continuousOn_id.mul h'
  · intro σ hσ
    have h := hK.comp (show Continuous (fun q : ℝ × ℝ => (q.1, log σ, q.2)) by fun_prop)
    simpa only [Function.comp_def, exp_log hσ] using h.const_mul σ

/-- Graph node GT-CT-S3a (L.244): dominated convergence for a positive-`σ`
primitive with a moving positive upper limit. The value at `σ=0` is irrelevant to integration. -/
lemma continuousAt_outerPrimitive {H : (ℝ × ℝ) → ℝ → ℝ} {R M t : ℝ}
    (hR : 0 < R)
    (hσc : ∀ q, ContinuousOn (H q) (Ioi 0))
    (hqc : ∀ σ, 0 < σ → Continuous (fun q => H q σ))
    (hbound : ∀ q, exp q.1 ∈ Icc (R / 2) (2 * R) →
      ∀ σ ∈ Ioc 0 (2 * R), |H q σ| ≤ radialMajorant R M σ)
    (hzero : ∀ q, H q 0 = 0) :
    ContinuousAt (fun q : ℝ × ℝ => ∫ σ in (0 : ℝ)..exp q.1, H q σ) (log R, t) := by
  let F : (ℝ × ℝ) → ℝ → ℝ := fun q => (Ioi 0).indicator (H q)
  let B : ℝ → ℝ := (Ioi 0).indicator (radialMajorant R M)
  have hFm (q : ℝ × ℝ) : AEStronglyMeasurable (F q) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioi).2
      ((hσc q).aestronglyMeasurable measurableSet_Ioi)
  have hBi : IntervalIntegrable B volume (-1) (2 * R) := by
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_radialMajorant R M (-1) (2 * R)).def'.indicator measurableSet_Ioi
  have he : ∀ᶠ q : ℝ × ℝ in 𝓝 (log R, t), exp q.1 ∈ Icc (R / 2) (2 * R) := by
    have h : Tendsto (fun q : ℝ × ℝ => exp q.1) (𝓝 (log R, t)) (𝓝 R) := by
      simpa only [Function.comp_def, exp_log hR] using (continuous_exp.comp continuous_fst).continuousAt.tendsto (x := (log R, t))
    exact (h.eventually (Ioo_mem_nhds (by linarith) (by linarith))).mono fun q hq => ⟨hq.1.le, hq.2.le⟩
  have hb : ∀ᶠ q : ℝ × ℝ in 𝓝 (log R, t),
      ∀ᵐ σ ∂volume.restrict (uIoc (-1) (2 * R)), ‖F q σ‖ ≤ B σ := by
    filter_upwards [he] with q hq
    refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun σ hσ => ?_)
    rw [uIoc_of_le (by linarith)] at hσ
    by_cases hσ0 : 0 < σ
    · simp only [F, B, indicator_of_mem (show σ ∈ Ioi (0 : ℝ) from hσ0), Real.norm_eq_abs]
      exact hbound q hq σ ⟨hσ0, hσ.2⟩
    · simp only [F, B, indicator_of_notMem (show σ ∉ Ioi (0 : ℝ) from hσ0), norm_zero, le_refl]
  have hc : ∀ᵐ σ ∂volume.restrict (uIoc (-1) (2 * R)),
      ContinuousAt (fun q => F q σ) (log R, t) := by
    refine Eventually.of_forall fun σ => ?_
    by_cases hσ : 0 < σ
    · simpa only [F, indicator_of_mem (show σ ∈ Ioi (0 : ℝ) from hσ)] using (hqc σ hσ).continuousAt (x := (log R, t))
    · simpa only [F, indicator_of_notMem (show σ ∉ Ioi (0 : ℝ) from hσ)] using continuousAt_const (x := (log R, t)) (y := (0 : ℝ))
  have hP := intervalIntegral.continuousAt_parametric_primitive_of_dominated B (-1) (2 * R)
    (fun q => (hFm q).restrict) hb hBi hc
    (a₀ := 0) (b₀ := R) (by constructor <;> linarith) (by constructor <;> linarith)
    (by simp)
  have hP' : ContinuousAt (fun p : (ℝ × ℝ) × ℝ => ∫ σ in (0 : ℝ)..p.2, F p.1 σ)
      ((log R, t), exp (log R)) := by simpa only [exp_log hR] using hP
  have h : ContinuousAt (fun q : ℝ × ℝ => ∫ σ in (0 : ℝ)..exp q.1, F q σ) (log R, t) :=
    hP'.comp' (f := fun q : ℝ × ℝ => (q, exp q.1))
      (continuousAt_id.prodMk (show ContinuousAt (fun q : ℝ × ℝ => exp q.1) (log R, t) by fun_prop))
  have heq : (fun q : ℝ × ℝ => ∫ σ in (0 : ℝ)..exp q.1, F q σ) =
      (fun q : ℝ × ℝ => ∫ σ in (0 : ℝ)..exp q.1, H q σ) := by
    funext q
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [uIcc_of_le (exp_pos q.1).le] at hσ
    rcases hσ.1.eq_or_lt with hs | hs
    · subst σ; simp only [F, indicator_of_notMem (show (0 : ℝ) ∉ Ioi 0 by simp), hzero]
    · simp only [F, indicator_of_mem (show σ ∈ Ioi (0 : ℝ) from hs)]
  rwa [heq] at h

/-- Graph node GT-CT-S3a (L.244): the radial outer formula is continuous at positive radius. -/
theorem continuousAt_sideSR_global {g : ℝ × ℝ → ℝ} {M ρ t : ℝ}
    (hg : Continuous g) (hgM : ∀ p, |g p| ≤ M) (hρ : 0 < ρ) :
    ContinuousAt (sideSR g) (ρ, t) := by
  have hK := positive_kernel_slices (K := fun q => sideWR1 g q.1 q.2.1 q.2.2)
    (continuous_sideW1_exp hg).2
  have hc := continuousAt_outerPrimitive (R := ρ) (M := M) (t := t)
    (H := fun q σ => σ * sideWR1 g (exp q.1) σ q.2) hρ
    (fun q => hK.1 _ (exp_pos _) _) hK.2
    (fun q hq σ hσ => by
      simpa only [sideWR1] using abs_mul_radialFormula_le (t := q.2) hgM hρ hq hσ)
    (fun q => by simp)
  have hm : ContinuousAt (fun q : ℝ × ℝ => (log q.1, q.2)) (ρ, t) :=
    (continuousAt_fst.log hρ.ne').prodMk continuousAt_snd
  have h := hc.comp' (f := fun q : ℝ × ℝ => (log q.1, q.2)) hm
  apply h.congr_of_eventuallyEq
  filter_upwards [(show ContinuousAt (fun q : ℝ × ℝ => q.1) (ρ, t) by fun_prop).eventually
    (Ioi_mem_nhds hρ)] with q hq
  simp only [sideSR, exp_log hq]

/-- Graph node GT-CT-S3a (L.244): the time outer formula is continuous at positive radius. -/
theorem continuousAt_sideST_global {g : ℝ × ℝ → ℝ} {M ρ t : ℝ}
    (hg : Continuous g) (hgM : ∀ p, |g p| ≤ M) (hρ : 0 < ρ) :
    ContinuousAt (sideST g) (ρ, t) := by
  have hK := positive_kernel_slices (K := fun q => sideWT1 g q.1 q.2.1 q.2.2)
    (continuous_sideWT1_exp hg)
  have hc := continuousAt_outerPrimitive (R := ρ) (M := M) (t := t)
    (H := fun q σ => σ * sideWT1 g (exp q.1) σ q.2) hρ
    (fun q => hK.1 _ (exp_pos _) _) hK.2
    (fun q hq σ hσ => abs_mul_sideWT1_le hgM hρ hq hσ)
    (fun q => by simp)
  have hm : ContinuousAt (fun q : ℝ × ℝ => (log q.1, q.2)) (ρ, t) :=
    (continuousAt_fst.log hρ.ne').prodMk continuousAt_snd
  have h := hc.comp' (f := fun q : ℝ × ℝ => (log q.1, q.2)) hm
  apply h.congr_of_eventuallyEq
  filter_upwards [(show ContinuousAt (fun q : ℝ × ℝ => q.1) (ρ, t) by fun_prop).eventually
    (Ioi_mem_nhds hρ)] with q hq
  simp only [sideST, exp_log hq]
  apply intervalIntegral.integral_congr
  intro σ hσ
  rw [uIcc_of_le hq.le] at hσ
  rcases hσ.1.eq_or_lt with hs | hs
  · subst σ; simp
  · simp only [sideWT1_eq hs hσ.2 g]

end CriticalCollapse.SideS2
