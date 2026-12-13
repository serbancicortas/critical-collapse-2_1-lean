module

public import CriticalCollapse.Proofs.SideS2.DerivativeBounds
public import CriticalCollapse.Proofs.Calc.OneSide

/-!
# Outer integration for GT-CT-S3a

Source: L.238–244.
All extensions below agree with the original operator on its integration triangle.
-/

@[expose] public section

namespace CriticalCollapse.SideS2

open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK CriticalCollapse.SideS

/-- The radial inner formula with the C¹ kernel extension (source L.240).
It also makes sense when the inner interval is reversed. -/
noncomputable def sideWR1 (g : ℝ × ℝ → ℝ) (ρ σ t : ℝ) : ℝ :=
  sideKappa ρ σ * (g (σ, t - (ρ - σ)) + g (σ, t + (ρ - σ))) +
    ∫ s in -(ρ - σ)..(ρ - σ), sideK1R ρ σ s * g (σ, t - s)

/-- Graph node GT-CT-S3a (L.240): the extended radial formula agrees with the original one. -/
lemma sideWR1_eq {ρ σ t : ℝ} (hσ : 0 < σ) (hσρ : σ ≤ ρ) (g : ℝ × ℝ → ℝ) :
    sideWR1 g ρ σ t = sideWR g ρ σ t := by
  unfold sideWR1 sideWR
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (by linarith)] at hs
  simp only [(sideK1_eq hσ hσρ (abs_le.2 hs)).2]

/-- Graph node GT-CT-S3a (L.240): the extended radial inner formula is an actual derivative. -/
lemma hasDerivAt_sideW1 {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    {ρ σ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (t : ℝ) :
    HasDerivAt (fun r => sideW1 g r σ t) (sideWR1 g ρ σ t) ρ :=
  hasDerivAt_sideW1_radial hg hρ hσ t

/-- Graph node GT-CT-S3a (L.244): variable-endpoint integration preserves
joint continuity when the extended integrand is jointly continuous. -/
lemma continuous_integral_endpoints {X : Type*} [TopologicalSpace X]
    {F : X → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => ∫ s in a x..b x, F x s) := by
  have hA := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hF ha
  have hB := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hF hb
  have he : (fun x => (∫ s in (0 : ℝ)..b x, F x s) - ∫ s in (0 : ℝ)..a x, F x s) =
      (fun x => ∫ s in a x..b x, F x s) := by
    funext x
    have hc : Continuous (F x) := hF.comp (continuous_const.prodMk continuous_id)
    exact intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  simpa only [Pi.sub_def, he] using hB.sub hA

/-- Graph node GT-CT-S3a (L.244): continuity of the kernel extensions
in logarithmic radial coordinates, including the radial derivative. -/
lemma continuous_sideK1_exp_exp :
    Continuous (fun p : (ℝ × ℝ) × ℝ => sideK1 (exp p.1.1) (exp p.1.2) p.2) ∧
    Continuous (fun p : (ℝ × ℝ) × ℝ => sideK1R (exp p.1.1) (exp p.1.2) p.2) := by
  have hr : Continuous (fun p : (ℝ × ℝ) × ℝ => exp p.1.1) := by fun_prop
  have hs : Continuous (fun p : (ℝ × ℝ) × ℝ => exp p.1.2) := by fun_prop
  have hz : Continuous (fun p : (ℝ × ℝ) × ℝ => sideZ (exp p.1.1) (exp p.1.2) p.2) := by
    unfold sideZ
    exact ((hr.pow 2).add (hs.pow 2) |>.sub (continuous_snd.pow 2)).div
      ((continuous_const.mul hr).mul hs) (fun p => by positivity)
  have hκ : Continuous (fun p : (ℝ × ℝ) × ℝ => sideKappa (exp p.1.1) (exp p.1.2)) := by
    unfold sideKappa
    exact continuous_const.mul ((hr.mul hs).rpow_const (fun p => Or.inl (by
      change exp p.1.1 * exp p.1.2 ≠ 0
      positivity)))
  have hK : Continuous (fun p : (ℝ × ℝ) × ℝ => sideK1 (exp p.1.1) (exp p.1.2) p.2) :=
    hκ.mul (continuous_sideP1Ext.1.comp hz)
  refine ⟨hK, ?_⟩
  unfold sideK1R
  refine (hK.neg.div (show Continuous (fun p : (ℝ × ℝ) × ℝ => 2 * exp p.1.1) by fun_prop)
    (fun p => by positivity)).add ?_
  apply (hκ.mul (continuous_sideP1Ext.2.comp hz)).mul
  unfold sZr
  exact ((hr.pow 2).sub (hs.pow 2) |>.add (continuous_snd.pow 2)).div
    ((continuous_const.mul (hr.pow 2)).mul hs) (fun p => by positivity)

/-- Graph node GT-CT-S3a (L.244): both inner integrals are jointly continuous
in the two positive radii and time. -/
lemma continuous_sideW1_exp {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun q : ℝ × ℝ × ℝ => sideW1 g (exp q.1) (exp q.2.1) q.2.2) ∧
    Continuous (fun q : ℝ × ℝ × ℝ => sideWR1 g (exp q.1) (exp q.2.1) q.2.2) := by
  have harg : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ => ((p.1.1, p.1.2.1), p.2)) := by fun_prop
  have hg' : Continuous (fun p : (ℝ × ℝ × ℝ) × ℝ => g (exp p.1.2.1, p.1.2.2 - p.2)) :=
    hg.comp (by fun_prop)
  have ha : Continuous (fun q : ℝ × ℝ × ℝ => -(exp q.1 - exp q.2.1)) := by fun_prop
  have hb : Continuous (fun q : ℝ × ℝ × ℝ => exp q.1 - exp q.2.1) := by fun_prop
  have hI := continuous_integral_endpoints
    (F := fun q s => sideK1 (exp q.1) (exp q.2.1) s * g (exp q.2.1, q.2.2 - s))
    ((continuous_sideK1_exp_exp.1.comp harg).mul hg') ha hb
  have hIR := continuous_integral_endpoints
    (F := fun q s => sideK1R (exp q.1) (exp q.2.1) s * g (exp q.2.1, q.2.2 - s))
    ((continuous_sideK1_exp_exp.2.comp harg).mul hg') ha hb
  refine ⟨hI, ?_⟩
  have hκ : Continuous (fun q : ℝ × ℝ × ℝ => sideKappa (exp q.1) (exp q.2.1)) := by
    unfold sideKappa
    refine continuous_const.mul ((show Continuous (fun q : ℝ × ℝ × ℝ => exp q.1 * exp q.2.1) by fun_prop).rpow_const ?_)
    intro q
    exact Or.inl (by positivity)
  have he : Continuous (fun q : ℝ × ℝ × ℝ => sideKappa (exp q.1) (exp q.2.1) *
      (g (exp q.2.1, q.2.2 - (exp q.1 - exp q.2.1)) + g (exp q.2.1, q.2.2 + (exp q.1 - exp q.2.1)))) := by
    exact hκ.mul ((hg.comp (by fun_prop)).add (hg.comp (by fun_prop)))
  exact he.add hIR

/-- Graph node GT-CT-S3a (L.244): ordinary joint continuity of the inner integrals
at all positive radii, including the moving diagonal `ρ = σ`. -/
lemma continuousAt_sideW1 {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    {ρ σ t : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ => sideW1 g q.1 q.2.1 q.2.2) (ρ, σ, t) ∧
    ContinuousAt (fun q : ℝ × ℝ × ℝ => sideWR1 g q.1 q.2.1 q.2.2) (ρ, σ, t) := by
  have hr : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.1) (ρ, σ, t) := by fun_prop
  have hs : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.1) (ρ, σ, t) := by fun_prop
  have ht : ContinuousAt (fun q : ℝ × ℝ × ℝ => q.2.2) (ρ, σ, t) := by fun_prop
  have hl := (hr.log hρ.ne').prodMk ((hs.log hσ.ne').prodMk ht)
  have he : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 (ρ, σ, t), 0 < q.1 ∧ 0 < q.2.1 :=
    (hr.eventually (Ioi_mem_nhds hρ)).and (hs.eventually (Ioi_mem_nhds hσ))
  have h₁ := (continuous_sideW1_exp hg).1.continuousAt.comp hl
  have h₂ := (continuous_sideW1_exp hg).2.continuousAt.comp hl
  constructor
  · exact h₁.congr_of_eventuallyEq (he.mono fun q hq => by simp only [Function.comp_apply, exp_log hq.1, exp_log hq.2])
  · exact h₂.congr_of_eventuallyEq (he.mono fun q hq => by simp only [Function.comp_apply, exp_log hq.1, exp_log hq.2])

end CriticalCollapse.SideS2
