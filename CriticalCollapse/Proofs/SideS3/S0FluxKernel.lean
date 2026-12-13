module

public import CriticalCollapse.Proofs.SideS3.S0InnerEquation
public import CriticalCollapse.Proofs.SideS3.WeightedS

/-! # A continuous triangular flux kernel for GT-CT-S0
Source: L.259–277.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK
  CriticalCollapse.SideS CriticalCollapse.SideS2

/-- Graph node GT-CT-S0 (L.265–267): multiplying the time kernel formula by both
radial variables removes its corner singularity on the closed integration triangle. -/
lemma continuousOn_fluxKernel_global {g : ℝ × ℝ → ℝ} {M R t : ℝ}
    (hg : Continuous g) (hM : ∀ q, |g q| ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ => p.2*p.1*sideWT g p.2 p.1 t)
      {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ R} := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (0,0))
  have hb : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ p.2 → p.2 ≤ R →
      |p.2*p.1*sideWT g p.2 p.1 t| ≤ 2*sqrt (R*p.1)*M := by
    intro p hs hsr hrR
    rcases hs.eq_or_lt with hs0 | hs0
    · rcases p with ⟨σ,r⟩
      change 0 = σ at hs0
      subst σ
      simp
    have hr : 0 < p.2 := lt_of_lt_of_le hs0 hsr
    have ht := abs_mul_sideWT_le hg hM hs0 hsr (t := t)
    have he : p.2*sqrt (p.1/p.2) = sqrt (p.2*p.1) := by
      apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).mp
      rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
      field_simp
    calc
      _ = p.2*|p.1*sideWT g p.2 p.1 t| := by rw [mul_assoc,abs_mul,abs_of_pos hr]
      _ ≤ p.2*(2*sqrt (p.1/p.2)*M) := mul_le_mul_of_nonneg_left ht hr.le
      _ = 2*sqrt (p.2*p.1)*M := by rw [show p.2*(2*sqrt (p.1/p.2)*M)=2*(p.2*sqrt (p.1/p.2))*M by ring,he]
      _ ≤ _ := by gcongr
  intro p hp
  rcases hp.1.eq_or_lt with hs0 | hs0
  · have hz : p.2*p.1*sideWT g p.2 p.1 t = 0 := by rw [← hs0]; ring
    change Tendsto (fun q : ℝ × ℝ => q.2*q.1*sideWT g q.2 q.1 t) _
      (𝓝 (p.2*p.1*sideWT g p.2 p.1 t))
    rw [hz]
    apply squeeze_zero_norm'
    · filter_upwards [self_mem_nhdsWithin] with q hq
      simpa only [Real.norm_eq_abs] using hb q hq.1 hq.2.1 hq.2.2
    · have hc : ContinuousAt (fun q : ℝ × ℝ => 2*sqrt (R*q.1)*M) p := by fun_prop
      simpa only [← hs0,mul_zero,sqrt_zero,zero_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · have hr : 0 < p.2 := lt_of_lt_of_le hs0 hp.2.1
    have hmap : ContinuousAt (fun q : ℝ × ℝ => (log q.2,log q.1,t)) p :=
      (continuousAt_snd.log hr.ne').prodMk ((continuousAt_fst.log hs0.ne').prodMk continuousAt_const)
    have hc := (continuous_sideWT1_exp hg).continuousAt.comp hmap
    have hc' : ContinuousAt (fun q : ℝ × ℝ => sideWT1 g q.2 q.1 t) p := by
      apply hc.congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hs0),
        continuousAt_snd.eventually (Ioi_mem_nhds hr)] with q hqσ hqr
      simp only [Function.comp_apply,exp_log hqσ,exp_log hqr]
    have hf : ContinuousWithinAt (fun q : ℝ × ℝ => q.2*q.1*sideWT1 g q.2 q.1 t)
        {q | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ R} p :=
      ((continuousAt_snd.mul continuousAt_fst).mul hc').continuousWithinAt
    apply hf.congr
    · intro q hq
      rcases hq.1.eq_or_lt with hq0 | hq0
      · rw [← hq0]; ring
      · rw [sideWT1_eq hq0 hq.2.1 g]
    · rw [sideWT1_eq hs0 hp.2.1 g]

/-- Graph node GT-CT-S0 (L.265–267): the same triangular flux kernel is continuous
for data continuous only on the original closed triangle. -/
lemma continuousOn_fluxKernel_triangle {t₀ δ ρ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (sideTriangle t₀ δ)) (hp : (ρ,t) ∈ sideTriangle t₀ δ) :
    ContinuousOn (fun p : ℝ × ℝ => p.2*p.1*sideWT g p.2 p.1 t)
      {p | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ ρ} := by
  have hδ : 0 ≤ δ := by linarith [hp.1,hp.2.1]
  let K : ℝ × ℝ → ℝ := fun q => g (sideProject t₀ δ q)
  have hK : Continuous K := hg.comp_continuous (continuous_sideProject t₀ δ)
    (fun q => sideProject_mem hδ q)
  have hKM : ∀ q, |K q| ≤ sideC0Norm t₀ δ g := fun q => abs_le_sideC0Norm hg (sideProject_mem hδ q)
  have he : EqOn K g (sideTriangle t₀ δ) := fun q hq => by simp only [K,sideProject_eq_self hq]
  apply (continuousOn_fluxKernel_global (R := ρ) (t := t) hK hKM).congr
  intro q hq
  have hr : (q.2,t) ∈ sideTriangle t₀ δ := ⟨hq.1.trans hq.2.1,hq.2.2.trans hp.2.1,
    by linarith [hp.2.2.1,hq.2.2],by linarith [hp.2.2.2,hq.2.2]⟩
  simp only [sideWT_congr he hr ⟨hq.1,hq.2.1⟩]

/-- Graph node GT-CT-S0 (L.259–262, L.275): integrating the actual inner
homogeneous equation gives the radial flux identity, including its diagonal forcing term. -/
theorem gtCtS0_innerFlux {t₀ δ ρ σ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) (hσ : 0 < σ) (hσρ : σ ≤ ρ)
    (htlo : t₀+ρ < t) (hthi : t < t₀+δ-ρ) :
    ρ*sideWR g ρ σ t = g (σ,t)+
      ∫ r in σ..ρ, r*sideWT (partialV (sideTriangle t₀ δ) g) r σ t := by
  have hδ : 0 < δ := by linarith
  have hp : (ρ,t) ∈ sideTriangle t₀ δ := ⟨hσ.le.trans hσρ,by linarith,htlo.le,hthi.le⟩
  have hgt : ContinuousOn (partialV (sideTriangle t₀ δ) g) (sideTriangle t₀ δ) :=
    (hg.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const
  have hcF := continuousOn_fluxKernel_triangle hgt hp
  have hc : ContinuousOn (fun r => r*sideWT (partialV (sideTriangle t₀ δ) g) r σ t) (Icc σ ρ) := by
    have hc' := hcF.comp (by fun_prop : ContinuousOn (fun r : ℝ => (σ,r)) (Icc σ ρ))
      (fun r hr => ⟨hσ.le,hr.1,hr.2⟩)
    convert hc'.div_const σ using 1
    ext r
    dsimp only [Function.comp_apply]
    field_simp [hσ.ne']
  have hd : ∀ r ∈ Icc σ ρ, HasDerivAt (fun r => r*sideWR g r σ t)
      (r*sideWT (partialV (sideTriangle t₀ δ) g) r σ t) r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hσ hr.1
    have h := (hasDerivAt_id r).mul (gtCtS0_innerHomogeneous (t := t) hg hσ hr.1 (by linarith [hr.2]) (by linarith [hr.2]))
    convert h using 1
    · rfl
    · dsimp only [id_eq]
      field_simp [hr0.ne']
      ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hd r (by rwa [uIcc_of_le hσρ] at hr))
    (hc.intervalIntegrable_of_Icc (μ := volume) hσρ)
  rw [gtCtS0_innerRadialDiagonal g hσ t] at hi
  have he : σ*(g (σ,t)/σ) = g (σ,t) := by field_simp
  rw [he] at hi
  linarith

end CriticalCollapse.SideS3
