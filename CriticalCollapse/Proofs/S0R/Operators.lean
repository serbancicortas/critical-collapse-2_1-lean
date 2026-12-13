module

public import CriticalCollapse.Proofs.S0R.Core

/-! # Approximation and linearity of the sideways solution operator
Source: L.193–198, 220, 284, 296.
-/

@[expose] public section
namespace CriticalCollapse.S0R
open Real Set MeasureTheory Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2
  CriticalCollapse.SideS3 CriticalCollapse.Loc4 CriticalCollapse.Loc4b

/-- Graph node GT-CT-S0R (L.284): continuous data on the closed triangle
have C¹ approximants with any prescribed positive uniform error. -/
theorem smooth_source_approx {t₀ δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 < ε)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (sideTriangle t₀ δ)) :
    ∃ h : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 h (sideTriangle t₀ δ) ∧
      ∀ p ∈ sideTriangle t₀ δ, |h p-g p| ≤ ε := by
  have hmax {f k : ℝ × ℝ → ℝ} (hf : UniformContinuous f) (hk : UniformContinuous k) :
      UniformContinuous (fun p => max (f p) (k p)) :=
    lipschitzWith_max.uniformContinuous.comp (hf.prodMk hk)
  have hmin {f k : ℝ × ℝ → ℝ} (hf : UniformContinuous f) (hk : UniformContinuous k) :
      UniformContinuous (fun p => min (f p) (k p)) :=
    lipschitzWith_min.uniformContinuous.comp (hf.prodMk hk)
  have hr : UniformContinuous (fun p : ℝ × ℝ => max 0 (min p.1 (δ/2))) :=
    hmax uniformContinuous_const (hmin uniformContinuous_fst uniformContinuous_const)
  have hproj : UniformContinuous (sideProject t₀ δ) :=
    hr.prodMk (hmax (uniformContinuous_const.add hr)
      (hmin uniformContinuous_snd (uniformContinuous_const.sub hr)))
  let G : ℝ × ℝ → ℝ := fun p => g (sideProject t₀ δ p)
  have hG : UniformContinuous G := uniformContinuousOn_univ.mp
    (((isCompact_sideTriangle t₀ δ).uniformContinuousOn_of_continuous hg).comp
      hproj.uniformContinuousOn (fun p _ => sideProject_mem hδ p))
  obtain ⟨h,hh,he⟩ := hG.exists_contDiff_dist_le hε
  refine ⟨h,(hh.of_le (by simp)).contDiffOn,fun p hp => ?_⟩
  have h := (he p).le
  simpa only [Real.dist_eq,G,sideProject_eq_self hp] using h

/-- Graph node GT-CT-S0R (L.296): the extended inner kernel integral is
linear in continuous sources. -/
theorem sideW1_sub (f g : ℝ × ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (ρ σ t : ℝ) :
    sideW1 (fun p => f p-g p) ρ σ t = sideW1 f ρ σ t-sideW1 g ρ σ t := by
  have hK : Continuous (fun s => sideK1 ρ σ s) := by
    unfold sideK1 sideZ
    exact continuous_const.mul (continuous_sideP1Ext.1.comp (by fun_prop))
  have hf' : Continuous (fun s : ℝ => sideK1 ρ σ s*f (σ,t-s)) :=
    hK.mul (hf.comp (by fun_prop))
  have hg' : Continuous (fun s : ℝ => sideK1 ρ σ s*g (σ,t-s)) :=
    hK.mul (hg.comp (by fun_prop))
  simp only [sideW1,mul_sub]
  exact intervalIntegral.integral_sub (hf'.intervalIntegrable _ _) (hg'.intervalIntegrable _ _)

/-- Graph node GT-CT-S0R (L.296): `S` respects subtraction of bounded,
globally continuous sources at nonnegative radius. -/
theorem sideS_sub_global {f g : ℝ × ℝ → ℝ} {Mf Mg ρ t : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfM : ∀ p, |f p| ≤ Mf)
    (hgM : ∀ p, |g p| ≤ Mg) (hρ : 0 ≤ ρ) :
    sideS (fun p => f p-g p) (ρ,t) = sideS f (ρ,t)-sideS g (ρ,t) := by
  rcases hρ.eq_or_lt with he | hρ
  · subst ρ
    simp [sideS]
  have hfgM : ∀ p, |f p-g p| ≤ Mf+Mg := fun p =>
    (abs_sub _ _).trans (add_le_add (hfM p) (hgM p))
  have hefg := sideS_split (hf.sub hg) hfgM (a := 0) (t := t) le_rfl hρ.le
  have hef := sideS_split hf hfM (a := 0) (t := t) le_rfl hρ.le
  have heg := sideS_split hg hgM (a := 0) (t := t) le_rfl hρ.le
  simp only [intervalIntegral.integral_same,zero_add] at hefg hef heg
  change sideS (fun p => f p-g p) (ρ,t) = _ at hefg
  rw [hefg,hef,heg,← intervalIntegral.integral_sub
    (intervalIntegrable_sideW1 hf hfM hρ t) (intervalIntegrable_sideW1 hg hgM hρ t)]
  apply intervalIntegral.integral_congr
  intro σ _
  change σ*sideW1 (fun p => f p-g p) ρ σ t = _
  rw [sideW1_sub f g hf hg,mul_sub]

/-- Graph node GT-CT-S0R (L.296): `S` respects subtraction of sources
that are only continuous on the closed triangle. -/
theorem sideS_sub {t₀ δ : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (sideTriangle t₀ δ))
    (hg : ContinuousOn g (sideTriangle t₀ δ)) :
    EqOn (sideS (fun p => f p-g p)) (fun p => sideS f p-sideS g p) (sideTriangle t₀ δ) := by
  intro p hp
  have hδ : 0 ≤ δ := by linarith [hp.1,hp.2.1]
  let F : ℝ × ℝ → ℝ := fun q => f (sideProject t₀ δ q)
  let G : ℝ × ℝ → ℝ := fun q => g (sideProject t₀ δ q)
  have hF : Continuous F := hf.comp_continuous (continuous_sideProject t₀ δ)
    (fun q => sideProject_mem hδ q)
  have hG : Continuous G := hg.comp_continuous (continuous_sideProject t₀ δ)
    (fun q => sideProject_mem hδ q)
  have hFe : EqOn F f (sideTriangle t₀ δ) := fun q hq => by simp only [F,sideProject_eq_self hq]
  have hGe : EqOn G g (sideTriangle t₀ δ) := fun q hq => by simp only [G,sideProject_eq_self hq]
  have h := sideS_sub_global hF hG
    (fun q => abs_le_sideC0Norm hf (sideProject_mem hδ q))
    (fun q => abs_le_sideC0Norm hg (sideProject_mem hδ q)) (ρ := p.1) (t := p.2) hp.1
  rw [sideS_congr (fun q hq => congrArg₂ (·-·) (hFe hq) (hGe hq)) hp,
    sideS_congr hFe hp,sideS_congr hGe hp] at h
  exact h

/-- Graph node GT-CT-S0R (L.296): the landed S1 bound gives continuity
of `S` with respect to uniform source approximation on the triangle. -/
theorem sideS_sub_bound {t₀ δ ε : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (sideTriangle t₀ δ))
    (hg : ContinuousOn g (sideTriangle t₀ δ))
    (he : ∀ q ∈ sideTriangle t₀ δ, |f q-g q| ≤ ε)
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    |sideS f p-sideS g p| ≤ (4/15)*p.1^2*ε := by
  have hs := sideS_sub hf hg hp
  dsimp only at hs
  rw [← hs]
  exact abs_sideS_le_triangle (hf.sub hg) he p hp

end CriticalCollapse.S0R
