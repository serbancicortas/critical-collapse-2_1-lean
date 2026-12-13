module

public import CriticalCollapse.Proofs.SideS3.S0FluxKernel

/-! # The integrated outer EPD identity for GT-CT-S0
Source: L.269–277.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK
  CriticalCollapse.SideS CriticalCollapse.SideS2 CriticalCollapse.Loc4b

/-- Graph node GT-CT-S0 (L.276): the explicit first time formula is continuous
on the source triangle, including its centre, for merely continuous data. -/
lemma continuousOn_sideST_triangle {t₀ δ : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (sideTriangle t₀ δ)) (hδ : 0 ≤ δ) :
    ContinuousOn (sideST g) (sideTriangle t₀ δ) := by
  let K : ℝ × ℝ → ℝ := fun q => g (sideProject t₀ δ q)
  have hK : Continuous K := hg.comp_continuous (continuous_sideProject t₀ δ)
    (fun q => sideProject_mem hδ q)
  have hKM : ∀ q, |K q| ≤ sideC0Norm t₀ δ g := fun q => abs_le_sideC0Norm hg (sideProject_mem hδ q)
  have he : EqOn K g (sideTriangle t₀ δ) := fun q hq => by simp only [K,sideProject_eq_self hq]
  have hc : ContinuousOn (sideST K) (sideTriangle t₀ δ) := by
    apply continuousOn_of_radial_bound (C := (4/3)*sideC0Norm t₀ δ g)
      (fun p hp => continuousAt_sideST_global hK hKM hp) (fun t => by simp [sideST])
    intro p hp
    convert abs_sideST_le_global hK hKM hp.1 using 1
    ring
  exact hc.congr (fun q hq => (sideST_congr he hq).symm)

/-- Graph node GT-CT-S0 (L.269–275): the radial flux of S is the primitive
of the forcing plus its second time derivative. This includes the forcing contribution
from W's diagonal and is proved by the homogeneous inner equation and triangular Fubini. -/
theorem gtCtS0_outerFlux {t₀ δ ρ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) (hρ : 0 < ρ)
    (htlo : t₀+ρ < t) (hthi : t < t₀+δ-ρ) :
    ρ*sideSR g (ρ,t) = (∫ σ in (0:ℝ)..ρ, σ*g (σ,t))+
      ∫ r in (0:ℝ)..ρ, r*sideST (partialV (sideTriangle t₀ δ) g) (r,t) := by
  let Δ := sideTriangle t₀ δ
  let gt := partialV Δ g
  have hδ : 0 < δ := by linarith
  have hp : (ρ,t) ∈ Δ := ⟨hρ.le,by linarith,htlo.le,hthi.le⟩
  have hgt : ContinuousOn gt Δ :=
    (hg.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const
  let F : ℝ → ℝ → ℝ := fun σ r => r*σ*sideWT gt r σ t
  let I : ℝ → ℝ := fun σ => ∫ r in σ..ρ, F σ r
  have hF : ContinuousOn (Function.uncurry F) {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ ρ} :=
    continuousOn_fluxKernel_triangle hgt hp
  have hswap := triangle_swap hρ.le hF
  have hpoint : ∀ σ ∈ Icc 0 ρ, I σ = ρ*(σ*sideWR1 g ρ σ t)-σ*g (σ,t) := by
    intro σ hσ
    rcases hσ.1.eq_or_lt with hs0 | hs0
    · subst σ
      simp [I,F]
    have hf := gtCtS0_innerFlux hg hs0 hσ.2 htlo hthi
    have he : (fun r => F σ r) = (fun r => σ*(r*sideWT gt r σ t)) := by funext r; dsimp [F]; ring
    dsimp [I]
    rw [he,intervalIntegral.integral_const_mul,sideWR1_eq hs0 hσ.2 g]
    dsimp only [gt,Δ]
    linear_combination -σ*hf
  let K : ℝ × ℝ → ℝ := fun q => g (sideProject t₀ δ q)
  have hK : Continuous K := hg.continuousOn.comp_continuous (continuous_sideProject t₀ δ)
    (fun q => sideProject_mem hδ.le q)
  have hKM : ∀ q, |K q| ≤ sideC0Norm t₀ δ g := fun q => abs_le_sideC0Norm hg.continuousOn (sideProject_mem hδ.le q)
  have he : EqOn K g Δ := fun q hq => by simp only [K,sideProject_eq_self hq]
  have hiWR : IntervalIntegrable (fun σ => σ*sideWR1 g ρ σ t) volume 0 ρ := by
    apply (hasDerivAt_fixedOuter hK hKM hρ hρ.le le_rfl t).1.congr
    intro σ hσ
    rw [uIoc_of_le hρ.le] at hσ
    simp only [sideWR1_congr he hp ⟨hσ.1.le,hσ.2⟩]
  have hcG : ContinuousOn (fun σ => σ*g (σ,t)) (Icc 0 ρ) :=
    continuousOn_id.mul (hg.continuousOn.comp (by fun_prop)
      (fun σ hσ => ⟨hσ.1,hσ.2.trans hp.2.1,by linarith [hp.2.2.1,hσ.2],by linarith [hp.2.2.2,hσ.2]⟩))
  have hiG := hcG.intervalIntegrable_of_Icc (μ := volume) hρ.le
  have hiI : IntervalIntegrable I volume 0 ρ := by
    apply ((hiWR.const_mul ρ).sub hiG).congr
    intro σ hσ
    rw [uIoc_of_le hρ.le] at hσ
    exact (hpoint σ ⟨hσ.1.le,hσ.2⟩).symm
  have heInt : ρ*sideSR g (ρ,t) = (∫ σ in (0:ℝ)..ρ, σ*g (σ,t))+∫ σ in (0:ℝ)..ρ, I σ := by
    rw [← intervalIntegral.integral_add hiG hiI]
    change ρ*(∫ σ in (0:ℝ)..ρ,σ*sideWR1 g ρ σ t) = _
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro σ hσ
    rw [uIcc_of_le hρ.le] at hσ
    have hh := hpoint σ hσ
    linarith
  rw [heInt]
  congr 1
  change (∫ σ in (0:ℝ)..ρ, ∫ r in σ..ρ,F σ r) = _
  rw [hswap]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only [F,gt,Δ,sideST]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro σ _
  ring

end CriticalCollapse.SideS3
