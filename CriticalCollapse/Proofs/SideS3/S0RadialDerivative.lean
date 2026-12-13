module

public import CriticalCollapse.Proofs.SideS3.S0RadialTrace

/-! # The actual second radial derivative away from Γ in GT-CT-S0
Source: L.274–277.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2 CriticalCollapse.Loc4b

/-- Graph node GT-CT-S0 (L.275): differentiation of a radial weighted average
requires only continuity of the averaged function. -/
lemma hasDerivAt_radialAverage_global {H : ℝ × ℝ → ℝ} (hH : Continuous H)
    {ρ t : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun r => r*avgI 1 H (r,t)) (H (ρ,t)-avgI 1 H (ρ,t)) ρ := by
  let P : ℝ → ℝ := fun r => ∫ x in (0:ℝ)..r, x*H (x,t)
  have hc : Continuous (fun x : ℝ => x*H (x,t)) := by fun_prop
  have hd : HasDerivAt P (ρ*H (ρ,t)) ρ := (hc.integral_hasStrictDerivAt 0 ρ).hasDerivAt
  have he (r : ℝ) : P r = r^2*avgI 1 H (r,t) := by
    have hs := scale_int (fun x => x*H (x,t)) r
    have hfun : (fun s => (s*r)*H (s*r,t)) = (fun s => r*(s*H (s*r,t))) := by funext s; ring
    rw [hfun,intervalIntegral.integral_const_mul] at hs
    dsimp only [P,avgI,scaleRho]
    simp only [pow_one]
    rw [← hs]
    ring
  have h := hd.div (hasDerivAt_id ρ) hρ.ne'
  have hevent : (fun r => r*avgI 1 H (r,t)) =ᶠ[𝓝 ρ] (fun r => P r/r) := by
    filter_upwards [Ioi_mem_nhds hρ] with r hr
    rw [he r]
    field_simp
  have h' := h.congr_of_eventuallyEq hevent
  convert h' using 1
  rw [he ρ]
  dsimp only [id_eq]
  field_simp

/-- Graph node GT-CT-S0 (L.277): the proposed second radial derivative, expressed
using only continuous functions on the closed source triangle. -/
noncomputable def s0RadialSecond (t₀ δ : ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  g p+sideST (partialV (sideTriangle t₀ δ) g) p-s0RadialTrace t₀ δ g p

/-- Graph node GT-CT-S0 (L.277): the second radial candidate is continuous up to Γ. -/
lemma continuousOn_s0RadialSecond {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) :
    ContinuousOn (s0RadialSecond t₀ δ g) (sideTriangle t₀ δ) := by
  have hgt : ContinuousOn (partialV (sideTriangle t₀ δ) g) (sideTriangle t₀ δ) :=
    (hg.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const
  exact (hg.continuousOn.add (continuousOn_sideST_triangle hgt hδ.le)).sub (continuousOn_s0RadialTrace hδ hg)

/-- Graph node GT-CT-S0 (L.274–277): the actual radial-slice derivative of the
frozen first radial partial exists in the time interior and equals the continuous candidate. -/
theorem gtCtS0_radialSecond_slice {t₀ δ ρ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) (hρ : 0 < ρ)
    (htlo : t₀+ρ < t) (hthi : t < t₀+δ-ρ) :
    HasDerivAt (fun r => partialU (sideTriangle t₀ δ) (sideS g) (r,t))
      (s0RadialSecond t₀ δ g (ρ,t)) ρ := by
  have hδ : 0 < δ := by linarith
  let Δ := sideTriangle t₀ δ
  let H : ℝ × ℝ → ℝ := fun p => g p+sideST (partialV Δ g) p
  have hgt : ContinuousOn (partialV Δ g) Δ :=
    (hg.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const
  have hH : ContinuousOn H Δ := hg.continuousOn.add (continuousOn_sideST_triangle hgt hδ.le)
  let K : ℝ × ℝ → ℝ := fun q => H (sideProject t₀ δ q)
  have hK : Continuous K := hH.comp_continuous (continuous_sideProject t₀ δ)
    (fun q => sideProject_mem hδ.le q)
  have he : EqOn K H Δ := fun q hq => by simp only [K,sideProject_eq_self hq]
  have hA : EqOn (avgI 1 K) (avgI 1 H) Δ := by
    intro q hq
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    simp only [he ((sideTriangle_facts t₀ hδ).2.2.2.1 q hq s hs)]
  have hp : (ρ,t) ∈ Δ := ⟨hρ.le,by linarith,htlo.le,hthi.le⟩
  have hd := hasDerivAt_radialAverage_global (t := t) hK hρ
  have hevent : (fun r => partialU Δ (sideS g) (r,t)) =ᶠ[𝓝 ρ] (fun r => r*avgI 1 K (r,t)) := by
    filter_upwards [Ioi_mem_nhds hρ,Iio_mem_nhds (show ρ < t-t₀ by linarith),
      Iio_mem_nhds (show ρ < t₀+δ-t by linarith)] with r hr hlo hhi
    have hp' : (r,t) ∈ Δ := ⟨hr.le,by linarith [show r < t-t₀ from hlo,show r < t₀+δ-t from hhi],
      by linarith [show r < t-t₀ from hlo],by linarith [show r < t₀+δ-t from hhi]⟩
    rw [gtCtS0_radialTrace hδ hg hp',hA hp']
    rfl
  have hd' := hd.congr_of_eventuallyEq hevent
  simpa only [he hp,hA hp,s0RadialSecond,s0RadialTrace,H,Δ] using hd'

end CriticalCollapse.SideS3
