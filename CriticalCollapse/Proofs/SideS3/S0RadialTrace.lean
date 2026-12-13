module

public import CriticalCollapse.Proofs.SideS3.S0Flux

/-! # The regular radial quotient in GT-CT-S0
Source: L.274–277.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK
  CriticalCollapse.SideS CriticalCollapse.SideS2 CriticalCollapse.Loc4b

/-- The continuous radial quotient from:
`∫₀¹ s (g + ∂t S[∂t g])(sρ,t) ds`. It is defined at ρ = 0 as well. -/
noncomputable def s0RadialTrace (t₀ δ : ℝ) (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  avgI 1 (fun q => g q+sideST (partialV (sideTriangle t₀ δ) g) q)

/-- Graph node GT-CT-S0 (L.275–277): the regular radial quotient is continuous
on the whole closed triangle under the source C¹ hypothesis. -/
lemma continuousOn_s0RadialTrace {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) :
    ContinuousOn (s0RadialTrace t₀ δ g) (sideTriangle t₀ δ) := by
  have hgt : ContinuousOn (partialV (sideTriangle t₀ δ) g) (sideTriangle t₀ δ) :=
    (hg.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const
  exact continuousOn_avgI (isCompact_sideTriangle t₀ δ) (sideTriangle_facts t₀ hδ).2.2.2.1 1
    (hg.continuousOn.add (continuousOn_sideST_triangle hgt hδ.le))

/-- Graph node GT-CT-S0 (L.275): the explicit radial outer formula is continuous
up to Γ for continuous data on the original closed triangle. -/
lemma continuousOn_sideSR_triangle {t₀ δ : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (sideTriangle t₀ δ)) (hδ : 0 ≤ δ) :
    ContinuousOn (sideSR g) (sideTriangle t₀ δ) := by
  let K : ℝ × ℝ → ℝ := fun q => g (sideProject t₀ δ q)
  have hK : Continuous K := hg.comp_continuous (continuous_sideProject t₀ δ)
    (fun q => sideProject_mem hδ q)
  have hKM : ∀ q, |K q| ≤ sideC0Norm t₀ δ g := fun q => abs_le_sideC0Norm hg (sideProject_mem hδ q)
  have he : EqOn K g (sideTriangle t₀ δ) := fun q hq => by simp only [K,sideProject_eq_self hq]
  have hc : ContinuousOn (sideSR K) (sideTriangle t₀ δ) := by
    apply continuousOn_of_radial_bound (C := (5/4)*sideC0Norm t₀ δ g)
      (fun p hp => continuousAt_sideSR_global hK hKM hp) (fun t => by simp [sideSR])
    intro p hp
    convert abs_sideSR_le_global hK hKM hp.1 using 1
    ring
  exact hc.congr (fun q hq => (sideSR_congr he hq).symm)

/-- Graph node GT-CT-S0 (L.275): on the time interior, S_ρ is ρ times the
regular radial quotient obtained from the integrated EPD identity. -/
lemma gtCtS0_radialTrace_interior {t₀ δ ρ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) (hρ : 0 < ρ)
    (htlo : t₀+ρ < t) (hthi : t < t₀+δ-ρ) :
    sideSR g (ρ,t) = ρ*s0RadialTrace t₀ δ g (ρ,t) := by
  have hδ : 0 < δ := by linarith
  let gt := partialV (sideTriangle t₀ δ) g
  let H : ℝ × ℝ → ℝ := fun q => g q+sideST gt q
  have hp : (ρ,t) ∈ sideTriangle t₀ δ := ⟨hρ.le,by linarith,htlo.le,hthi.le⟩
  have hgt : ContinuousOn gt (sideTriangle t₀ δ) :=
    (hg.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const
  have hH : ContinuousOn H (sideTriangle t₀ δ) := hg.continuousOn.add (continuousOn_sideST_triangle hgt hδ.le)
  have hline : ∀ s ∈ Icc 0 ρ, (s,t) ∈ sideTriangle t₀ δ := fun s hs =>
    ⟨hs.1,by linarith [hs.2],by linarith [hs.2],by linarith [hs.2]⟩
  have hi1 : IntervalIntegrable (fun s => s*g (s,t)) volume 0 ρ :=
    (continuousOn_id.mul (hg.continuousOn.comp (by fun_prop) hline)).intervalIntegrable_of_Icc hρ.le
  have hi2 : IntervalIntegrable (fun s => s*sideST gt (s,t)) volume 0 ρ :=
    (continuousOn_id.mul ((continuousOn_sideST_triangle hgt hδ.le).comp (by fun_prop) hline)).intervalIntegrable_of_Icc hρ.le
  have hf := gtCtS0_outerFlux hg hρ htlo hthi
  rw [← intervalIntegral.integral_add hi1 hi2] at hf
  have he : (∫ s in (0:ℝ)..ρ, s*g (s,t)+s*sideST gt (s,t)) = ρ^2*s0RadialTrace t₀ δ g (ρ,t) := by
    have hs := scale_int (fun s => s*H (s,t)) ρ
    have hfun : (fun s => (s*ρ)*H (s*ρ,t)) = (fun s => ρ*(s*H (s*ρ,t))) := by funext s; ring
    rw [hfun,intervalIntegral.integral_const_mul] at hs
    change _ = ρ^2*(∫ s in (0:ℝ)..1, s^1*H (scaleRho s (ρ,t)))
    simp only [pow_one,scaleRho] at *
    rw [show (fun s => s*g (s,t)+s*sideST gt (s,t)) = (fun s => s*H (s,t)) by funext s; dsimp [H]; ring]
    rw [← hs]
    ring
  rw [he] at hf
  exact (mul_left_cancel₀ hρ.ne' (by nlinarith : ρ*sideSR g (ρ,t)=ρ*(ρ*s0RadialTrace t₀ δ g (ρ,t))))

/-- Graph node GT-CT-S0 (L.275–277): the quotient identity extends to every
point of the closed triangle, including Γ and the characteristic edges. -/
theorem gtCtS0_radialTrace {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) :
    EqOn (partialU (sideTriangle t₀ δ) (sideS g))
      (fun p => p.1*s0RadialTrace t₀ δ g p) (sideTriangle t₀ δ) := by
  let Δ := sideTriangle t₀ δ
  have hcU : ContinuousOn (partialU Δ (sideS g)) Δ :=
    ((gtCtS3a_oneDerivative hg.continuousOn).1.continuousOn_fderivWithin
      (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const
  have hcR : ContinuousOn (fun p : ℝ × ℝ => p.1*s0RadialTrace t₀ δ g p) Δ :=
    continuousOn_fst.mul (continuousOn_s0RadialTrace hδ hg)
  have he : EqOn (partialU Δ (sideS g)) (fun p => p.1*s0RadialTrace t₀ δ g p) (interior Δ) := by
    intro p hp
    have hpn := mem_interior_iff_mem_nhds.mp hp
    have hpm := interior_subset hp
    have hrt : Icc (0:ℝ) (δ/2) ∈ 𝓝 p.1 :=
      Filter.mem_of_superset ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hpn)
        (fun r hr => ⟨hr.1,hr.2.1⟩)
    have htt : Icc (t₀+p.1) (t₀+δ-p.1) ∈ 𝓝 p.2 :=
      Filter.mem_of_superset ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hpn)
        (fun y hy => ⟨hy.2.2.1,hy.2.2.2⟩)
    have hr := (Icc_mem_nhds_iff.mp hrt).1
    have ht := Icc_mem_nhds_iff.mp htt
    rw [(sideS_partials hg.continuousOn hpm hr).1]
    exact gtCtS0_radialTrace_interior hg hr ht.1 ht.2
  exact he.of_subset_closure hcU hcR interior_subset (subset_closure_interior_deltaJ t₀ hδ)

/-- Graph node GT-CT-S0 (L.275–277): the continuous radial quotient has the
source centre value g/2. -/
theorem gtCtS0_radialTrace_center (t₀ δ : ℝ) (g : ℝ × ℝ → ℝ) (t : ℝ) :
    s0RadialTrace t₀ δ g (0,t) = (1/2)*g (0,t) := by
  simp only [s0RadialTrace,avgI,scaleRho,mul_zero,pow_one,sideST,intervalIntegral.integral_same,add_zero]
  rw [intervalIntegral.integral_mul_const,integral_id]
  norm_num

end CriticalCollapse.SideS3
