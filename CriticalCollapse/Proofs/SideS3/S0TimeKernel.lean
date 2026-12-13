module

public import CriticalCollapse.Proofs.SideS3.S0Kernel

/-! # The inner second time derivative in GT-CT-S0
Source: L.253–265.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.Legendre CriticalCollapse.LegendreK
  CriticalCollapse.SideS CriticalCollapse.SideS2

/-- Graph node GT-CT-S0 (L.255): integration by parts identifies the explicit
second time expression with the first-time formula applied to ∂t g. -/
theorem gtCtS0_innerTT_eq {t₀ δ ρ σ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ))
    (hp : (ρ,t) ∈ sideTriangle t₀ δ) (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    innerTT g (partialV (sideTriangle t₀ δ) g) ρ σ t =
      sideWT (partialV (sideTriangle t₀ δ) g) ρ σ t := by
  let Δ := sideTriangle t₀ δ
  have hδ : 0 < δ := by linarith [hp.2.1]
  have hab : -(ρ-σ) ≤ ρ-σ := by linarith
  have hgc : ContinuousOn (partialV Δ g) Δ :=
    (hg.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const
  have hmem : ∀ s ∈ Icc (-(ρ-σ)) (ρ-σ), (σ,t-s) ∈ Δ :=
    fun s hs => sideTriangle_cone hp ⟨hσ.le,hσρ⟩ (abs_le.2 hs)
  have hc : ContinuousOn (fun s => g (σ,t-s)) (Icc (-(ρ-σ)) (ρ-σ)) :=
    hg.continuousOn.comp (by fun_prop) hmem
  have hc' : ContinuousOn (fun s => partialV Δ g (σ,t-s)) (Icc (-(ρ-σ)) (ρ-σ)) :=
    hgc.comp (by fun_prop) hmem
  have hd : ∀ s ∈ Ioo (-(ρ-σ)) (ρ-σ),
      HasDerivAt (fun s => g (σ,t-s)) (-partialV Δ g (σ,t-s)) s := by
    intro s hs
    have hdg := (hg.differentiableOn (by norm_num) _ (hmem s ⟨hs.1.le,hs.2.le⟩)).hasFDerivWithinAt
    have hpair : HasDerivAt (fun s : ℝ => (σ,t-s)) (0,-1) s := by
      simpa only [zero_sub] using!
        (hasDerivAt_const s σ).prodMk ((hasDerivAt_const s t).sub (hasDerivAt_id s))
    have h := hdg.comp_hasDerivWithinAt s hpair.hasDerivWithinAt hmem
    have he : ((0,-1):ℝ × ℝ) = -(0,1) := by ext <;> norm_num
    rw [he,map_neg] at h
    exact (by simpa only [Function.comp_def,partialV] using! h.hasDerivAt (Icc_mem_nhds hs.1 hs.2))
  have hi1 : IntervalIntegrable (fun s => gSS σ (ρ,s)*g (σ,t-s)) volume (-(ρ-σ)) (ρ-σ) :=
    ((continuousOn_gSS hσ hσρ).mul hc).intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun s => gS σ (ρ,s)*partialV Δ g (σ,t-s)) volume (-(ρ-σ)) (ρ-σ) :=
    ((continuousOn_gS hσ hσρ).mul hc').intervalIntegrable_of_Icc hab
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    ((continuousOn_gS hσ hσρ).mul hc)
    (fun s hs => ((hasDerivAt_gS hσ (sideRegion_subset_open hσ
      (show (ρ,s) ∈ sideRegion σ from ⟨hσρ,abs_le.2 ⟨hs.1.le,hs.2.le⟩⟩))).mul (hd s hs)).congr_deriv
        (by simp only [mul_neg]; ring)) (hi1.sub hi2)
  simp only [Pi.mul_apply] at hf
  rw [intervalIntegral.integral_sub hi1 hi2, gS_neg,sub_neg_eq_add] at hf
  unfold innerTT sideWT
  change _ = sideKappa ρ σ * _ + ∫ s in -(ρ-σ)..(ρ-σ), gS σ (ρ,s)*partialV Δ g (σ,t-s)
  linear_combination hf

/-- Graph node GT-CT-S0 (L.265): the first-time formula has the source bound
for continuous data on the closed triangle, without a global extension hypothesis. -/
lemma abs_sideWT_le_triangle {t₀ δ ρ σ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (sideTriangle t₀ δ)) (hp : (ρ,t) ∈ sideTriangle t₀ δ)
    (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    |sideWT g ρ σ t| ≤ 4*sideKappa ρ σ*sideC0Norm t₀ δ g := by
  have hδ : 0 ≤ δ := by linarith [hp.1,hp.2.1]
  let K : ℝ × ℝ → ℝ := fun q => g (sideProject t₀ δ q)
  have hK : Continuous K := hg.comp_continuous (continuous_sideProject t₀ δ)
    (fun q => sideProject_mem hδ q)
  have hKM : ∀ q, |K q| ≤ sideC0Norm t₀ δ g := fun q => abs_le_sideC0Norm hg (sideProject_mem hδ q)
  have he : EqOn K g (sideTriangle t₀ δ) := fun q hq => by simp only [K,sideProject_eq_self hq]
  have hb := abs_sideWT_le hK hKM hσ hσρ (t := t)
  rw [sideWT_congr he hp ⟨hσ.le,hσρ⟩] at hb
  exact hb

/-- Graph node GT-CT-S0 (L.265): the explicit second time formula is bounded
by 4 κ times the C⁰ norm of the first time derivative of g. -/
theorem gtCtS0_innerTT_bound {t₀ δ ρ σ t : ℝ} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ))
    (hp : (ρ,t) ∈ sideTriangle t₀ δ) (hσ : 0 < σ) (hσρ : σ ≤ ρ) :
    |innerTT g (partialV (sideTriangle t₀ δ) g) ρ σ t| ≤
      4*sideKappa ρ σ*sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g) := by
  have hδ : 0 < δ := by linarith [hp.2.1]
  rw [gtCtS0_innerTT_eq hg hp hσ hσρ]
  exact abs_sideWT_le_triangle
    ((hg.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const)
    hp hσ hσρ

end CriticalCollapse.SideS3
