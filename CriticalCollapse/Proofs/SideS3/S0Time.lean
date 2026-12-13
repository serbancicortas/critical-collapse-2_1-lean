module

public import CriticalCollapse.Proofs.SideS2.C1
public import CriticalCollapse.Proofs.Loc4b.AvgR

/-! # Time derivatives for GT-CT-S0
Source: L.246–277, especially L.276.
All coordinate derivatives use the frozen `partialU` and `partialV` on the closed triangle.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2 CriticalCollapse.Loc4
  CriticalCollapse.Loc4b

/-- Graph node GT-CT-S0 (L.276): restricting a within-domain differential to a
constant-radius time slice gives the frozen temporal partial. -/
lemma hasDerivWithinAt_timeSlice {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableWithinAt ℝ f D p) :
    HasDerivWithinAt (fun τ => f (p.1,τ)) (partialV D f p)
      {τ | (p.1,τ) ∈ D} p.2 := by
  have hp : HasDerivAt (fun τ : ℝ => (p.1,τ)) (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  simpa only [Function.comp_def, partialV] using!
    hf.hasFDerivWithinAt.comp_hasDerivWithinAt p.2 hp.hasDerivWithinAt (fun _ h => h)

/-- Graph node GT-CT-S0 (L.276): the time commutation identity holds for the
actual frozen within-triangle derivative, including all three vertices. -/
theorem gtCtS0_timeCommutation {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) :
    EqOn (partialV (sideTriangle t₀ δ) (sideS g))
      (sideS (partialV (sideTriangle t₀ δ) g)) (sideTriangle t₀ δ) := by
  let Δ := sideTriangle t₀ δ
  have hu : UniqueDiffOn ℝ Δ := uniqueDiffOn_sideTriangle hδ
  have hgc : ContinuousOn (partialV Δ g) Δ := by
    exact (hg.continuousOn_fderivWithin hu (by norm_num)).clm_apply continuousOn_const
  have hS := (gtCtS3a_oneDerivative hg.continuousOn).1
  have hS' := (gtCtS3a_oneDerivative hgc).1
  have hcS : ContinuousOn (partialV Δ (sideS g)) Δ :=
    (hS.continuousOn_fderivWithin hu (by norm_num)).clm_apply continuousOn_const
  have hcomm := gtCtS2_tCommutation hg.continuousOn hgc
    (fun p hp => hasDerivWithinAt_timeSlice (hg.differentiableOn (by norm_num) p hp))
  have he : EqOn (partialV Δ (sideS g)) (sideS (partialV Δ g)) (interior Δ) := by
    intro p hp
    have hsl : {τ | (p.1,τ) ∈ Δ} ∈ 𝓝 p.2 :=
      (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (mem_interior_iff_mem_nhds.mp hp)
    exact ((hasDerivWithinAt_timeSlice
      (hS.differentiableOn (by norm_num) p (interior_subset hp))).hasDerivAt hsl).unique
        ((hcomm p (interior_subset hp)).hasDerivAt hsl)
  apply he.of_subset_closure hcS hS'.continuousOn interior_subset
  exact subset_closure_interior_deltaJ t₀ hδ

/-- Graph node GT-CT-S0 (L.276): its temporal partial is C¹ on the closed triangle. -/
theorem gtCtS0_timePartial_C1 {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) :
    ContDiffOn ℝ 1 (partialV (sideTriangle t₀ δ) (sideS g)) (sideTriangle t₀ δ) := by
  have hgc : ContinuousOn (partialV (sideTriangle t₀ δ) g) (sideTriangle t₀ δ) :=
    (hg.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const
  exact (gtCtS3a_oneDerivative hgc).1.congr (gtCtS0_timeCommutation hδ hg)

/-- Graph node GT-CT-S0 (L.276): both derivatives of the temporal partial
have the S3a bounds and vanish at the centre. -/
theorem gtCtS0_timeSecond_bounds {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) :
    ∀ p ∈ sideTriangle t₀ δ,
      |partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideS g)) p| ≤
        (4/3)*p.1*sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g) ∧
      |partialU (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideS g)) p| ≤
        (5/4)*p.1*sideC0Norm t₀ δ (partialV (sideTriangle t₀ δ) g) := by
  have hgc : ContinuousOn (partialV (sideTriangle t₀ δ) g) (sideTriangle t₀ δ) :=
    (hg.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const
  intro p hp
  have he := gtCtS0_timeCommutation hδ hg
  rw [partialV_congr he hp, partialU_congr he hp]
  exact (gtCtS3a_oneDerivative hgc).2 p hp

end CriticalCollapse.SideS3
