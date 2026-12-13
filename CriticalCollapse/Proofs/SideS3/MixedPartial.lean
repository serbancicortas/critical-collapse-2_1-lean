module

public import CriticalCollapse.Proofs.SideS3.LocalLeibniz
public import CriticalCollapse.Proofs.SideS3.WeightedS

/-! # A mixed derivative upgrade for GT-CT-S0
Source: L.276–277.
This calculus lemma converts the known C¹ temporal partial into the other mixed derivative.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2 CriticalCollapse.Loc4b

/-- Graph node GT-CT-S0 (L.276–277): a C¹ function whose temporal partial is C¹
has the other mixed derivative in the interior, equal to the radial derivative of its temporal partial. -/
lemma hasDerivAt_partialU_time {t₀ δ : ℝ} (hδ : 0 < δ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (sideTriangle t₀ δ))
    (hfv : ContDiffOn ℝ 1 (partialV (sideTriangle t₀ δ) f) (sideTriangle t₀ δ))
    {ρ t : ℝ} (hp : (ρ,t) ∈ interior (sideTriangle t₀ δ)) :
    HasDerivAt (fun y => partialU (sideTriangle t₀ δ) f (ρ,y))
      (partialU (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) f) (ρ,t)) t := by
  let D := sideTriangle t₀ δ
  let v := partialV D f
  let uv := partialU D v
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_sideTriangle hδ
  have hvc : ContinuousOn v D := hfv.continuousOn
  have huv : ContinuousOn uv D :=
    (hfv.continuousOn_fderivWithin hu (by norm_num)).clm_apply continuousOn_const
  have hsingle : ({ρ} ×ˢ Icc t t) ⊆ interior D := by
    rintro ⟨r,y⟩ ⟨hr,hy⟩
    simp only [mem_singleton_iff] at hr
    have he : y = t := le_antisymm hy.2 hy.1
    simpa only [hr,he] using hp
  obtain ⟨ε,hε,hrect⟩ := exists_rectangle_subset_open isOpen_interior le_rfl hsingle
  let R := Icc (ρ-ε) (ρ+ε) ×ˢ Icc (t-ε) (t+ε)
  have hRD : R ⊆ D := fun q hq => interior_subset (hrect hq)
  have hR0 : ρ ∈ Icc (ρ-ε) (ρ+ε) := ⟨by linarith,by linarith⟩
  have hT0 : t ∈ Icc (t-ε) (t+ε) := ⟨by linarith,by linarith⟩
  have hfd (r y : ℝ) (hr : r ∈ Icc (ρ-ε) (ρ+ε)) (hy : y ∈ Icc (t-ε) (t+ε)) :
      HasFDerivAt f (fderivWithin ℝ f D (r,y)) (r,y) :=
    (hf.differentiableOn (by norm_num) _ (hRD ⟨hr,hy⟩)).hasFDerivWithinAt.hasFDerivAt
      (mem_interior_iff_mem_nhds.mp (hrect ⟨hr,hy⟩))
  have hfr (y : ℝ) (hy : y ∈ Icc (t-ε) (t+ε)) :
      HasDerivAt (fun r => f (r,y)) (partialU D f (ρ,y)) ρ := by
    simpa only [Function.comp_def,partialU] using!
      (hfd ρ y hR0 hy).comp_hasDerivAt ρ ((hasDerivAt_id ρ).prodMk (hasDerivAt_const ρ y))
  have hvd : ∀ r ∈ Icc (ρ-ε) (ρ+ε), ∀ y ∈ Icc (t-ε) (t+ε),
      HasDerivWithinAt (fun r => v (r,y)) (uv (r,y)) (Icc (ρ-ε) (ρ+ε)) r := by
    intro r hr y hy
    have hd := (hfv.differentiableOn (by norm_num) (r,y) (hRD (show (r,y) ∈ R from ⟨hr,hy⟩))).hasFDerivWithinAt
    simpa only [Function.comp_def,partialU] using!
      hd.comp_hasDerivWithinAt r ((hasDerivAt_id r).prodMk (hasDerivAt_const r y)).hasDerivWithinAt
        (fun z hz => show (z,y) ∈ D from hRD (show (z,y) ∈ R from ⟨hz,hy⟩))
  have hFTC (r y : ℝ) (hr : r ∈ Icc (ρ-ε) (ρ+ε)) (hy : y ∈ Icc (t-ε) (t+ε)) :
      (∫ z in t..y, v (r,z)) = f (r,y)-f (r,t) := by
    have hmaps : uIcc t y ⊆ Icc (t-ε) (t+ε) := uIcc_subset_Icc hT0 hy
    have hvline : ContinuousOn (fun z => v (r,z)) (uIcc t y) :=
      hvc.comp (by fun_prop) (fun z hz => hRD ⟨hr,hmaps hz⟩)
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hvline.intervalIntegrable
    intro z hz
    simpa only [Function.comp_def,partialV,v] using!
      (hfd r z hr (hmaps hz)).comp_hasDerivAt z ((hasDerivAt_const z r).prodMk (hasDerivAt_id z))
  have hIdentity (y : ℝ) (hy : y ∈ Ioo (t-ε) (t+ε)) :
      partialU D f (ρ,y) = partialU D f (ρ,t)+∫ z in t..y, uv (ρ,z) := by
    have hi := hasDerivAt_movingIntegral_local (F := fun r y => v (r,y)) (F' := fun r y => uv (r,y))
      (a := ρ-ε) (b := ρ+ε) (c := t-ε) (d := t+ε)
      ⟨by linarith,by linarith⟩ (by linarith) (hvc.mono hRD) (huv.mono hRD) hvd
      (hasDerivAt_const ρ t) (hasDerivAt_const ρ y) ⟨by linarith,by linarith⟩ hy
    simp only [mul_zero,add_zero,sub_zero] at hi
    have hi' : HasDerivAt (fun r => f (r,y)-f (r,t)) (∫ z in t..y, uv (ρ,z)) ρ := by
      apply hi.congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds (show ρ-ε < ρ by linarith) (show ρ < ρ+ε by linarith)] with r hr
      exact (hFTC r y ⟨hr.1.le,hr.2.le⟩ ⟨hy.1.le,hy.2.le⟩).symm
    have he := ((hfr y ⟨hy.1.le,hy.2.le⟩).sub (hfr t hT0)).unique hi'
    linarith
  let B : ℝ → ℝ := fun y => uv (ρ,max (t-ε) (min y (t+ε)))
  have hB : Continuous B := huv.comp_continuous (by fun_prop)
    (fun y => hRD ⟨hR0,⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩⟩)
  have hd := ((hB.integral_hasStrictDerivAt t t).hasDerivAt).const_add (partialU D f (ρ,t))
  have hBe : ∀ y ∈ Icc (t-ε) (t+ε), B y = uv (ρ,y) := fun y hy => by
    simp only [B,min_eq_left hy.2,max_eq_right hy.1]
  have hevent : (fun y => partialU D f (ρ,y)) =ᶠ[𝓝 t]
      (fun y => partialU D f (ρ,t)+∫ z in t..y, B z) := by
    filter_upwards [Ioo_mem_nhds (show t-ε < t by linarith) (show t < t+ε by linarith)] with y hy
    rw [hIdentity y hy]
    congr 1
    apply intervalIntegral.integral_congr
    intro z hz
    exact (hBe z (uIcc_subset_Icc hT0 ⟨hy.1.le,hy.2.le⟩ hz)).symm
  simpa only [hBe t hT0] using hd.congr_of_eventuallyEq hevent

end CriticalCollapse.SideS3
