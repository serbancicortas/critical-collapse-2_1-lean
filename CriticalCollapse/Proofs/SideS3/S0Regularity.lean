module

public import CriticalCollapse.Proofs.SideS3.S0RadialDerivative
public import CriticalCollapse.Proofs.SideS3.MixedPartial
public import CriticalCollapse.Proofs.Calc.OneSide

/-! # C² regularity up to the whole closed triangle in GT-CT-S0
Source: L.274–277.
-/

@[expose] public section
namespace CriticalCollapse.SideS3
open Real Set MeasureTheory intervalIntegral Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2 CriticalCollapse.Loc4b

/-- Graph node GT-CT-S0 (L.274–277): interior points have positive radius and
strict time margins, extracted from the within-triangle neighbourhood. -/
lemma interior_sideTriangle_facts {t₀ δ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ interior (sideTriangle t₀ δ)) :
    0 < p.1 ∧ t₀+p.1 < p.2 ∧ p.2 < t₀+δ-p.1 := by
  have hpn := mem_interior_iff_mem_nhds.mp hp
  have hrt : Icc (0:ℝ) (δ/2) ∈ 𝓝 p.1 :=
    Filter.mem_of_superset ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hpn)
      (fun r hr => ⟨hr.1,hr.2.1⟩)
  have htt : Icc (t₀+p.1) (t₀+δ-p.1) ∈ 𝓝 p.2 :=
    Filter.mem_of_superset ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hpn)
      (fun y hy => ⟨hy.2.2.1,hy.2.2.2⟩)
  exact ⟨(Icc_mem_nhds_iff.mp hrt).1,Icc_mem_nhds_iff.mp htt⟩

/-- The full differential of S_ρ specified by the source's continuous Hessian
entries. -/
noncomputable def s0RadialDifferential (t₀ δ : ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (ℝ × ℝ) →L[ℝ] ℝ :=
  s0RadialSecond t₀ δ g p • ContinuousLinearMap.fst ℝ ℝ ℝ +
    partialU (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) (sideS g)) p •
      ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Graph node GT-CT-S0 (L.276–277): the radial first partial has the full
within-domain differential prescribed by the continuous Hessian, including the boundary. -/
theorem gtCtS0_radialDifferential {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) :
    ∀ p ∈ sideTriangle t₀ δ,
      HasFDerivWithinAt (partialU (sideTriangle t₀ δ) (sideS g))
        (s0RadialDifferential t₀ δ g p) (sideTriangle t₀ δ) p := by
  let D := sideTriangle t₀ δ
  let f := partialU D (sideS g)
  let R := s0RadialSecond t₀ δ g
  let M := partialU D (partialV D (sideS g))
  have hu : UniqueDiffOn ℝ D := uniqueDiffOn_sideTriangle hδ
  have hS := (gtCtS3a_oneDerivative hg.continuousOn).1
  have hV := gtCtS0_timePartial_C1 hδ hg
  have hcR : ContinuousOn R D := continuousOn_s0RadialSecond hδ hg
  have hcM : ContinuousOn M D := (hV.continuousOn_fderivWithin hu (by norm_num)).clm_apply continuousOn_const
  have hcf : ContinuousOn f D := (hS.continuousOn_fderivWithin hu (by norm_num)).clm_apply continuousOn_const
  have hcD : ContinuousOn (s0RadialDifferential t₀ δ g) D :=
    (hcR.smul continuousOn_const).add (hcM.smul continuousOn_const)
  have hd : ∀ p ∈ interior D, HasFDerivAt f (s0RadialDifferential t₀ δ g p) p := by
    intro p hp
    have hn := isOpen_interior.mem_nhds hp
    have hru : ∀ᶠ q : ℝ × ℝ in 𝓝 p,
        HasFDerivAt (fun r => f (r,q.2)) ((1:ℝ →L[ℝ] ℝ).smulRight (R q)) q.1 := by
      filter_upwards [hn] with q hq
      have hf := interior_sideTriangle_facts hq
      exact (gtCtS0_radialSecond_slice hg hf.1 hf.2.1 hf.2.2).hasFDerivAt
    have htv : ∀ᶠ q : ℝ × ℝ in 𝓝 p,
        HasFDerivAt (fun t => f (q.1,t)) ((1:ℝ →L[ℝ] ℝ).smulRight (M q)) q.2 := by
      filter_upwards [hn] with q hq
      exact (hasDerivAt_partialU_time hδ hS hV hq).hasFDerivAt
    have hRAt := (hcR p (interior_subset hp)).continuousAt (mem_interior_iff_mem_nhds.mp hp)
    have hMAt := (hcM p (interior_subset hp)).continuousAt (mem_interior_iff_mem_nhds.mp hp)
    have hRclm : ContinuousAt (fun q => (1:ℝ →L[ℝ] ℝ).smulRight (R q)) p := by
      rw [continuousAt_clm_apply]
      intro z
      simpa only [ContinuousLinearMap.smulRight_apply,one_apply_eq_self,smul_eq_mul] using hRAt.const_mul z
    have hMclm : ContinuousAt (fun q => (1:ℝ →L[ℝ] ℝ).smulRight (M q)) p := by
      rw [continuousAt_clm_apply]
      intro z
      simpa only [ContinuousLinearMap.smulRight_apply,one_apply_eq_self,smul_eq_mul] using hMAt.const_mul z
    have h := hasStrictFDerivAt_uncurry_coprod (f := fun r t => f (r,t))
      (f₁ := fun r t => (1:ℝ →L[ℝ] ℝ).smulRight (R (r,t)))
      (f₂ := fun r t => (1:ℝ →L[ℝ] ℝ).smulRight (M (r,t))) hru htv hRclm hMclm
    convert h.hasFDerivAt using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro z
      change R p*z.1+M p*z.2 = z.1*R p+z.2*M p
      ring

  intro p hp
  exact Calc.hasFDerivWithinAt_of_continuousOn_extension (convex_sideTriangle t₀ δ).interior
    interior_subset (subset_closure_interior_deltaJ t₀ hδ) hd hcf hcD hp

/-- Graph node GT-CT-S0 (L.246–277): the radial partial of S is C¹ on the whole
closed triangle. -/
theorem gtCtS0_radialPartial_C1 {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) :
    ContDiffOn ℝ 1 (partialU (sideTriangle t₀ δ) (sideS g)) (sideTriangle t₀ δ) := by
  let D := sideTriangle t₀ δ
  have hV := gtCtS0_timePartial_C1 hδ hg
  have hcM : ContinuousOn (partialU D (partialV D (sideS g))) D :=
    (hV.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) (by norm_num)).clm_apply continuousOn_const
  have hcD : ContinuousOn (s0RadialDifferential t₀ δ g) D :=
    ((continuousOn_s0RadialSecond hδ hg).smul continuousOn_const).add (hcM.smul continuousOn_const)
  apply (contDiffOn_succ_iff_hasFDerivWithinAt (n := 0) (by simp)).2
  intro p hp
  refine ⟨D,?_,by simp,s0RadialDifferential t₀ δ g,gtCtS0_radialDifferential hδ hg,contDiffOn_zero.mpr hcD⟩
  rw [insert_eq_of_mem hp]
  exact self_mem_nhdsWithin

/-- Graph node GT-CT-S0 (L.246–277): S maps C¹ data on the closed triangle to
C² functions on the same closed triangle, up to all edges and vertices. -/
theorem gtCtS0_C2 {t₀ δ : ℝ} (hδ : 0 < δ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (sideTriangle t₀ δ)) :
    ContDiffOn ℝ 2 (sideS g) (sideTriangle t₀ δ) := by
  let D := sideTriangle t₀ δ
  let A : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ := fun p =>
    partialU D (sideS g) p • ContinuousLinearMap.fst ℝ ℝ ℝ +
      partialV D (sideS g) p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hA : ContDiffOn ℝ 1 A D :=
    ((gtCtS0_radialPartial_C1 hδ hg).smul contDiffOn_const).add
      ((gtCtS0_timePartial_C1 hδ hg).smul contDiffOn_const)
  have hd : ∀ p ∈ D, HasFDerivWithinAt (sideS g) (A p) D p := by
    intro p hp
    have h := ((gtCtS3a_oneDerivative hg.continuousOn).1.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro z
    rw [fderivWithin_apply_eq]
    simp only [A,add_apply,smul_apply,smul_eq_mul,
      ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd']
    ring
  apply (contDiffOn_succ_iff_hasFDerivWithinAt (n := 1) (by simp)).2
  intro p hp
  refine ⟨D,?_,by simp,A,hd,hA⟩
  rw [insert_eq_of_mem hp]
  exact self_mem_nhdsWithin

end CriticalCollapse.SideS3
