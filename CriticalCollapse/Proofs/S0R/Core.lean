module

public import CriticalCollapse.Proofs.SideS3.S0Main
public import CriticalCollapse.Proofs.Loc4b.D1Main
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-! # Regularized EPD source for GT-CT-S0R
Source: L.85–90, 281–296.
All partial derivatives are the frozen within-triangle derivatives.
-/

@[expose] public section
namespace CriticalCollapse.S0R
open Set MeasureTheory Filter Topology
  CriticalCollapse.Abel CriticalCollapse.SideS CriticalCollapse.SideS2
  CriticalCollapse.SideS3 CriticalCollapse.Loc4 CriticalCollapse.Loc4b

/-- The flat EPD(1) operator with the prescribed centre extension,
, 281: `2 w_ρρ - w_tt` at `ρ = 0`. -/
noncomputable def flatL0 (D : Set (ℝ × ℝ)) (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 = 0 then 2 * partialU D (partialU D w) p - partialV D (partialV D w) p
  else partialU D (partialU D w) p + partialU D w p / p.1 -
    partialV D (partialV D w) p

/-- Graph node GT-CT-S0R (L.281): a C¹ function vanishing on the centre
is the radius times the average of its radial derivative. -/
theorem radial_primitive {t₀ δ : ℝ} (hδ : 0 < δ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (sideTriangle t₀ δ))
    (hzero : ∀ t, (0,t) ∈ sideTriangle t₀ δ → f (0,t) = 0)
    {p : ℝ × ℝ} (hp : p ∈ sideTriangle t₀ δ) :
    f p = p.1 * avgI 0 (partialU (sideTriangle t₀ δ) f) p := by
  let D := sideTriangle t₀ δ
  have hline : MapsTo (fun r : ℝ => (r,p.2)) (Icc 0 p.1) D := by
    intro r hr
    change 0 ≤ r ∧ r ≤ δ/2 ∧ t₀+r ≤ p.2 ∧ p.2 ≤ t₀+δ-r
    exact ⟨hr.1,hr.2.trans hp.2.1,by linarith [hr.2,hp.2.2.1],by linarith [hr.2,hp.2.2.2]⟩
  have hder : ∀ r ∈ Icc 0 p.1,
      HasDerivWithinAt (fun r => f (r,p.2)) (partialU D f (r,p.2)) (Icc 0 p.1) r := by
    intro r hr
    exact ((hf.differentiableOn one_ne_zero _ (hline hr)).hasFDerivWithinAt).comp_hasDerivWithinAt r
      (((hasDerivAt_id r).prodMk (hasDerivAt_const r p.2)).hasDerivWithinAt) hline
  have hcont : ContinuousOn (fun r => partialU D f (r,p.2)) (Icc 0 p.1) := by
    exact ((hf.continuousOn_fderivWithin (uniqueDiffOn_sideTriangle hδ) le_rfl).clm_apply
      continuousOn_const).comp (by fun_prop) hline
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.1
    (hf.continuousOn.comp (by fun_prop) hline)
    (fun r hr => (hder r ⟨hr.1.le,hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    (hcont.intervalIntegrable_of_Icc hp.1)
  simp only [Function.comp_apply] at hi
  rw [hzero p.2 (hline ⟨le_rfl,hp.1⟩),sub_zero] at hi
  have hs := scale_int (fun r => partialU D f (r,p.2)) p.1
  simpa only [avgI,pow_zero,one_mul,scaleRho] using hi.symm.trans hs.symm

/-- Graph node GT-CT-S0R (L.281): zero centre values imply zero
tangential derivative, including the two centre endpoints. -/
theorem centre_tangent_zero {t₀ δ : ℝ} (hδ : 0 < δ) {f : ℝ × ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (sideTriangle t₀ δ))
    (hz : ∀ t, (0,t) ∈ sideTriangle t₀ δ → f (0,t) = 0)
    {t : ℝ} (ht : (0,t) ∈ sideTriangle t₀ δ) :
    partialV (sideTriangle t₀ δ) f (0,t) = 0 := by
  have hm : MapsTo (fun y : ℝ => ((0 : ℝ),y)) (Icc t₀ (t₀+δ)) (sideTriangle t₀ δ) := by
    intro y hy
    exact ⟨le_rfl,by linarith,by simpa using hy.1,by simpa using hy.2⟩
  have hd := (hf _ ht).hasFDerivWithinAt.comp_hasDerivWithinAt t
    (((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t)).hasDerivWithinAt) hm
  have hz' : HasDerivWithinAt (fun y : ℝ => f (0,y)) 0 (Icc t₀ (t₀+δ)) t :=
    (hasDerivWithinAt_const t _ (0 : ℝ)).congr (fun y hy => hz y (hm hy)) (hz t ht)
  have hu := uniqueDiffOn_Icc (by linarith : t₀ < t₀+δ) t
    (show t ∈ Icc t₀ (t₀+δ) from ⟨by simpa using ht.2.2.1,by simpa using ht.2.2.2⟩)
  exact hu.eq_deriv _ hd hz'

/-- Graph node GT-CT-S0R (L.281): the prescribed extended source equals
a sum of continuous second derivatives and a radial average. -/
theorem flatL0_eq_regular {t₀ δ : ℝ} (hδ : 0 < δ) {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (sideTriangle t₀ δ))
    (hz : ∀ t, (0,t) ∈ sideTriangle t₀ δ → partialU (sideTriangle t₀ δ) w (0,t) = 0) :
    EqOn (flatL0 (sideTriangle t₀ δ) w)
      (fun p => partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) w) p +
        avgI 0 (partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) w)) p -
        partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) w) p)
      (sideTriangle t₀ δ) := by
  let D := sideTriangle t₀ δ
  have hu : ContDiffOn ℝ 1 (partialU D w) D := contDiffOn_dirD (e := (1,0))
    (uniqueDiffOn_sideTriangle hδ) hw
  intro p hp
  by_cases he : p.1 = 0
  · have ep : p = (0,p.2) := Prod.ext he rfl
    rw [ep]
    simp only [flatL0,ite_true,avgI,scaleRho,mul_zero,pow_zero,one_mul,
      intervalIntegral.integral_const,sub_zero,one_smul]
    ring
  · simp only [flatL0,ite_eq_right he]
    rw [radial_primitive hδ hu hz hp,mul_div_cancel_left₀ _ he]

/-- Graph node GT-CT-S0R (L.281): under exactly C² regularity and zero
radial centre data, the extended EPD source is continuous on the closed triangle. -/
theorem continuousOn_flatL0 {t₀ δ : ℝ} (hδ : 0 < δ) {w : ℝ × ℝ → ℝ}
    (hw : ContDiffOn ℝ 2 w (sideTriangle t₀ δ))
    (hz : ∀ t, (0,t) ∈ sideTriangle t₀ δ → partialU (sideTriangle t₀ δ) w (0,t) = 0) :
    ContinuousOn (flatL0 (sideTriangle t₀ δ) w) (sideTriangle t₀ δ) := by
  have hs := uniqueDiffOn_sideTriangle (t₀ := t₀) hδ
  have hu : ContDiffOn ℝ 1 (partialU (sideTriangle t₀ δ) w) (sideTriangle t₀ δ) :=
    contDiffOn_dirD (e := (1,0)) hs hw
  have hv : ContDiffOn ℝ 1 (partialV (sideTriangle t₀ δ) w) (sideTriangle t₀ δ) :=
    contDiffOn_dirD (e := (0,1)) hs hw
  have huu : ContinuousOn (partialU (sideTriangle t₀ δ) (partialU (sideTriangle t₀ δ) w))
      (sideTriangle t₀ δ) :=
    (hu.continuousOn_fderivWithin hs le_rfl).clm_apply continuousOn_const
  have hvv : ContinuousOn (partialV (sideTriangle t₀ δ) (partialV (sideTriangle t₀ δ) w))
      (sideTriangle t₀ δ) :=
    (hv.continuousOn_fderivWithin hs le_rfl).clm_apply continuousOn_const
  exact ((huu.add (continuousOn_avgI (isCompact_sideTriangle t₀ δ)
    (rhoStar_deltaJ t₀ δ) 0 huu)).sub hvv).congr (flatL0_eq_regular hδ hw hz)

end CriticalCollapse.S0R
