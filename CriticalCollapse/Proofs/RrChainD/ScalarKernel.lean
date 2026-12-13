module

public import CriticalCollapse.Proofs.RrChainD.WeightedCompact

@[expose] public section
namespace CriticalCollapse.RrChainD
open Set Rrx294 DoubleNull MeasureTheory

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): the absolute
square-root scalar source is the positive transport kernel times the
companion square-root scalar jet. -/
theorem strip2G_scalarKernelAbs {r d f : ℝ} (hr : 0 < r) :
    |-(d*f)/(2*Real.sqrt r)| = |d|/(2*r)*|Real.sqrt r*f| := by
  have hs := Real.sqrt_pos.mpr hr
  simp only [abs_div, abs_neg, abs_mul, abs_of_pos hs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  field_simp
  rw [Real.sq_sqrt hr.le]

/-- Graph node STRIP2-G (STRIP2-CLOSE section 4.2): apply finite
weighted absorption directly to the actual frozen scalar solution. Both
transport formulas and the positive kernels are derived internally.
The free-data and composed-kernel integrals remain the exact numerical
conditions to establish from Z0 and the strip width. -/
theorem strip2G_scalarKernelBound {Λ uIn uEnd wEnd C : ℝ}
    {Ω r φ W : ℝ × ℝ → ℝ} (hu : uIn < uEnd) (hw : wEnd < 0)
    (hsol : IsDoubleNullSolution 3 Λ (strip2 uIn uEnd wEnd) Ω r φ)
    (hrpos : ∀ p ∈ strip2 uIn uEnd wEnd, 0 < r p)
    (hW : ContinuousOn W (strip2 uIn uEnd wEnd))
    (hWp : ∀ p ∈ strip2 uIn uEnd wEnd, 0 < W p) :
    let D := strip2 uIn uEnd wEnd
    let X := fun p => Real.sqrt (r p)*partialV D φ p
    let Y := fun p => Real.sqrt (r p)*partialU D φ p
    let A := fun p => |partialV D r p|/(2*r p)
    let B := fun p => |partialU D r p|/(2*r p)
    ∀ (_hFree : ∀ p ∈ D,
      |X (uEnd,p.2)| + (∫ s in p.1..uEnd, A (s,p.2)*|Y (s,wEnd)|) ≤ C*W p)
      (_hKernel : ∀ p ∈ D,
      (∫ s in p.1..uEnd, A (s,p.2)*(∫ z in wEnd..p.2, B (s,z)*W (s,z))) ≤
        ((1 : ℝ)/2)*W p),
    ∀ p ∈ D, |X p| ≤ 2*C*W p := by
  dsimp only
  intro hFree hKernel
  let D := strip2 uIn uEnd wEnd
  let X := fun p => Real.sqrt (r p)*partialV D φ p
  let Y := fun p => Real.sqrt (r p)*partialU D φ p
  let A := fun p => |partialV D r p|/(2*r p)
  let B := fun p => |partialU D r p|/(2*r p)
  have hD := hsol.2.1
  have hf := hsol.2.2.2.2.1
  have hr := hsol.2.2.2.1
  have hXu : ContinuousOn X D := hr.continuousOn.sqrt.mul
    (contDiffOn_partialV (n := 2) hf hD).continuousOn
  have hYu : ContinuousOn Y D := hr.continuousOn.sqrt.mul
    (contDiffOn_partialU (n := 2) hf hD).continuousOn
  have hAc : ContinuousOn A D :=
    (contDiffOn_partialV (n := 3) hr hD).continuousOn.abs.div
      (hr.continuousOn.const_mul 2) (fun p hp => (mul_pos (by norm_num : (0 : ℝ) < 2) (hrpos p hp)).ne')
  have hBc : ContinuousOn B D :=
    (contDiffOn_partialU (n := 3) hr hD).continuousOn.abs.div
      (hr.continuousOn.const_mul 2) (fun p hp => (mul_pos (by norm_num : (0 : ℝ) < 2) (hrpos p hp)).ne')
  have hAp : ∀ p ∈ D, 0 ≤ A p := fun p hp => div_nonneg (abs_nonneg _) (mul_pos (by norm_num : (0 : ℝ) < 2) (hrpos p hp)).le
  have hBp : ∀ p ∈ D, 0 ≤ B p := fun p hp => div_nonneg (abs_nonneg _) (mul_pos (by norm_num : (0 : ℝ) < 2) (hrpos p hp)).le
  apply strip2G_coupledWeightedAbsorption hXu hYu hAc hBc hW hWp hAp hBp
    (hFree := hFree) (hKernel := hKernel)
  · rintro ⟨u,w⟩ hp
    have H := strip2G_scalarSqrtIntegral hsol hrpos hp
    change X (u,w) = X (uEnd,w) -
      ∫ s in u..uEnd, -(partialV D r (s,w)*partialU D φ (s,w))/(2*Real.sqrt (r (s,w))) at H
    rw [H]
    apply (abs_sub _ _).trans
    apply add_le_add_right
    calc
      _ ≤ ∫ s in u..uEnd, |-(partialV D r (s,w)*partialU D φ (s,w))/(2*Real.sqrt (r (s,w)))| :=
        intervalIntegral.abs_integral_le_integral_abs hp.2.1
      _ = ∫ s in u..uEnd, A (s,w)*|Y (s,w)| := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hp.2.1] at hs
        exact strip2G_scalarKernelAbs (hrpos (s,w) ⟨hp.1.trans hs.1,hs.2,hp.2.2⟩)
  · rintro ⟨u,w⟩ hp
    have H := strip2G_scalarSqrtCompanionIntegral hu hw hsol hrpos hp
    change Y (u,w) = Y (u,wEnd) +
      ∫ z in wEnd..w, -(partialU D r (u,z)*partialV D φ (u,z))/(2*Real.sqrt (r (u,z))) at H
    rw [H]
    apply (abs_add_le _ _).trans
    apply add_le_add_right
    calc
      _ ≤ ∫ z in wEnd..w, |-(partialU D r (u,z)*partialV D φ (u,z))/(2*Real.sqrt (r (u,z)))| :=
        intervalIntegral.abs_integral_le_integral_abs hp.2.2.1
      _ = ∫ z in wEnd..w, B (u,z)*|X (u,z)| := by
        apply intervalIntegral.integral_congr
        intro z hz
        rw [uIcc_of_le hp.2.2.1] at hz
        exact strip2G_scalarKernelAbs (hrpos (u,z) ⟨hp.1,hp.2.1,hz.1,hz.2.trans hp.2.2.2⟩)

end CriticalCollapse.RrChainD
