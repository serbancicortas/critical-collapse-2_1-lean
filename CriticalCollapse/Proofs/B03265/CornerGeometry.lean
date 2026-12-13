module

public import CriticalCollapse.Proofs.B03265.CornerContinuity
public import CriticalCollapse.Model.PartialU
public import CriticalCollapse.Model.PartialV
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace CriticalCollapse.B03265
open Set

/-- Graph node BNC09-03, geometry step (203):
restriction to a horizontal segment differentiates to the frozen
within-rectangle first partial, also on the boundary. -/
theorem bnc0903_horizontal_deriv {x y s t : ℝ} {f : ℝ × ℝ → ℝ}
    (ht : t ∈ Icc 0 y)
    (hf : DifferentiableWithinAt ℝ f (cornerRectangle x y) (s,t)) :
    HasDerivWithinAt (fun z => f (z,t))
      (partialU (cornerRectangle x y) f (s,t)) (Icc 0 x) s := by
  have hγ : HasDerivAt (fun z : ℝ => ((z,t) : ℝ × ℝ)) (1,0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s t)
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt s hγ.hasDerivWithinAt
    (fun z hz => show (z,t) ∈ cornerRectangle x y from ⟨hz,ht⟩)

/-- Graph node BNC09-03, geometry step (203):
restriction to a vertical segment differentiates to the frozen
within-rectangle second partial, also on the boundary. -/
theorem bnc0903_vertical_deriv {x y s t : ℝ} {f : ℝ × ℝ → ℝ}
    (hs : s ∈ Icc 0 x)
    (hf : DifferentiableWithinAt ℝ f (cornerRectangle x y) (s,t)) :
    HasDerivWithinAt (fun z => f (s,z))
      (partialV (cornerRectangle x y) f (s,t)) (Icc 0 y) t := by
  have hγ : HasDerivAt (fun z : ℝ => ((s,z) : ℝ × ℝ)) (0,1) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id' t)
  exact hf.hasFDerivWithinAt.comp_hasDerivWithinAt t hγ.hasDerivWithinAt
    (fun z hz => show (s,z) ∈ cornerRectangle x y from ⟨hs,hz⟩)

/-- Graph node BNC09-03, geometry step (203):
the two coordinate slope lower bounds and r(c)=0 give
r(x,y) >= m(x+y) throughout the closed rectangle. In the source x is
minus the null u-coordinate, so these slopes are a-tilde and b-tilde. -/
theorem bnc0903_radius_lower {x y m : ℝ} {r : ℝ × ℝ → ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hr : DifferentiableOn ℝ r (cornerRectangle x y)) (hr0 : r (0,0)=0)
    (hU : ∀ p ∈ cornerRectangle x y, m ≤ partialU (cornerRectangle x y) r p)
    (hV : ∀ p ∈ cornerRectangle x y, m ≤ partialV (cornerRectangle x y) r p) :
    ∀ p ∈ cornerRectangle x y, m*(p.1+p.2) ≤ r p := by
  intro p hp
  have hzero : (0:ℝ) ∈ Icc 0 y := ⟨le_rfl,hy.le⟩
  have hzeroX : (0:ℝ) ∈ Icc 0 x := ⟨le_rfl,hx.le⟩
  have hdH : ∀ s ∈ Icc 0 x,
      HasDerivWithinAt (fun z => r (z,0))
        (partialU (cornerRectangle x y) r (s,0)) (Icc 0 x) s :=
    fun s hs => bnc0903_horizontal_deriv hzero (hr (s,0) ⟨hs,hzero⟩)
  have hdV : ∀ t ∈ Icc 0 y,
      HasDerivWithinAt (fun z => r (p.1,z))
        (partialV (cornerRectangle x y) r (p.1,t)) (Icc 0 y) t :=
    fun t ht => bnc0903_vertical_deriv hp.1 (hr (p.1,t) ⟨hp.1,ht⟩)
  have hH := (convex_Icc (0:ℝ) x).mul_sub_le_image_sub_of_le_deriv
    (fun s hs => (hdH s hs).continuousWithinAt)
    (fun s hs => ((hdH s (interior_subset hs)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [((hdH s (interior_subset hs)).hasDerivAt
        (mem_interior_iff_mem_nhds.mp hs)).deriv]
      exact hU (s,0) ⟨interior_subset hs,hzero⟩)
    0 hzeroX p.1 hp.1 hp.1.1
  have hV' := (convex_Icc (0:ℝ) y).mul_sub_le_image_sub_of_le_deriv
    (fun t ht => (hdV t ht).continuousWithinAt)
    (fun t ht => ((hdV t (interior_subset ht)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [((hdV t (interior_subset ht)).hasDerivAt
        (mem_interior_iff_mem_nhds.mp ht)).deriv]
      exact hV (p.1,t) ⟨hp.1,interior_subset ht⟩)
    0 hzero p.2 hp.2 hp.2.1
  rw [hr0] at hH
  nlinarith

/-- Graph node BNC09-03, lapse clause:
a bound for omega=log(Omega²) gives the required reciprocal two-sided
bound on Omega²=exp(omega). -/
theorem bnc0903_lapse_bounds {ω B C : ℝ} (hω : |ω| ≤ B)
    (hC : Real.exp B ≤ C) : C⁻¹ ≤ Real.exp ω ∧ Real.exp ω ≤ C := by
  have hCp : 0 < C := (Real.exp_pos B).trans_le hC
  refine ⟨?_,(Real.exp_le_exp.mpr (le_abs_self ω |>.trans hω)).trans hC⟩
  have hneg : -B ≤ ω := by linarith [(abs_le.mp hω).1]
  calc C⁻¹ ≤ (Real.exp B)⁻¹ := inv_anti₀ (Real.exp_pos B) hC
    _ = Real.exp (-B) := (Real.exp_neg B).symm
    _ ≤ Real.exp ω := Real.exp_le_exp.mpr hneg

end CriticalCollapse.B03265
