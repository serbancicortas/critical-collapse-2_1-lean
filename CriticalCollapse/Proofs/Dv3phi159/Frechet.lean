module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
namespace CriticalCollapse.Dv3phi159
open Set Filter Topology Asymptotics

/-- Auxiliary calculus lemma (no source node): a function on a closed rectangle whose
`v`-slice derivative within `[l,h]` is continuous on the rectangle, and which has a `u`-slice
derivative within `[0,U]` at the point, is Fréchet differentiable within the rectangle there. -/
theorem hasFDerivWithinAt_box {Z W : ℝ × ℝ → ℝ} {U l h Vp : ℝ} {p : ℝ × ℝ}
    (hW : ContinuousOn W (Icc 0 U ×ˢ Icc l h))
    (hZv : ∀ u ∈ Icc 0 U, ∀ v ∈ Icc l h,
      HasDerivWithinAt (fun x => Z (u, x)) (W (u, v)) (Icc l h) v)
    (hZu : HasDerivWithinAt (fun s => Z (s, p.2)) Vp (Icc 0 U) p.1)
    (hp : p ∈ Icc 0 U ×ˢ Icc l h) :
    HasFDerivWithinAt Z
      (Vp • (ContinuousLinearMap.fst ℝ ℝ ℝ) + W p • (ContinuousLinearMap.snd ℝ ℝ ℝ))
      (Icc 0 U ×ˢ Icc l h) p := by
  rw [hasFDerivWithinAt_iff_isLittleO, isLittleO_iff]
  intro c hc
  have hc2 : 0 < c / 2 := by linarith
  obtain ⟨δ, hδ, hWδ⟩ := Metric.continuousWithinAt_iff.mp (hW p hp) (c / 2) hc2
  -- one-dimensional estimate in u
  have h1 := (hZu.isLittleO).def hc2
  have hmap : Tendsto (fun q : ℝ × ℝ => q.1) (𝓝[Icc 0 U ×ˢ Icc l h] p) (𝓝[Icc 0 U] p.1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq using hq.1
  have h1' := hmap.eventually h1
  have hball : ∀ᶠ q : ℝ × ℝ in 𝓝[Icc 0 U ×ˢ Icc l h] p, dist q p < δ :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds p hδ)
  filter_upwards [h1', hball, self_mem_nhdsWithin] with q hq1 hqd hqK
  have hdist1 : |q.1 - p.1| ≤ ‖q - p‖ := by
    have := norm_fst_le (q - p)
    simpa [Real.norm_eq_abs] using this
  have hdist2 : |q.2 - p.2| ≤ ‖q - p‖ := by
    have := norm_snd_le (q - p)
    simpa [Real.norm_eq_abs] using this
  -- v-slice estimate by the mean value inequality
  have hg : ∀ x ∈ Icc l h, HasDerivWithinAt (fun x => Z (q.1, x) - W p * x)
      (W (q.1, x) - W p) (Icc l h) x := by
    intro x hx
    have h2 : HasDerivWithinAt (fun x : ℝ => W p * x) (W p) (Icc l h) x := by
      simpa using (hasDerivWithinAt_id x (Icc l h)).const_mul (W p)
    exact (hZv q.1 hqK.1 x hx).sub h2
  have hsubI : ∀ x ∈ uIcc p.2 q.2, x ∈ Icc l h := fun x hx => by
    rw [uIcc] at hx
    exact ⟨(le_min hp.2.1 hqK.2.1).trans hx.1, hx.2.trans (max_le hp.2.2 hqK.2.2)⟩
  have hbd : ∀ x ∈ uIcc p.2 q.2, ‖W (q.1, x) - W p‖ ≤ c / 2 := by
    intro x hx
    have hK : (q.1, x) ∈ Icc 0 U ×ˢ Icc l h := ⟨hqK.1, hsubI x hx⟩
    have hdq : dist (q.1, x) p < δ := by
      refine lt_of_le_of_lt ?_ hqd
      rw [Prod.dist_eq, Prod.dist_eq]
      refine max_le_max le_rfl ?_
      rw [Real.dist_eq, Real.dist_eq]
      exact abs_sub_left_of_mem_uIcc hx
    have := hWδ hK hdq
    rw [Real.dist_eq] at this
    simpa [Real.norm_eq_abs] using this.le
  have hmvt : ‖(Z (q.1, q.2) - W p * q.2) - (Z (q.1, p.2) - W p * p.2)‖ ≤ c / 2 * ‖q.2 - p.2‖ := by
    have hseg : ∀ x ∈ uIcc p.2 q.2, HasDerivWithinAt (fun x => Z (q.1, x) - W p * x)
        (W (q.1, x) - W p) (uIcc p.2 q.2) x := fun x hx =>
      (hg x (hsubI x hx)).mono hsubI
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hseg
      hbd (convex_uIcc _ _)
      (left_mem_uIcc) (right_mem_uIcc)
  have hq1' : ‖Z (q.1, p.2) - Z (p.1, p.2) - (q.1 - p.1) • Vp‖ ≤ c / 2 * ‖q.1 - p.1‖ := hq1
  have hzp : Z p = Z (p.1, p.2) := rfl
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul, Real.norm_eq_abs] at hq1' hmvt ⊢
  have e : Z q - Z p - (Vp * (q.1 - p.1) + W p * (q.2 - p.2)) =
      ((Z (q.1, q.2) - W p * q.2) - (Z (q.1, p.2) - W p * p.2)) +
      (Z (q.1, p.2) - Z (p.1, p.2) - (q.1 - p.1) * Vp) := by
    rw [hzp]; simp only [Prod.mk.eta]; ring
  rw [e]
  calc _ ≤ |(Z (q.1, q.2) - W p * q.2) - (Z (q.1, p.2) - W p * p.2)| +
        |Z (q.1, p.2) - Z (p.1, p.2) - (q.1 - p.1) * Vp| := abs_add_le _ _
    _ ≤ c / 2 * |q.2 - p.2| + c / 2 * |q.1 - p.1| := add_le_add hmvt hq1'
    _ ≤ c * ‖q - p‖ := by nlinarith [mul_le_mul_of_nonneg_left hdist1 hc2.le,
        mul_le_mul_of_nonneg_left hdist2 hc2.le]

end CriticalCollapse.Dv3phi159
