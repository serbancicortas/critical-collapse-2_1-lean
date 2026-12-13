module

public import Mathlib

/-!
# Leibniz rule for a moving upper limit with a continuous integrand

Analysis lemmas for GT-CT-D1, clauses `k = 0` (
L.311–317). They are used to differentiate `D[H]` for merely continuous `H`.

* `hasFDerivAt_of_partials`: a function on `ℝ × ℝ` whose `x`-partial exists everywhere and is
  continuous at `p`, and whose `y`-partial exists at `p` along the slice `x = p.1`, is Fréchet
  differentiable at `p`.
* `hasFDerivAt_primitive_param`, `contDiff_primitive_param`: for continuous `B(σ,u)` that is
  differentiable in `u` with continuous derivative `B'`, the function
  `(x,u) ↦ ∫₀^x B(σ,u) dσ` is `C¹`, with partials `B(x,u)` and `∫₀^x B'(σ,u) dσ`.
  No differentiability of `B` in `σ` is needed.
-/

@[expose] public section

namespace CriticalCollapse
namespace D1K0

open Set Filter Topology MeasureTheory

/-- Continuous `x`-partial plus a `y`-partial on the slice through `p` gives Fréchet
differentiability at `p` (analysis lemma for GT-CT-D1, `k = 0`). -/
theorem hasFDerivAt_of_partials {f fx : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {fy : ℝ}
    (hx : ∀ q : ℝ × ℝ, HasDerivAt (fun x => f (x, q.2)) (fx q) q.1)
    (hfx : ContinuousAt fx p)
    (hy : HasDerivAt (fun y => f (p.1, y)) fy p.2) :
    HasFDerivAt f (fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + fy • ContinuousLinearMap.snd ℝ ℝ ℝ)
      p := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  -- the `y`-slice
  have h2 := (hasDerivAt_iff_isLittleO.1 hy)
  rw [Asymptotics.isLittleO_iff] at h2
  have h2' := continuous_snd.continuousAt.tendsto.eventually (h2 hε2)
  -- the `x`-partial is close to `fx p` on a ball
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hfx.eventually (Metric.ball_mem_nhds (fx p) hε2)))
  filter_upwards [h2', Metric.ball_mem_nhds p hr] with q hq2 hq
  -- mean value estimate along the horizontal segment from `(p.1, q.2)` to `q`
  have hmv : ‖(f (q.1, q.2) - fx p * q.1) - (f (p.1, q.2) - fx p * p.1)‖ ≤
      ε / 2 * ‖q.1 - p.1‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x => f (x, q.2) - fx p * x) (f' := fun x => fx (x, q.2) - fx p)
      (s := uIcc p.1 q.1) (fun x _ => ?_) (fun x hx => ?_) (convex_uIcc _ _)
      left_mem_uIcc right_mem_uIcc
    · have h1 : HasDerivAt (fun x' => f (x', q.2)) (fx (x, q.2)) x := hx (x, q.2)
      have h2 : HasDerivAt (fun x' => fx p * x') (fx p) x := by
        simpa using (hasDerivAt_id x).const_mul (fx p)
      convert (h1.sub h2).hasDerivWithinAt using 1
    · have hxb : (x, q.2) ∈ Metric.ball p r := by
        rw [Metric.mem_ball] at hq ⊢
        refine lt_of_le_of_lt ?_ hq
        rw [Prod.dist_eq, Prod.dist_eq]
        refine max_le_max ?_ le_rfl
        rw [Real.dist_eq, Real.dist_eq]
        rcases le_total p.1 q.1 with h | h
        · rw [uIcc_of_le h] at hx
          rw [abs_of_nonneg (by linarith [hx.1]), abs_of_nonneg (by linarith)]
          linarith [hx.2]
        · rw [uIcc_of_ge h] at hx
          rw [abs_of_nonpos (by linarith [hx.2]), abs_of_nonpos (by linarith)]
          linarith [hx.1]
      have := hball _ hxb
      rw [Real.dist_eq] at this
      rw [Real.norm_eq_abs]
      exact this.le
  simp only [smul_eq_mul] at hq2
  have hn1 : ‖q.1 - p.1‖ ≤ ‖q - p‖ := by
    have := norm_fst_le (q - p); simpa using this
  have hn2 : ‖q.2 - p.2‖ ≤ ‖q - p‖ := by
    have := norm_snd_le (q - p); simpa using this
  have hsplit : f q - f p -
      (fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + fy • ContinuousLinearMap.snd ℝ ℝ ℝ) (q - p) =
      ((f (q.1, q.2) - fx p * q.1) - (f (p.1, q.2) - fx p * p.1)) +
        (f (p.1, q.2) - f (p.1, p.2) - (q.2 - p.2) * fy) := by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul, Prod.mk.eta]
    ring
  rw [hsplit]
  calc _ ≤ ‖(f (q.1, q.2) - fx p * q.1) - (f (p.1, q.2) - fx p * p.1)‖ +
        ‖f (p.1, q.2) - f (p.1, p.2) - (q.2 - p.2) * fy‖ := norm_add_le _ _
    _ ≤ ε / 2 * ‖q.1 - p.1‖ + ε / 2 * ‖q.2 - p.2‖ := by
        gcongr
    _ ≤ ε / 2 * ‖q - p‖ + ε / 2 * ‖q - p‖ := by gcongr
    _ = ε * ‖q - p‖ := by ring

/-- The parametric primitive `(x,u) ↦ ∫₀^x B(σ,u) dσ`. -/
noncomputable def primParam (B : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ σ in (0 : ℝ)..q.1, B (σ, q.2)

/-- `u`-derivative of the parametric primitive along a slice `x = x₀`, for continuous `B`
with continuous `u`-derivative `B'` (differentiation under the integral sign). -/
theorem hasDerivAt_primParam_snd {B B' : ℝ × ℝ → ℝ} (hB : Continuous B) (hB' : Continuous B')
    (hd : ∀ σ u : ℝ, HasDerivAt (fun u => B (σ, u)) (B' (σ, u)) u) (x₀ u₀ : ℝ) :
    HasDerivAt (fun u => primParam B (x₀, u)) (∫ σ in (0 : ℝ)..x₀, B' (σ, u₀)) u₀ := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc.prod (isCompact_closedBall u₀ 1)).exists_bound_of_continuousOn
    (hB'.continuousOn (s := uIcc (0 : ℝ) x₀ ×ˢ Metric.closedBall u₀ 1))
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := x₀) (F := fun u σ => B (σ, u)) (F' := fun u σ => B' (σ, u))
    (x₀ := u₀) (s := Metric.closedBall u₀ 1) (bound := fun _ => C)
    (Metric.closedBall_mem_nhds u₀ one_pos)
    (Eventually.of_forall fun u => (hB.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    ((hB.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    ((hB'.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (Eventually.of_forall fun σ hσ u hu => hC (σ, u) ⟨uIoc_subset_uIcc hσ, hu⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun σ _ u _ => hd σ u)
  exact h.2

/-- The parametric primitive has Fréchet derivative `(dx,du) ↦ B(x,u) dx + (∫₀^x B'(σ,u) dσ) du`
everywhere (analysis lemma for GT-CT-D1, `k = 0`). -/
theorem hasFDerivAt_primParam {B B' : ℝ × ℝ → ℝ} (hB : Continuous B) (hB' : Continuous B')
    (hd : ∀ σ u : ℝ, HasDerivAt (fun u => B (σ, u)) (B' (σ, u)) u) (p : ℝ × ℝ) :
    HasFDerivAt (primParam B)
      (B p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (∫ σ in (0 : ℝ)..p.1, B' (σ, p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  refine hasFDerivAt_of_partials (fx := B) (fun q => ?_) hB.continuousAt
    (hasDerivAt_primParam_snd hB hB' hd p.1 p.2)
  have hc : Continuous fun σ => B (σ, q.2) := by fun_prop
  have := (hc.integral_hasStrictDerivAt (0 : ℝ) q.1).hasDerivAt
  simpa [primParam, Function.comp_def] using this

/-- The parametric primitive is `C¹` on `ℝ × ℝ` (analysis lemma for GT-CT-D1, `k = 0`). -/
theorem contDiff_primParam {B B' : ℝ × ℝ → ℝ} (hB : Continuous B) (hB' : Continuous B')
    (hd : ∀ σ u : ℝ, HasDerivAt (fun u => B (σ, u)) (B' (σ, u)) u) :
    ContDiff ℝ 1 (primParam B) := by
  refine contDiff_one_iff_hasFDerivAt.2 ⟨_, ?_, hasFDerivAt_primParam hB hB' hd⟩
  have hI : Continuous fun q : ℝ × ℝ => ∫ σ in (0 : ℝ)..q.1, B' (σ, q.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun q σ => B' (σ, q.2)) (by fun_prop) continuous_fst
  exact (hB.smul continuous_const).add (hI.smul continuous_const)

end D1K0
end CriticalCollapse
