module

public import CriticalCollapse.Proofs.AxcEU.PrimitiveDerivative

@[expose] public section

namespace CriticalCollapse.AxcEU

open AxcK3Verified Set Filter Topology

/-- Graph node GT-AXC#existence (CTMAIN-ORDER §B.4 step 7 L.339):
continuous first-coordinate partials and a second-coordinate slice
derivative give the full Frechet derivative within a closed quadrant.
This is a within-domain mean-value proof, including the corner. -/
theorem hasFDerivWithinAt_of_partials {η : ℝ} {f fx : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {fy : ℝ}
    (hp : p ∈ quadrant η)
    (hx : ∀ q ∈ quadrant η, HasDerivWithinAt (fun x => f (x, q.2)) (fx q) (Icc 0 η) q.1)
    (hfx : ContinuousWithinAt fx (quadrant η) p)
    (hy : HasDerivWithinAt (fun y => f (p.1, y)) fy (Icc 0 η) p.2) :
    HasFDerivWithinAt f
      (fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + fy • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (quadrant η) p := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  have h2 := hasDerivWithinAt_iff_isLittleO.mp hy
  rw [Asymptotics.isLittleO_iff] at h2
  have hsnd : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝[quadrant η] p) (𝓝[Icc 0 η] p.2) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin (fun _ hq => hq.2)
  have h2' := hsnd.eventually (h2 hε2)
  rw [Metric.continuousWithinAt_iff] at hfx
  obtain ⟨r, hr, hball⟩ := hfx (ε / 2) hε2
  filter_upwards [h2', self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hr)] with q hq2 hq hqr
  have hmv : ‖(f (q.1, q.2) - fx p * q.1) - (f (p.1, q.2) - fx p * p.1)‖ ≤
      ε / 2 * ‖q.1 - p.1‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x => f (x, q.2) - fx p * x) (f' := fun x => fx (x, q.2) - fx p)
      (s := uIcc p.1 q.1) (fun x hxi => ?_) (fun x hxi => ?_) (convex_uIcc _ _)
      left_mem_uIcc right_mem_uIcc
    · have hxiη : x ∈ Icc 0 η := (uIcc_subset_Icc hp.1 hq.1) hxi
      have h1 := (hx (x, q.2) ⟨hxiη, hq.2⟩).mono (uIcc_subset_Icc hp.1 hq.1)
      have h2 : HasDerivWithinAt (fun x' : ℝ => fx p * x') (fx p) (uIcc p.1 q.1) x := by
        simpa using (hasDerivWithinAt_id x _).const_mul (fx p)
      exact h1.sub h2
    · have hxiη : x ∈ Icc 0 η := (uIcc_subset_Icc hp.1 hq.1) hxi
      have hxb : dist (x, q.2) p < r := by
        refine lt_of_le_of_lt ?_ hqr
        rw [Prod.dist_eq, Prod.dist_eq]
        refine max_le_max ?_ le_rfl
        rw [Real.dist_eq, Real.dist_eq]
        rcases le_total p.1 q.1 with h | h
        · rw [uIcc_of_le h] at hxi
          rw [abs_of_nonneg (by linarith [hxi.1]), abs_of_nonneg (by linarith)]
          linarith [hxi.2]
        · rw [uIcc_of_ge h] at hxi
          rw [abs_of_nonpos (by linarith [hxi.2]), abs_of_nonpos (by linarith)]
          linarith [hxi.1]
      have hh := hball (x := (x, q.2)) ⟨hxiη, hq.2⟩ hxb
      simpa only [Real.dist_eq, Real.norm_eq_abs] using hh.le
  simp only [smul_eq_mul] at hq2
  have hn1 : ‖q.1 - p.1‖ ≤ ‖q - p‖ := by simpa using norm_fst_le (q - p)
  have hn2 : ‖q.2 - p.2‖ ≤ ‖q - p‖ := by simpa using norm_snd_le (q - p)
  have hsplit : f q - f p -
      (fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + fy • ContinuousLinearMap.snd ℝ ℝ ℝ) (q - p) =
      ((f (q.1, q.2) - fx p * q.1) - (f (p.1, q.2) - fx p * p.1)) +
        (f (p.1, q.2) - f (p.1, p.2) - (q.2 - p.2) * fy) := by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul, Prod.mk.eta]
    ring
  rw [hsplit]
  calc
    _ ≤ ‖(f (q.1, q.2) - fx p * q.1) - (f (p.1, q.2) - fx p * p.1)‖ +
        ‖f (p.1, q.2) - f (p.1, p.2) - (q.2 - p.2) * fy‖ := norm_add_le _ _
    _ ≤ ε / 2 * ‖q.1 - p.1‖ + ε / 2 * ‖q.2 - p.2‖ := by gcongr
    _ ≤ ε / 2 * ‖q - p‖ + ε / 2 * ‖q - p‖ := by gcongr
    _ = ε * ‖q - p‖ := by ring

end CriticalCollapse.AxcEU
