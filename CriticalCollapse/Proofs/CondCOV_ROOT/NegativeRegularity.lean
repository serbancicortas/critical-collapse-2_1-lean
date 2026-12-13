module

public import CriticalCollapse.Proofs.YClass.Defs
import CriticalCollapse.Proofs.Upg277.JetInterpolation
import CriticalCollapse.Proofs.YClass.Basic

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology YClass

set_option autoImplicit false

private theorem uniform_derivative_of_uniform_values
    {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L) {f g : ℕ → ℝ → ℝ}
    (hCont : ∀ j, ContinuousOn (f j) (Icc 0 R))
    (hDeriv : ∀ j, ∀ x ∈ Icc 0 R, HasDerivWithinAt (f j) (g j x) (Icc 0 R) x)
    (hLip : ∀ j, ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R, |g j x - g j y| ≤ L * |x - y|)
    (hValues : TendstoUniformlyOn f (fun _ => 0) atTop (Icc 0 R)) :
    TendstoUniformlyOn g (fun _ => 0) atTop (Icc 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff] at hValues ⊢
  intro δ hδ
  let h := min (R / 2) (δ / (4 * (L + 1)))
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hhR : h ≤ R / 2 := min_le_left _ _
  have hhδ : L * h ≤ δ / 4 := by
    have hb := (le_div_iff₀ (show 0 < 4 * (L + 1) by positivity)).mp
      (min_le_right (R / 2) (δ / (4 * (L + 1))))
    nlinarith only [hb, hh]
  filter_upwards [hValues (h * δ / 8) (by positivity)] with j hj x hx
  have local_bound (a b : ℝ) (hab : a < b) (hs : Icc a b ⊆ Icc 0 R)
      (hlen : b - a = h) (hxab : x ∈ Icc a b) : |g j x| ≤ δ / 4 + L * h := by
    have hEst := Upg277.c3Upg_top_sup_of_lower_and_holder (β := 1) hab (by norm_num) hL
      ((hCont j).mono hs) (fun t ht => (hDeriv j t (hs ht)).mono hs)
      (fun t ht => by simpa [Real.dist_eq] using (hj t (hs ht)).le)
      (fun t ht s hst => by simpa using hLip j t (hs ht) s (hs hst)) x hxab
    rw [hlen, Real.rpow_one] at hEst
    have hRatio : 2 * (h * δ / 8) / h = δ / 4 := by field_simp; ring
    rwa [hRatio] at hEst
  have hBound : |g j x| ≤ δ / 4 + L * h := by
    by_cases hMid : x ≤ R / 2
    · apply local_bound x (x + h) (by linarith)
        (fun t ht => ⟨hx.1.trans ht.1, by linarith [ht.2]⟩) (by ring) ⟨le_rfl, by linarith⟩
    · apply local_bound (x - h) x (by linarith)
        (fun t ht => ⟨by linarith [ht.1], ht.2.trans hx.2⟩) (by ring) ⟨by linarith, le_rfl⟩
  simp only [Real.dist_eq, zero_sub, abs_neg]
  linarith only [hBound, hhδ, hδ]

/-- A bound on the third-order norm controls the variation of each lower jet. -/
theorem COV_ROOT_jet_lipschitz
    {R L : ℝ} (hR : 0 < R) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f (Icc 0 R))
    (hb : ckNorm 3 R f ≤ L) {j : ℕ} (hj : j ≤ 2) :
    ∀ x ∈ Icc 0 R, ∀ y ∈ Icc 0 R,
      |iteratedDerivWithin j f (Icc 0 R) x - iteratedDerivWithin j f (Icc 0 R) y| ≤ L * |x - y| := by
  intro x hx y hy
  have hd := hf.differentiableOn_iteratedDerivWithin
    (m := j) (by exact_mod_cast (show j < 3 by omega)) (uniqueDiffOn_Icc hR)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) R).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hd t ht).hasDerivWithinAt)
      (fun t ht => by
        rw [← iteratedDerivWithin_succ]
        simpa only [Real.norm_eq_abs] using (abs_le_ckNorm hf (show j + 1 ≤ 3 by omega) ht).trans hb)
      hy hx

private theorem norm_limit_of_uniform_values
    {R L : ℝ} (hR : 0 < R) {f : ℕ → ℝ → ℝ}
    (hf : ∀ j, ContDiffOn ℝ 3 (f j) (Icc 0 R)) (hb : ∀ j, ckNorm 3 R (f j) ≤ L)
    (hValues : TendstoUniformlyOn f (fun _ => 0) atTop (Icc 0 R)) :
    Tendsto (fun j => ckNorm 2 R (f j)) atTop (𝓝 0) := by
  have hL : 0 ≤ L := ckNorm_nonneg.trans (hb 0)
  let jet := fun k j => iteratedDerivWithin k (f j) (Icc 0 R)
  have hJets (k : ℕ) (hk : k ≤ 2) : TendstoUniformlyOn (jet k) (fun _ => 0) atTop (Icc 0 R) := by
    induction k with
    | zero => simpa [jet] using hValues
    | succ k ih =>
      apply uniform_derivative_of_uniform_values hR hL
        (fun j => (hf j).continuousOn_iteratedDerivWithin (by exact_mod_cast (show k ≤ 3 by omega))
          (uniqueDiffOn_Icc hR)) ?_ (fun j => COV_ROOT_jet_lipschitz hR (hf j) (hb j) hk) (ih (by omega))
      intro j x hx
      rw [iteratedDerivWithin_succ]
      exact ((hf j).differentiableOn_iteratedDerivWithin
        (by exact_mod_cast (show k < 3 by omega)) (uniqueDiffOn_Icc hR) x hx).hasDerivWithinAt
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hSmall (k : ℕ) (hk : k ≤ 2) :=
    Metric.tendstoUniformlyOn_iff.mp (hJets k hk) (δ / 2) (half_pos hδ)
  filter_upwards [hSmall 0 (by decide), hSmall 1 (by decide), hSmall 2 le_rfl] with j h₀ h₁ h₂
  have hBound : ckNorm 2 R (f j) ≤ δ / 2 := by
    apply ckNorm_le (half_pos hδ).le
    intro k hk x hx
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · simpa [jet, Real.dist_eq] using (h₀ x hx).le
    · simpa [jet, Real.dist_eq] using (h₁ x hx).le
    · simpa [jet, Real.dist_eq] using (h₂ x hx).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ckNorm_nonneg]
  linarith only [hBound, hδ]

/-- On the fixed radial interval, pointwise parameter continuity and a common
`C³` bound give the `C²` norm continuity needed at each nonpositive parameter,
including the limit from the left at zero. -/
theorem COV_ROOT_negative_norm_continuity
    {ε R : ℝ} (hR : 0 < R) {f : ℝ → ℝ → ℝ}
    (hReg : ∀ lam ∈ Ioc (-ε) 0, ContDiffOn ℝ 3 (f lam) (Icc 0 R))
    (hBound : ∃ M : ℝ, ∀ lam ∈ Ioc (-ε) 0, ckNorm 3 R (f lam) ≤ M)
    (hPointwise : ∀ lam₀ ∈ Ioc (-ε) 0, ∀ ρ ∈ Icc 0 R,
      Tendsto (fun lam => f lam ρ) (𝓝[Ioc (-ε) 0] lam₀) (𝓝 (f lam₀ ρ))) :
    ∀ lam₀ ∈ Ioc (-ε) 0,
      Tendsto (fun lam => ckNorm 2 R (f lam - f lam₀)) (𝓝[Ioc (-ε) 0] lam₀) (𝓝 0) := by
  intro lam₀ hlam₀
  obtain ⟨M, hM⟩ := hBound
  have hM₀ : 0 ≤ M := ckNorm_nonneg.trans (hM lam₀ hlam₀)
  apply Filter.tendsto_of_subseq_tendsto
  intro seq hSeq
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hSeq.eventually self_mem_nhdsWithin)
  let lam : ℕ → ℝ := fun j => seq (j + N)
  have hlam (j : ℕ) : lam j ∈ Ioc (-ε) 0 := hN _ (by omega)
  have hLim : Tendsto lam atTop (𝓝[Ioc (-ε) 0] lam₀) :=
    hSeq.comp (tendsto_add_atTop_nat N)
  refine ⟨fun j => j + N, ?_⟩
  apply norm_limit_of_uniform_values (L := 2 * M) hR (fun j => (hReg _ (hlam j)).sub (hReg _ hlam₀))
  · intro j
    apply ckNorm_le (by positivity)
    intro k hk x hx
    change |iteratedDerivWithin k (f (lam j) - f lam₀) (Icc 0 R) x| ≤ 2 * M
    rw [iteratedDerivWithin_sub hx (uniqueDiffOn_Icc hR)
      (((hReg _ (hlam j)).of_le (by exact_mod_cast hk)) x hx)
      (((hReg _ hlam₀).of_le (by exact_mod_cast hk)) x hx)]
    exact (abs_sub _ _).trans (by
      linarith only [(abs_le_ckNorm (hReg _ (hlam j)) hk hx).trans (hM _ (hlam j)),
        (abs_le_ckNorm (hReg _ hlam₀) hk hx).trans (hM _ hlam₀)])
  let K := Icc (0 : ℝ) R
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : ℕ → K → ℝ := fun j ρ => f (lam j) ρ
  let G : K → ℝ := fun ρ => f lam₀ ρ
  have hLip (j : ℕ) : LipschitzWith ⟨M, hM₀⟩ (F j) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |f (lam j) x - f (lam j) y| ≤ M * |(x : ℝ) - y|
    simpa only [iteratedDerivWithin_zero] using
      COV_ROOT_jet_lipschitz hR (hReg _ (hlam j)) (hM _ (hlam j))
        (j := 0) (by decide) x x.property y y.property
  have hEqui := (LipschitzWith.uniformEquicontinuous F ⟨M, hM₀⟩ hLip).equicontinuous
  have hPoint : Tendsto F atTop (𝓝 G) :=
    tendsto_pi_nhds.mpr fun ρ => (hPointwise lam₀ hlam₀ ρ ρ.property).comp hLim
  have hUniform := tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    (UniformFun.tendsto_iff_tendstoUniformly.mp
      ((hEqui.tendsto_uniformFun_iff_pi atTop G).mpr hPoint))
  change TendstoUniformlyOn (fun j => f (lam j)) (f lam₀) atTop (Icc 0 R) at hUniform
  rw [Metric.tendstoUniformlyOn_iff] at hUniform ⊢
  intro δ hδ
  filter_upwards [hUniform δ hδ] with j hj x hx
  simpa [Real.dist_eq, abs_sub_comm] using hj x hx

end CriticalCollapse.Cond
